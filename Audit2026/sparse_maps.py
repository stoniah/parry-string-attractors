"""Compare sampled BBWT relations to direct affine ranks. Needs islpy."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
import sys
import islpy as isl

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'BBWT' / 'notes'))
from three import symbolic

# Vectors use constant term followed by integer coefficients of the spacings.
def add(*terms): return tuple(map(sum,zip(*terms)))
def neg(v): return tuple(-x for x in v)
def cell(levels, p, letters, bug=''):
    t=max(levels)
    def const(x): return (x,) + t*(0,)
    def length(r): return (r,) + (1,)*r + (0,)*(t-r)
    # Merge ascending pairs of Lyndon words. Lex compare only on the uninflated word.
    stack=[]
    for j,r in enumerate(levels):
        for c in p*r + letters[j:j+1]:
            f=(c, [j] if c==p else [None])
            while stack and stack[-1][0]<f[0]:
                a,b=stack.pop()
                f=(a+f[0], b+f[1])
            stack.append(f)
    lone=Counter()
    groups=[]
    for f,tag in stack:
        if f==p:
            lone[tag[0]]+=1
            continue
        ii=[i for i,c in enumerate(f) if c!=p]
        assert ii and (f[0]!=p or f[-1]!=p)
        for pos,i in enumerate(ii):
            before=ii[pos-1]
            g=(i-before-1)%len(f)
            if g:
                assert levels[tag[i-1]]==g
            groups.append((g,f[i],f[before],f[i:]+f[:i]))
    assert all(v==levels[j] for j,v in lone.items())
    # Count singleton rows, then each group directly by closed-form summation.
    count=add(const(0), *(length(v) for v in lone.values()))
    ranked=[]
    for i,(g,e,ch,u) in enumerate(groups):
        r=const(1)
        if p<e and bug!='lone': r=add(r,count)
        for j,(h,f,unused,v) in enumerate(groups):
            # lengths 0..h whose leading p-run is less than g, equal, greater
            if f<p:
                r=add(r,length(g) if g<=h else add(length(h),const(int(bug!='zero'))))
            if h>=g:
                m=lcm(len(u),len(v))
                lhs=v*(m//len(v))
                rhs=u*(m//len(u))
                if lhs<rhs or (lhs==rhs and j<i and bug!='alias'): r=add(r,const(1))
            if h>g and p<e:
                r=add(r,length(h),neg(length(g)))
        ranked.append((r,ch))
    ranked.sort()
    size=add(const(len(letters)), *map(length,levels))
    order=''.join(c for _,c in ranked)
    positions=[r for r,c in ranked]
    assert bug or len(set(r[0] for r in positions))==len(letters)
    gaps=[add(y,neg(x),const(-1)) for x,y in zip(positions,positions[1:]+[add(positions[0],size)])]
    return order, list(zip(*gaps)),positions

def levels(n): # insert equal value or new level into every slot
    if n==0:
        yield ()
        return
    for part in levels(n-1):
        for j in range(max((0,)+part)+1):
            yield part+(j,)
            yield tuple(x+int(x>j) for x in part)+(j+1,)

def types():
    for m in [2,3,4]:
        alphabet='abcd'[:m]
        for p in alphabet:
            for seq in product(alphabet.replace(p,''),repeat=3):
                if set(seq)|{p}==set(alphabet):
                    yield p,''.join(seq)

def coefficients():
    from transform import bbwt
    from verify import reference
    from three import cut, samples, weak_orders
    tt=list(types())
    ll=list(levels(4))
    ll.remove((0,0,0,0))
    assert len(tt)==len(set(tt))==44
    assert len(ll)==len(set(ll))==149 and set(ll)==set(weak_orders())
    counts=Counter()
    mutants=Counter()
    total=0
    for p,w in tt:
        for q in ll:
            sig,flat,positions=cell(q,p,w)
            for transform in (bbwt,reference):
                order,base,slopes=samples(p,w,q,transform)
                assert order==sig and flat==[base]+slopes,(w,q,flat,base,slopes)
                out=transform(cut(p,w,q))
                assert [z+1 for z,c in enumerate(out) if c!=p]==[r[0] for r in positions]
            for bug in ('lone','zero','alias'):
                if cell(q,p,w,bug)!=(sig,flat,positions): mutants[bug]+=1
            total+=1
            counts[max(q)]+=1
    print(sys.version)
    print(total,'ordered cells, histogram by dimension',sorted(counts.items()))
    print('base + unit comparisons per transform',sum((i+1)*v for i,v in counts.items()))
    print('cells killing each additional rank mutation',sorted(mutants.items()))
    assert len(mutants)==3

def cycle(a,i):
    return a[i:]+a[:i]

def based(order):
    r=[cycle(order,i) for i in range(3)]
    smallest=min(r)
    return smallest,[i for i in range(3) if r[i]==smallest]

def direct(p, letters):
    pieces=defaultdict(list)
    for bulk,w in types():
        if bulk!=p or ''.join(sorted(w))!=letters: continue
        a,ai=based(w)
        for q in levels(4):
            t=max(q)
            if t==0: continue
            dst,flat,pos=cell(q,p,w)
            b,bi=based(dst)
            # Map of nonnegative spacings -> joint (src,dst) sextuple.
            # Take range instead of using an existential in the definition of the transition.
            g=[(l,)+(1,)*l+(0,)*(t-l) for l in q]
            source=[g[1],g[2],add(g[0],g[3])]
            target=cycle(list(zip(*flat)),bi[0])
            assert all(all(x>=0 for x in v) for v in target)
            assert add(*source)==add(*target)
            h='abcd'[:t]
            domain=','.join(h)
            cond=' and '.join(x+'>=0' for x in h)
            for i in ai:
                expr=[]
                for vec in cycle(source,i)+target:
                    terms=[str(vec[0])]
                    for sym,n in zip(h,vec[1:]):
                        terms+=[sym]*n
                    expr.append('+'.join(terms))
                piece=isl.Map('{['+domain+']->['+','.join(expr)+']: '+cond+'}').range()
                pieces[a,b].append(piece)
    return {k:reduce(isl.Set.union, v).coalesce() for k,v in pieces.items()}

def relations():
    print('islpy',isl.__version__)
    n=0
    TT=sorted({(p,''.join(sorted(w))) for p,w in types()})
    assert len(TT)==12
    for p,w in TT:
        expected=direct(p,w)
        actual={k:v.wrap().flatten() for k,v in symbolic(p,w).items()}
        assert expected.keys()==actual.keys()
        for k,r in actual.items():
            assert expected[k].is_equal(r),(p,w,k)
            n+=1
        print(p,w,len(actual),'maps pass',flush=True)
    print(n,'raw maps equal on all integer sextuples, initial aliases retained and pre-output saturation.')

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    coefficients()
    relations()
