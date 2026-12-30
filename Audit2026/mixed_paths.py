if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import product,groupby
from functools import cmp_to_key,lru_cache
import random,bisect,sys,collections
rng=random.Random(92147)
print(sys.version)
checks=collections.Counter()
def gaps(w):
    g=[0]
    for c in w:
        if c=='a': g[-1]+=1
        else: g.append(0)
    return g
def cfl(w):
    fs=[]
    while w:
        j=min(range(len(w)),key=lambda i:w[i:])
        fs.append(w[j:])
        w=w[:j]
    return fs[::-1]
def compare(u,v):
    return int(u+v>v+u)-int(u+v<v+u)
def B(w):
    rows=[f[i:]+f[:i] for f in cfl(w) for i in range(len(f))]
    return ''.join(u[-1] for u in sorted(rows,key=cmp_to_key(compare)))
def cycles(step,letter):
    seen=set()
    fs=[]
    for i in range(len(step)):
        a=[]
        while i not in seen:
            seen.add(i)
            a.append(letter[i])
            i=step[i]
        if a:
            f=''.join(a[::-1])
            fs.append(min(f[j:]+f[:j] for j in range(len(f))))
    return ''.join(sorted(fs,reverse=True))
def I(w):
    step=[0]*len(w)
    for i,j in enumerate(sorted(range(len(w)),key=w.__getitem__)): step[j]=i
    return cycles(step,w)
def clusters(g,D):
    r=0
    prev=-1
    for x in sorted(g):
        if x>prev:
            r+=1
            prev=x+D
    return r
def sparse(g,H):
    return sum(x>H for x in g)
def jump(w,H):
    # chain visits and matching, computed directly by offset arithmetic
    g=gaps(w)
    m=w.count('a')
    q=len(w)-m
    p=[i for i,x in enumerate(w) if x!='a']
    rank={i:j for j,i in enumerate(sorted(p,key=w.__getitem__))}
    paths=[]
    step=[]
    letter=[]
    for start in range(m,len(w)):
        i=start
        count=0
        long=[]
        base=0
        while i not in rank:
            ell=bisect.bisect_left(p,i)
            assert ell>0
            d=(p[ell] if ell<q else len(w))-1-i
            assert 0<=d<ell
            x=(g[ell]+ell-1-d)//ell
            assert x in {g[ell]//ell,g[ell]//ell+1}
            checks['mut_floor']+=x!=g[ell]//ell
            if g[ell]>H:
                long.append(ell)
                base+=g[ell]//ell
            i-=ell*x
            count+=x
        assert long==[l for l in range(q,0,-1) if g[l]>H][:len(long)]
        assert base<=count<=base+q*(H+1)
        paths.append(count)
        step.append(rank[i])
        letter.append('a'*count+w[i])
    # blocks represent L-traversal, so reverse each first
    inverse=cycles(step,[x[::-1] for x in letter])+'a'*g[0]
    assert sorted(gaps(inverse)[:-1])==sorted(paths)
    assert gaps(inverse)[-1]==g[0]
    assert clusters(gaps(inverse),q*(H+1))<=sparse(g,H)+2
    return inverse
def verify(w):
    g=gaps(w)
    q=len(g)-1
    if not q: return
    y=B(w)
    idx=[i for i,x in enumerate(y) if x!='a']
    approx=[g[-1]+sum(max(0,x-d) for x in g[:-1]) for d in sorted(g[:-1],reverse=True)]
    assert all(0<=i-j<q for i,j in zip(idx,approx))
    checks['mut_ignore_tie']+=idx!=approx
    checks['mut_ignore_tail']+=g[-1]>0 and idx[0]==approx[0]
    H=q
    assert sparse(gaps(y),q*(H+1))<=clusters(g,H)+1
    assert I(y)==w
    assert jump(w,H)==I(w)
    checks['verified']+=1
for n in range(1,9):
    for w in product('abc',repeat=n): verify(''.join(w))
print('exhaustive',checks)
for _ in range(320):
    q=rng.randrange(4,26)
    z=[rng.choice('bcdefgh') for i in range(q)]
    g=[rng.randrange(0,5) for i in range(q+1)]
    for i in rng.sample(range(q+1),rng.randrange(1,5)): g[i]=rng.randrange(q+1,221)
    w=''.join('a'*u+c for u,c in zip(g,z+['']))
    verify(w)
print('exhaustive + random',checks)
def rotations(w):
    return {w[j:]+w[:j] for j in range(len(w))}
@lru_cache(None)
def neighbors(w,f):
    return {min(rotations(f(x))) for x in rotations(w)}
for m in range(1,7):
    for z in product('bc',repeat=4):
        w='a'*m+''.join(z)
        q=4
        front={w}
        for f in (B,I,B,I):
            new=set()
            for u in front:
                if f==I:
                    for v in rotations(u):
                        g=gaps(v)
                        assert sparse(g,q)<=3
                        checks['BIBI_I_inputs']+=1
                new.update(neighbors(u,f))
            front=new
        checks['BIBI_pairs']+=sum(u.startswith('a'*m) for u in front)
print('BIBI',checks)
def rot(w,j):
    return w[j:]+w[:j]
cover=collections.Counter()
for repeat in range(120):
    q=rng.randrange(7,15)
    z=[rng.choice('bccd') for i in range(q)]
    g=[rng.randrange(0,3) for _ in range(q+1)]
    for i in rng.sample(range(q+1),rng.randrange(1,4)): g[i]=rng.randrange(180,391)
    w=''.join('a'*u+c for u,c in zip(g,z+['']))
    v=jump(w,q)
    assert v==I(w)
    cover['actual_long_input']+=sparse(g,q)>=2
    cover['many_long_after_I']+=sparse(gaps(v),q)>=5
    x=rot(v,rng.randrange(len(v)))
    y=B(x)
    assert sparse(gaps(y),q*3)<=clusters(gaps(x),2)+1
    assert I(y)==x
    cover['tested_IB']+=1
    g=[rng.choice([0,72,177])+rng.randrange(3) for _ in range(q+1)]
    x=''.join('a'*u+c for u,c in zip(g,z+['']))
    y=B(x)
    assert sparse(gaps(y),q*3)<=clusters(g,2)+1
    cover['actual_multi_clusters']+=clusters(g,2)==3
    cover['large_gap_counts']+=sparse(gaps(y),3*q)
    m=rng.randrange(200,510)
    x=rot('a'*m+''.join(z),rng.randrange(m+q))
    y=B(x)
    assert sum(c!='a' for c in y[:m])<=1
    v=rot(y,rng.randrange(len(y)))
    assert sparse(gaps(v),q)<=3
    s=jump(v,q)
    assert s==I(v)
    t=B(rot(s,rng.randrange(len(s))))
    u=rot(t,rng.randrange(len(t)))
    assert jump(u,q)==I(u)
    cover['tested_BIBI']+=1
    cover['BIBI_first_I_two_large']+=sparse(gaps(v),q)>=2
    cover['BIBI_final_I_three_large']+=sparse(gaps(u),q)>=3
print('nontrivial checks',cover)
