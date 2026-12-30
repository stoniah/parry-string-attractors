"""31 December 2026. Standalone adversarial checks on the stars revision."""
import itertools as I
from random import Random
from ExactLength import stars as S
from ExactLength.explicit import ExplicitIndex
R=Random(3112007)
# Independent minimum-vertex-cover brute force. Select a subset of the left vertices,
# then force every right vertex not yet covered.
def tau(edges):
    L=list(set(a for a,b in edges))
    return min(i.bit_count()+len({b for a,b in edges if not (i>>L.index(a))&1})
               for i in range(1<<len(L)))
def verify_kernel(edges,k):
    a,b=zip(*edges)
    fresh=S._atoms(edges,a,b,6,6)
    assert fresh==[e not in edges[:i] for i,e in enumerate(edges)]
    got=list(S._choices(a,b,6,6,fresh,k))
    wanted={}
    for i in range(len(edges)+1):
        m=tau(edges[:i])
        if m>k: break
        wanted[m]=i
    assert [(i,len(C)) for i,C in got]==[(i,m) for m,i in wanted.items()]
    for i,C in got:
        assert all(u in C or 6+v in C for u,v in edges[:i])
count=0
for n in range(1,7):
    for edges in I.permutations(list(I.product(range(2),range(3))),n):
        for k in range(4):
            verify_kernel(edges,k)
            count+=1
for _ in range(400):
    edges=R.choices(list(I.product(range(6),repeat=2)),k=R.randrange(1,31))
    for k in range(6):
        verify_kernel(edges,k)
        count+=1
print("kernel ordered instances",count,flush=True)
def veto(rows):
    return set().union(*(set(I.product(a,b))-set(f) for a,b,f in rows))
def cost(l,s,t):
    return min(3**j*(l*2**v+s*2**u) for j in range(1+t//4) for u in range(1+t-4*j) for v in [t-4*j-u])
def d(r):
    a,b,f=r
    return len(a)*len(b)-len(f)
def pick(n):return R.sample(range(n),R.randint(1,n))
def testfold():
    l,s=R.randint(1,10),R.randint(1,10)
    families=[pick(l) for i in range(R.randint(1,7))],[pick(s) for i in range(R.randint(1,7))]
    rows=[]
    for i in range(R.randint(1,18)):
        a,b=[R.choice(arr)[:] for arr in families]
        R.shuffle(a);R.shuffle(b)
        pairs=R.sample(list(I.product(a,b)),R.randrange(len(a)*len(b)))
        rows.append((a,b,pairs))
    m=max(l,s)
    ws=([[]for i in range(m)],[0]*m,[0]*m)
    fold,tail,(j,u,v)=S.reduce_rows(rows,l,s,ws)
    assert not any(map(any,ws))
    assert veto(rows)==veto(fold+tail)
    assert len(fold)==4*j+u+v
    ordered=sorted(rows[::-1],key=d,reverse=True)
    ed=[(tuple(sorted(a)),tuple(sorted(b)))for a,b,f in ordered]
    assert 3**j*(l*2**v+s*2**u)+sum(map(d,tail))==min(cost(l,s,tau(ed[:i]))+sum(map(d,ordered[i:])) for i in range(len(ed)+1))
    return bool(fold),bool(fold and tail),bool(j)
print("fold cases 3000, folded/mixed/tiled", list(map(sum,zip(*(testfold()for _ in range(3000))))),flush=True)
for i in range(256):
    x,y=divmod(i,16)
    a,b=S.digit_lists(x,1,False),S.digit_lists(y,1,True)
    assert max(len(a),len(b))<=3 and len(set(a)&set(b))==int(not x&y)
for n in (1,255,256,65535,65536):
    com=S.Shared(n)
    for it in range(1000):
        j=R.randrange(20); a=R.getrandbits(4*j); b=R.getrandbits(4*j)&~a
        key=com.common(a,b,j)
        for t in range(j):
            x=(a>>(4*t))%16;y=(b>>(4*t))%16
            assert key>>(4*(j-1-t))&15 in set(S.digit_lists(x,1,False))&set(S.digit_lists(y,1,True))
print("one block pairs 256, chunked 5000",flush=True)
# For unique-letter docs there are no repeated nonempty middles. Test
# full reporting when root optimized via stars and multi-tile keys.
stats=[0,0,0]
for it in range(160):
    m=R.randint(18,70)
    docs=[tuple(R.sample(range(m),m))]
    for k in range(R.randint(4,17)):
        docs.append(tuple(R.sample(range(m),R.randint(m//2,m))))
    docs.extend(docs[1:4])
    idx=ExplicitIndex(docs,[0])
    def missing(w):return set(I.product(w,repeat=2))-set(zip(w,w[1:]))
    expected=missing(docs[0]).difference(*(missing(w) for w in docs[1:]))
    got=list(idx.report())
    assert len(expected)==idx.count()==len(got)
    assert expected=={(a,b)for a,i,j,b in got if i==j}
    stats[0]+=idx.split;stats[1]+=idx.mixed;stats[2]+=idx.tiled
print("unique-letter docs 160, folded/mixed/tiled",stats)
# Literal MAW oracle: every missing word of length >1 is a present prefix
# plus one letter, where the resulting suffix is also present.
def literal(w,alphabet):
    factors={w[i:j] for i in range(len(w)+1) for j in range(i,len(w)+1)}
    return {f+(a,) for f in factors for a in alphabet if f+(a,) not in factors and (f+(a,))[1:] in factors}
def verify_docs(docs,pos):
    sig=max((max(w,default=-1) for w in docs),default=-1)+1
    assert set(range(sig))==set(I.chain.from_iterable(docs))
    mm=[literal(w,range(sig+2)) for w in docs]
    expected=set.intersection(*(mm[i] for i in pos)).difference(*(mm[i] for i in range(len(mm)) if i not in pos))
    idx=ExplicitIndex(docs,pos,extra=2)
    def report(d=None):
        return [r if len(r)==1 else (r[0],)+docs[idx.pivot][r[1]:r[2]]+(r[3],) for r in idx.report(d)]
    all_reports=report()
    assert len(expected)==idx.count()==len(all_reports) and expected==set(all_reports)
    for d in range(-1,len(docs[idx.pivot])+4):
        got=report(d)
        assert idx.count(d)==len(got) and got==[x for x in all_reports if len(x)==d]
    return idx.split,idx.tiled,idx.mixed
cases=0
for docs in I.product([w for d in range(3) for w in I.product(range(2),repeat=d)],repeat=3):
    if set(I.chain.from_iterable(docs))=={1}:continue
    for bitmask in range(1,8):
        verify_docs(docs,[i for i in range(3) if bitmask>>i&1]);cases+=1
print("exhaustive three binary docs length 0..2, dense, all targets",cases,flush=True)
stats=[0]*3
for _ in range(125):
    n=R.randint(5,16); docs=[]
    for i in range(R.randint(5,11)):
        a=R.sample(range(n), n if not i else R.randint(n//2,n))
        w=tuple(f for d in a for f in (n,d))+(n,)
        docs.append(w)
    stats=[a+b for a,b in zip(stats,verify_docs(docs,[0]))]
    perm=R.sample(range(len(docs)),len(docs))
    verify_docs([docs[i][::-1] for i in perm],[perm.index(0)])
print("separator docs and reversed/permuted 125+125; forward folded/tiled/mixed",stats)
import inspect
def mutant(fn,old,new):
    namespace=vars(S).copy()
    body=inspect.getsource(fn)
    assert body.count(old)==1
    exec(body.replace(old,new),namespace)
    return namespace[fn.__name__]
bad=mutant(S._choices,") > limit:",") >= limit:")
edges=[(0,0),(1,0)]
i,C=list(bad([0,1],[0,0],2,1,[True,True],1))[-1]
assert i==2 and C==[0] and not all(u in C or 2+v in C for u,v in edges)
bad=mutant(S._combine,"hits[b] == count[b]","hits[b] >= 1")
rows=[([0],[0,1],[(0,0)]),([0],[0,1],[])]
assert veto([bad(rows,0,[[],[]],[0,0],[0,0])])!=veto(rows)
bad=mutant(S._atoms,"return fresh","return [True]*len(fresh)")
edges=[(0,0),(0,0),(0,1),(1,0)]
assert bad(edges,[0,0,0,1],[0,0,1,0],2,2)!=[e not in edges[:i] for i,e in enumerate(edges)]
print("mutants killed: premature saturation, one cancellation suffices, duplicate edges counted")
