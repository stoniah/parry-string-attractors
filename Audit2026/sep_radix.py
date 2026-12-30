"""Compact trie oracle, mutations and endpoint EBF checks. Run with PYTHONPATH=."""
from itertools import product
from random import Random


from ExactLength.ebf_ov import compressed as comp
seed=654789
rng=Random(seed)
def verify(w, seq):
    alpha=sorted({a for a,_ in seq})
    k=len(alpha)+w
    t=[k]
    for a,l in seq:
        t.append(w+alpha.index(a))
        t.extend(range(l))
    t.append(k+1)
    n=len(t)
    child=[{}]
    finals=[set()]
    for i in range(n):
        node=0
        for j in range(i,n):
            finals[node].add(n-j)
            if t[j] not in child[node]:
                child[node][t[j]]=len(child)
                child.append({})
                finals.append(set())
            node=child[node][t[j]]
        finals[node].add(0)
    def key(v):
        return frozenset(finals[v])
    source={}
    for v,row in enumerate(child):
        if len(row)==1:
            continue
        r={}
        for a,u in row.items():
            l=1
            while len(child[u])==1:
                u=next(iter(child[u].values()))
                l+=1
            r[a]=(key(u),l)
        assert source.setdefault(key(v),r)==r
    g,ab,_=comp(seq,w)
    assert ab==list(range(w))+alpha
    assert len(g)==len(source)
    keys=[None]*len(g)
    keys[0]=key(0)
    for i,row in enumerate(g):
        assert len(row)==len(source[keys[i]])
        assert len({a for a,u,l in row})==len(row)
        for a,u,l in row:
            target,length=source[keys[i]][a]
            assert u>i and length==l and keys[u] in (None,target)
            keys[u]=target
    assert set(keys)==set(source)
    return 1
tot=0
for w,s in [(1,6),(2,5),(3,4)]:
    for size in range(1,s+1):
        for seq in product(list(product(range(w,w+2),range(w+1))),repeat=size):
            if max(l for _,l in seq)==w: tot+=verify(w,seq)
print("exhaustive",tot)
for i in range(400):
    w=rng.randint(1,11)
    size=rng.randint(1,25)
    b=w+size+3
    seq=[(rng.choice([w,w+1,b*b-1,b*b] if i%2 else [w,w+1,b*b-1]),rng.randrange(w+1)) for _ in range(size)]
    seq[0]=(seq[0][0],w)
    verify(w,seq)
print("randomized",400,seed)
src=open('ExactLength/ebf_ov.py').read()
for what,rep in [('width-lengths[i]','lengths[i]'),('width-lengths[i]','(lengths[i]+1)%(width+1)'),('1+min(lengths[v], lengths[w])','min(lengths[v], lengths[w])'),('delta-1, u, w','delta, u, w'),('count[v], shortest[v]','count[v], 0')]:
    ns={}
    assert what in src
    exec(src.replace(what,rep),ns)
    comp=ns['compressed']
    for size in range(1,6):
        try:
            for seq in product(list(product(range(2,4),range(3))),repeat=size):
                if max(l for _,l in seq)==2: verify(2,seq)
        except Exception as e:
            print(what,seq,type(e).__name__)
            break
    else:
        print("survived",what,rep)
        assert rep=="lengths[i]"

# Direct set oracle for the untagged endpoint.
from itertools import product
from functools import lru_cache
@lru_cache(None)
def all_ebf(s):
    left,right={},{}
    for i in range(len(s)+1):
        for j in range(i,len(s)+1):
            t=s[i:j]
            if i:left.setdefault(t,set()).add(s[i-1])
            if j<len(s):right.setdefault(t,set()).add(s[j])
    return {s[i:j] for i in range(len(s)) for j in range(i+2,len(s)+1) if min(len(left[s[i+1:j-1]]),len(right[s[i+1:j-1]]))>1}
@lru_cache(None)
def base(n,d):
    M=n*(d+1)
    def x(j):return tuple(range(1,j+1))
    rows=tuple(range(n))
    def doc(w,r,c,sign=1,guard=False):
        full=tuple(a for m in tuple(-10-i-sign*n for i in r)+(-1,-2) for a in (m,)+x(w))+(-3,)
        if guard:return full
        return full+tuple(a for j in c for a in (-4,)+x(j))+(-5,)
    cols=range(1,M+1)
    fixed=(all_ebf(doc(M+1,rows,cols))-all_ebf(doc(M+1,rows,cols,guard=True))-all_ebf(doc(M+1,rows,cols,sign=-1))-all_ebf(doc(M+1,rows,range(n+1,M+1))))
    return fixed,x,doc
tot=0
for n,d in [(1,1),(2,1),(3,1),(2,2),(3,2)]:
    fixed,x,doc=base(n,d)
    assert len(fixed)==n*n
    for v in product(range(2**d),repeat=2*n):
        a,b=v[:n],v[n:]
        got=fixed
        for k in range(d):
            got=got-all_ebf(doc(n+1,[i for i in range(n) if a[i]>>k&1],[j+1 for j in range(n) if b[j]>>k&1]))
        assert got=={(-10-i-n,)+x(j+2) for i in range(n) for j in range(n) if not a[i]&b[j]}
        tot+=1
print(tot)
