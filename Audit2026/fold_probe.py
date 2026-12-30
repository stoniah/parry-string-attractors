"""PYTHONPATH=. python3 -BP Audit2026/fold_probe.py"""
import itertools as it
import sys
import random
from ExactLength import stars as st
print(sys.version, flush=True)
def workspace(n):
    return [[] for _ in range(n)], [0]*n, [0]*n
def sub(ss):
    return [list(z) for i in range(len(ss)+1) for z in it.combinations(ss,i)]
def veto(r):
    a,b,f=r
    assert len(set(a))==len(a) and len(set(b))==len(b) and len(set(f))==len(f)
    box=set(it.product(a,b))
    assert set(f)<box
    return box-set(f)
def union(rr):
    return set.union(*(veto(r) for r in rr))
def size(rr):
    return sum(len(x) for r in rr for x in r)
def test(rows,n):
    w=workspace(n)
    target=union(rows)
    for i in [0,1]:
        a=st._prefold(rows,i,w)
        assert w==workspace(n) and union(a)==target and size(a)<=size(rows)
        b=st._prefold(a,1-i,w)
        assert w==workspace(n) and union(b)==target and size(b)<=size(a)
    a,b,(j,h,k)=st.plan_rows(rows,n,n,w)
    assert w==workspace(n) and union(a+b)==target and size(a+b)<=size(rows)
    assert len(a)==4*j+h+k
def witnesses(m):
    A=list(range(m))
    B=list(range(m,2*m))
    X=2*m
    def doc(i,j):
        return ([A[i]] if i>=0 else [])+([B[j]] if j>=0 else [])+[c for k in A for c in (A[(k+(i==k))%m],X,B[(k+(j==k))%m])]
    def light(k):
        ks=[k,(k+1)%m]
        return [A[z] for z in A if z not in ks]+[B[z] for z in A if z not in ks]+[c for z in ks for c in (A[z],X,B[z])]
    pivot=doc(-1,-1)
    first=[doc(i,-1) for i in A]+[doc(-1,j) for j in A]+[light(z) for z in A]
    second=[doc(i,j) for i in A for j in A]
    def row(d):
        assert set(d)==set(pivot)
        f={(d[t-1],d[t+1]) for t in range(1,len(d)-1) if d[t]==X}
        return list({a for a,b in f}),list({b for a,b in f}),list(f)
    w=workspace(2*m+1)
    for i,docs in enumerate([first,second]):
        rows=list(map(row,docs))
        E={(frozenset(a),frozenset(b)) for a,b,f in rows}
        assert len(E)==len(rows)
        if i==0:
            assert len({a for a,b in E})==len({b for a,b in E})==2*m+1
            assert len({a for a,b in E if len(a)==2})==len({b for a,b in E if len(b)==2})==m
            assert [len(veto(r)) for r in rows]==[m*(m-2)]*(2*m)+[2]*m
        else:
            assert len({a for a,b in E})==len({b for a,b in E})==m
            assert [len(veto(r)) for r in rows]==[(m-1)**2-m+(a==b) for a,b in it.product(A,repeat=2)]
        base=st.reduce_rows(rows,m,m,w)
        actual=st.plan_rows(rows,m,m,w)
        assert st._budget(actual,m,m)==[5*m,3*m][i]
        assert union(actual[0]+actual[1])==union(rows)
        root=[(list(set(d)),list(set(d)),list(set(zip(d,d[1:])))) for d in docs]
        assert st._budget(st.plan_rows(root,2*m+1,2*m+1,w),2*m+1,2*m+1)==3*(2*m+1)
        print('m',m,'family',i+1,'raw X',st._budget(base,m,m),'final X',st._budget(actual,m,m),flush=True)
for m in (4,5,8,12,17,24):witnesses(m)
allrows=[(a,b,f) for a,b in it.product(sub([0,1]),repeat=2) for f in sub(list(it.product(a,b)))[:-1]]
for i,rs in enumerate(it.combinations_with_replacement(allrows,3),1):test(list(rs),2)
print('exhaustive triples',i,len(allrows),flush=True)
rng=random.Random(30131)
for _ in range(1200):
    n=rng.randrange(2,8)
    def row():
        a,b=[rng.sample(range(n),rng.randrange(1,n+1)) for _ in range(2)]
        cells=list(it.product(a,b))
        return a,b,rng.sample(cells,rng.randrange(len(cells)))
    test([row() for i in range(rng.randrange(1,21))],n)
print('random 1200 OK')
# Deliberately break exception aggregation, only on the synthetic second merge.
from inspect import getsource
for new_cond in ('hits[b] > 0','hits[b] == len(group)'):
    ns={}
    exec(getsource(st._combine).replace('hits[b] == count[b]',new_cond),ns)
    orig=st._combine
    for i,rs in enumerate(it.combinations_with_replacement(allrows,3),1):
        w=workspace(2)
        a=st._prefold(list(rs),0,w)
        if len(a)!=2 or set(a[0][1])!=set(a[1][1]):continue
        try:
            st._combine=ns['_combine']
            b=st._prefold(a,1,w)
        finally:
            st._combine=orig
        if union(b)!=union(rs):
            print('killed',new_cond,'case',i,rs,'symmetric difference',union(b)^union(rs))
            break
    else: raise RuntimeError(new_cond)
