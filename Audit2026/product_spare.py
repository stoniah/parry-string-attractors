"""Maximize the charge over fixed predecessors independently for each parent."""
from itertools import product
from collections import defaultdict, Counter
from random import Random
stats = Counter()
witness = {}
def words(k,n):
    for l in range(n+1):
        for w in product('abcd'[:k],repeat=l): yield ''.join(w)
def context(w,i):
    left,right,starts,rel = [defaultdict(set) for _ in range(4)]
    for j in range(len(w)):
        for t in range(j+1,len(w)+1):
            x=w[j:t]
            l=w[j-1] if j else '<'+str(i)
            r=w[t] if t<len(w) else '>'+str(i)
            left[x].add(l)
            right[x].add(r)
            starts[x].add(j)
            rel[x].add((l,r))
    reps={frozenset(starts[x]):x for x in left if len(left[x])>1 and len(right[x])>1}
    rep={x:reps[frozenset(starts[x])] for x in left if len(left[x])>1}
    root=len(set(w))+2
    return (w,left,right,rel,rep,root+sum(len(right[x]) for x in reps.values()),
            root+sum(len(left[x]) for x in reps.values()))
def check(A,B):
    stats['pairs']+=1
    C=A[1].keys() & B[1].keys()
    c=len(set(A[0])&set(B[0]))
    F={x for x in C if not A[1][x]&B[1][x]}
    root=defaultdict(set)
    residual=[defaultdict(set),defaultdict(set)]
    for x in F:
        if len(x)>1 and x[:-1] not in F: root[x[:-1]].add(x[-1])
    for x in C-F:
        if A[2][x]&B[2][x]: continue
        for i,D in enumerate((A,B)):
            if len(D[1][x])>1:
                y=D[4][x]
                assert y.startswith(x)
                residual[i][y].add(x)
                stats['strict_prefix']+=x!=y
    for i,D in enumerate((A,B)):
        got=0
        for x in root.keys() | residual[i].keys():
            choices=A[1].get(x,set())&B[1].get(x,set())
            possible=[{z for z in root[x] if (d,z) not in D[3][x]} for d in choices]
            possible.append(set())
            highest=max(map(len,possible))
            fee=highest+len(residual[i][x])
            if not fee: continue
            assert not (highest and residual[i][x])
            assert D[4][x]==x
            cap=min(c,len(D[2][x])-1)
            assert fee<=cap
            got+=fee
            if len(set.union(*possible))>cap: witness.setdefault('vary_d',(A[0],B[0],i,x,choices,root[x]))
            stats['multiple_com_predecessors']+=highest>0 and len(choices)>1
            stats['r_minus_one_tight']+=highest==len(D[2][x])-1
        a=len(set(D[4].values()))
        assert got<=min(a*c,D[5]-len(set(D[0]))-2-a)
    fwd,rev=[len(set(A[0]+B[0]))+3]*2
    new=0
    for x in A[1].keys()|B[1].keys():
        l=A[1].get(x,set())|B[1].get(x,set())
        r=A[2].get(x,set())|B[2].get(x,set())
        if min(len(l),len(r))<2: continue
        fwd+=len(r)
        rev+=len(l)
        unmatched=r.copy()
        for D in (A,B):
            if x in D[4] and D[4][x]==x: unmatched-=D[2][x]
        new+=len(unmatched)
    s,t=min(A[5:]),min(B[5:])
    assert min(fwd,rev)<=s*t
    assert new<=(s-1)*(t-1)
    if c and A[5]<=A[6]:
        u,v=s-2-len(set(A[0])),t-2-len(set(B[0]))
        a,b=len(set(A[4].values())),len(set(B[4].values()))
        assert new<=u*b+v*a+2*(u-a+v-b+c+min(c*a,u-a)+c*b)
for k,n in [(2,7),(3,5)]:
    for A,B in product(*[[context(w,i) for w in words(k,n)] for i in [0,1]]):
        check(A,B)
rng=Random(513829)
for _ in range(1000):
    check(*(context(''.join(rng.choices('abcd'[:rng.randrange(2,5)],k=rng.randrange(1,35))),i) for i in [0,1]))
print(stats,witness)
