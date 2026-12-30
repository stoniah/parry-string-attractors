"""Independent checks for one-query.md and the direct selection formulas.
Uses proposed generator and non-private nuisance formulas. Replaces cross term with known within-side
sums only, computes private groups independently from clipped keys, and checks direct suffix sentinel,
rotation, Duval single-factor and rounding. No claim to implement preprocessing complexity.
Additional direct-base and sliding piece selection test uses literal run prefixes.
"""
from one_query import code, formula, join, summary
from random import Random
from itertools import product
from collections import defaultdict
def fact(w):
    i=0
    while i<len(w):
        j=i+1;k=i
        while j<len(w) and w[k]<=w[j]:
            k=(i if w[k]<w[j] else k+1);j+=1
        while i<=k:
            yield w[i:i+j-k];i+=j-k
def real(w,dollar):
    s=w+'$' if dollar else w
    order=sorted(range(len(s)),key=(lambda i:s[i:]) if dollar else (lambda i:s[i:]+s[:i]))
    return 1+summary(''.join(s[i-1] for i in order))[2]
def private(w,D,s):
    m=defaultdict(list)
    for i,c in enumerate(w):
        if c!='0':continue
        j=w.index('1',i)
        if j==len(w)-1:continue
        t=w.index('1',j+1)-j-1
        if t in ([3,4,1] if s else [5,6,2]):
            m[j-i,t].append((w[i:i+D],int(w[i-1])))
    out={}
    for key,v in m.items():
        v.sort()
        assert len(set(q[0] for q in v))==len(v)
        out[key]=summary([q[1] for q in v])
    return out
rng=Random(978214)
count=0
mw=0
for k,h,q,n in [(1,1,1,4),(1,2,1,16),(2,1,1,16),(2,2,1,256),(3,3,1,15),(3,2,2,10),(5,5,1,3),(3,4,3,3),(2,7,3,2)]:
    w=(2*k+3).bit_length()
    v=(q*h-1).bit_length()
    D=(13+7*w+3)+2*(9+12+11*v+7*w+7*v+3)
    for trial in range(n):
        X=[(trial>>i)&1 for i in range(2*k*h)] if n==(1<<(2*k*h)) else [rng.randrange(2) for i in range(2*k*h)]
        A=[X[h*i:h*(i+1)] for i in range(k)]
        B=[X[k*h+k*i:k*h+k*(i+1)] for i in range(h)]
        blocks=code(A,B,q)
        L=[private(''.join(blocks[i:k+4]),D,0) for i in range(k)]
        R=[private(''.join(blocks[k+2:k+5+j]),D,1) for j in range(k)]
        for i,j in product(range(k),repeat=2):
            W=''.join(blocks[i:k+5+j])
            assert list(fact(W))==[W]
            p=formula(A,B,i,j,q,L[i],R[j])
            p[7,11]=(1,1,q*sum(x!=y for S in (A[i:]+[[0]*h,[1]*h],[[1]*h,[0]*h]+list(zip(*B))[:j+1]) for a,b in zip(S,S[1:]) for x,y in zip(a,b)))
            baseline=1+join([p[t] for t in sorted(p,reverse=True)])[2]
            for sentinel in [0,1]:
                r=real(W,sentinel)
                for error in set([1-q,0,q-1]):
                    numerator=q*(sum(A[i])+sum(b[j] for b in B))-(r+error-baseline-2*sentinel)
                    assert (numerator+q)//(2*q)==sum(a*b[j] for a,b in zip(A[i],B))
            count+=1
            mw=max(mw,len(W))
    print(k,h,q,count,mw,flush=True)
from direct_select import data, locate
import bisect
rng=Random(235612)
cnt=0
for t in range(500):
    z=''.join(rng.choices('abcd',k=rng.randrange(50)))
    def side():
        g=sorted(rng.choices(range(len(z)+1),k=rng.randrange(100)))
        w=list(z)
        r=[]
        for i,k in enumerate(g):
            r.append(k+i)
            w.insert(k+i,rng.choice('abcd'))
        return data(''.join(w),z,r)
    A,B=side(),side()
    def starts(w): return [i for i,x in enumerate(w) if not i or x!=w[i-1]]
    su=starts(A[0])
    sv=starts(B[0])
    pieces=[]
    a=b=0
    for s in sorted(set(A[2]+B[2]+[len(z)])):
        x=s+bisect.bisect_left(B[2],s)
        y=s+bisect.bisect_right(B[2],s)
        if b<x:pieces.append((b,x,a))
        for i in range(x,y):pieces.append((i,i+1,-1))
        b=y;a=s+bisect.bisect_right(A[2],s)
    ends=[bisect.bisect_left(sv,y) for x,y,u in pieces]
    for j,pos in enumerate(sv+[len(B[0])]):
        assert locate(A,B,j)==pos
        if j==len(sv):continue
        x,y,u=pieces[bisect.bisect_right(ends,j)]
        f=bisect.bisect_right(sv,x)
        if f>j: assert pos==x
        else: assert pos==x+su[bisect.bisect_right(su,u)+j-f]-u
        cnt+=1
print(cnt)
