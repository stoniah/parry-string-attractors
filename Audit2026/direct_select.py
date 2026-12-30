"""No manuscript helper imports. Validate the inversion and direct selection formulas on all binary pairs up to length 5."""
from bisect import bisect_left
from itertools import product
from collections import defaultdict

def runs(w):
    return int(bool(w))+sum(x!=y for x,y in zip(w,w[1:]))

def data(w,z,removed):
    gaps=[]; full=[0]; partial=[0]; block=[[] for _ in range(len(z)+1)]
    for k in removed:
        g=k-len(gaps)
        gaps.append(g)
        block[g].append(w[k])
        partial.append(runs(w[:k+1])-runs(w[:k+1-len(block[g])]))
        # Full is only used at completed gap boundaries.
        full.append(runs(w[:k+1]+z[g:g+1])-runs(z[:g+1]))
    return w, removed, gaps, full, partial

def locate(A,B,j):
    u,ra,ga,fa,ta=A
    v,rb,gb,fb,tb=B
    def aligned(k):
        x=bisect_left(ra,k)
        s=k-x
        a=bisect_left(ga,s)
        b=bisect_left(gb,s)
        return s,b,runs(u[:k])-(ta[x] if x>a else 0)-fa[a]+fb[b]
    # Emulate direct descent on a balanced tree of base positions.
    l,r=0,len(u)
    if aligned(r)[2]>j:
        while r>l+1:
            mid=(l+r)//2
            if aligned(mid)[2]>j: r=mid
            else: l=mid
    else:
        l=r
    s,b,start=aligned(l)
    end=bisect_left(gb,s+1)
    # First insertion whose cumulative incoming cost in that gap crosses j
    i=bisect_left(tb,j+1-start,b+1,end+1)
    if i<=end: return s+i-1
    # The crossing survivor, or length when j is outside the output
    return s+end

if __name__=='__main__':
    by_survivor=defaultdict(list)
    for n in range(6):
        for w in product('01',repeat=n):
            for mask in range(1<<n):
                rem=[i for i in range(n) if (mask>>i)&1]
                z=tuple(x for i,x in enumerate(w) if i not in rem)
                by_survivor[z].append(data(w,z,rem))
    calls=pairs=0
    for family in by_survivor.values():
        for A,B in product(family,repeat=2):
            v=B[0]
            starts=[i for i,x in enumerate(v) if not i or v[i-1]!=x]+[len(v)]
            pairs+=1
            for j,expected in enumerate(starts):
                result=locate(A,B,j)
                assert expected==result,(A,B,j,expected,result)
                calls+=1
    print(pairs,calls)
