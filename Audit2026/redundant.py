"""Smallest rejected exclusion and direct check after dropping redundant exclusions."""
from tails import build,_Index
from itertools import product
count=0
for n in range(8):
    for w in product(range(min(n,3)),repeat=n):
        if set(w)!=set(range(len(set(w)))):continue
        W,edges,loc,follow=build(w)
        obj=_Index(edges)
        for A,a in loc.items():
            for B,b in loc.items():
                if not (B<A and a[1]):continue
                for skip in range(len(set(w))):
                    ans=[len(x) for x in A-B if x[0]!=skip]
                    if not ans:continue
                    count+=1
                    if count==1: print('first formerly rejected',w,edges,A,B,skip)
                    assert obj._outside(a,b,skip) in ans
print('additional originally rejected calls after repair',count)
