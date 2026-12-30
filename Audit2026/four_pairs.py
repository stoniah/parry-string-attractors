"""Independent expanded checks of the strengthened paired-cut bound."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import permutations, zip_longest
from functools import cmp_to_key
from collections import Counter
import sys
def compare_rows(x,y):
    return int(x+y>y+x)-int(x+y<y+x)
def transform(w):
    rows=[]
    while w:
        i=min(range(len(w)),key=lambda i:w[i:])
        f=w[i:]
        rows.extend(f[j:]+f[:j] for j in range(len(f)))
        w=w[:i]
    return tuple(x[-1] for x in sorted(rows,key=cmp_to_key(compare_rows)))
def weave(x,y):
    return tuple(i for pair in zip_longest(x,y) for i in pair if i is not None)
def shift(w,i=1):
    return w[i:]+w[:i]
cnt=Counter()
for q in range(3,8):
    P=(q+1,)
    D=tuple(range(3,q+1))
    C=D[::-1]+(1,)
    pi,=[w for w in permutations(range(1,q+1)) if transform(w)==(2,)+C]
    assert pi[-1]==2
    for k in sorted(set(range(1,15))|{q*q+1}):
        n=k+q
        first={}
        for i in range(k+1):
            t=(i+1)%(k+1)
            w=P*(k-t)+pi+P*t
            assert shift(pi+P*k,q+t if t<k else 0)==w
            first[i]=shift(transform(w))
            assert first[i]==C+P*i+(2,)+P*(k-i)
            cnt['first']+=1
        sched=set()
        for r in range(k):
            for s in range(1,k-r+1):
                z=k-r-s
                x=P*z+C+P*r+(2,)+P*s
                y=P*(z+1)+(2,)+P*(s-1)+C+P*r
                for a,w in [(r,x),(k-s+1,y)]:
                    off,=[l for l in range(n) if shift(first[a],l)==w]
                    assert (a,off) not in sched
                    sched.add((a,off))
                u,v=transform(x),transform(y)
                wx=weave(P*s+(2,),P*r+(1,))
                wy=weave(P*r+(1,),P*(s-1)+(2,))
                assert u==wx[:2]+D+wx[2:]+P*z
                assert v==wy[:1]+D+wy[1:]+P*(z+1)
                assert shift(u)==v
                cnt['pairs']+=1
                cnt['reverse-shift detected']+=int(shift(v)!=u)
                cnt['swap-tie detected']+=int(weave(P*r+(1,),P*s+(2,))!=wx)
                cnt['r0']+=int(r==0)
                cnt['s1']+=int(s==1)
                cnt['z0']+=int(z==0)
        assert len(sched)==k*(k+1)
        cnt['contents']+=1
print(sys.version)
print(cnt)
