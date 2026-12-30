"""Independent strengthening of excess §5. No substring comparison or BBWT helpers."""
from itertools import product
from random import Random
from collections import Counter

rng=Random(20161)
stats=Counter()
def trial(z):
    n=len(z)
    stats['words']+=1
    # Finite suffix records by definition
    records=[0]
    for i in range(1,n):
        if z[i:]<z[records[-1]:]: records.append(i)
    records.append(n)
    ends=[b for a,b in zip(records,records[1:]) for q in range(a,b)]
    for h in range(3,n+1):
        hits={}
        for i in range(max(n-2*h+1,0),n-h+1):
            hits.setdefault(z[i:i+h],[]).append(i)
        for group in hits.values():
            if len(group)<3:continue
            p=group[1]-group[0]
            assert all(y-x==p for x,y in zip(group,group[1:]))
            # Check all possible trimmed starts. A subrange can qualify only with
            # nested local suffixes. Its maximal endpoint covers all earlier ends.
            for q in range(len(group)-2):
                start=group[q]
                if not z[start:].startswith(z[start+p:]): continue
                rest=group[q:]
                stats['nested']+=1
                rem=[i for i in rest if i>=ends[start]]
                if len(rem)<3:continue
                stats['at_least_three_remaining']+=1
                d=[ends[i]-i for i in rem]
                assert len(set(d[1:-1]))<=1,(z,h,rest,d)
                if len(rem)>=4:stats['nontrivial']+=1
for n in range(1,13):
    for w in product('ab',repeat=n):trial(''.join(w))
for _ in range(800):
    p=''.join(rng.choices('abc',k=rng.randint(1,6)))
    trial(''.join(rng.choices('abc',k=rng.randint(0,8)))+p*rng.randint(6,23))
print(dict(stats))


def records(w):
    return [i for i in range(len(w)) if all(w[i:]<w[j:] for j in range(i))]
def scale(m,U):
    tau=1
    while U*tau*tau<m: tau*=2
    D=3*tau-1
    B=1<<((D*U).bit_length()-1)
    return tau,D,B
# First full block followed by a factor smaller than F containing the high exit.
F='aa'+'ab'*15
X='ab'*15+'z'
w=F+'aaa'+X
assert records(w)==[0,32] and scale(len(w),2)==(8,23,32)
assert w[35:]==X
i=2
L=w[i:32]; K=L+F*3
assert L<=X and K<X
P='ab'*100
def match(x,p):
    return next((i for i,(a,b) in enumerate(zip(x,p)) if a!=b),len(x))
ell=match(X,P)
lamb=match('',P); mu=match(F*3,P)
assert (ell,lamb,mu)==(30,0,1)
a=c=C=0
Q=X[ell:]
assert (lamb+a,'')<=(C,Q)<(mu+a,(F*3)[mu:]) and Q[0]>P[c]
print('High exit: pair-only mutation gives a false crossing at i=2')
# Changing all residuals to the first in a nonempty E progression.
w='z'*5+'cba'*18
assert scale(len(w),59)==(1,2,64)
block=w[:32]; X=w[32:]; h=16
# Checking global factor endpoints against local ones.
rec=records(w); local=records(block)+[32]
d=[]
for i in range(len(block)):
    if not (h<=32-i<2*h and block[i:]<=X<w[i:]):continue
    e=next(y for y in rec if y>i)
    if e>32:continue
    assert e==next(y for y in local if y>i)
    d.append((i,e-i))
assert d==[(5,1),(8,2),(11,2),(14,2)]
assert sum(y>=2 for _,y in d)==3 and len(d)*(d[0][1]>=2)==0
print('Excess: uniform residual mutation gives 0 instead of 3')
