"""Compare the gap formulas to the periodic row definition. Run without -O."""
if not __debug__:
    raise RuntimeError("Enable assertions")
# independent check of rank and D/Q formulae
from itertools import product
from functools import cmp_to_key
from collections import Counter
import random
rng=random.Random(920004)
stats=Counter()

def bb(w):
    # least suffix peels last Lyndon factor, direct xy vs yx periodic rotations
    rows=[]
    while w:
        j=min(range(len(w)),key=lambda i:w[i:])
        y,w=w[j:],w[:j]
        rows.extend(y[i:]+y[:i] for i in range(len(y)))
    def cmp(x,y):
        return (x+y>y+x)-(x+y<y+x)
    return ''.join(x[-1] for x in sorted(rows,key=cmp_to_key(cmp)))

def token_forward(w,mut=0):
    z=[];g=[];u=0
    for ch in w:
        if ch=='a': u+=1
        else: z.append(ch);g.append(u);u=0
    q=len(g)
    v=[(-gi,c) for gi,c in zip(g,z)]
    if mut==1: v=[(gi,c) for gi,c in zip(g,z)]
    C=[None]*q;P=[None]*q
    i=0
    while i<q:
        j=i+1;k=i
        while j<q and v[k]<=v[j]:
            k=k+1 if v[k]==v[j] else i
            j+=1
        p=j-k
        while i<=k:
            for t in range(i,i+p):
                P[t]=z[t-1 if t>i else i+p-1]
                period=v[t+1:i+p]+v[i:t+1]
                C[t]=(z[t], (period*((2*q)//p+1))[:2*q], t)
            i+=p
    out=['a']*len(w)
    for j in range(q):
        order=sum((g[k]>=g[j] if mut!=2 else g[k]==g[j]) and C[k]<C[j] for k in range(q))
        r=(u if mut!=3 else 0)+sum(max(0,g[k]-g[j]) for k in range(q))+order
        if out[r]!='a':return 'collision'
        out[r]=P[j]
    return ''.join(out)

def check(w):
    y=bb(w)
    x=token_forward(w)
    assert x==y,(w,x,y)
    stats['B']+=1
    for mut in [1,2,3]:
        if stats['mut'+str(mut)]==0 and token_forward(w,mut)!=y:
            stats['mut'+str(mut)]+=1
            print('mutant killed',mut,w,y,token_forward(w,mut),flush=True)

def chain(D,C,r,ell):
    # formula in m=r+ell; d=q denotes Q
    d=len(D);z=D+C;q=len(z)
    h,s=divmod(r,d)
    order=sorted(range(q),key=lambda j:z[j])
    # terminal high rank (mod d for chain-head j); next inverse-LF jumps into D,C
    nxt=[order[(j-s)%d if j<d else j] for j in range(q)]
    cycles=[];done=set()
    for i in range(q):
        if i in done: continue
        j=i;part=''
        while j not in done:
            done.add(j)
            part+='a'*(h+(j<s) if j<d else 0)+z[nxt[j]]
            j=nxt[j]
        cycles.append(part)
    return ''.join(reversed(cycles))+'a'*ell

def invtest(z,m):
    q=len(z)
    for d in range(1,q):
        D,C=z[-d:],z[:-d]
        y=chain(D,C,m,0)
        assert bb(y)==D+'a'*m+C,(z,m,d,y)
        stats['D']+=1
        stats['Dsmall']+=(m<d)
    for r in range(m+1):
        y=chain(z,'',r,m-r)
        assert bb(y)=='a'*(m-r)+z+'a'*r,(z,m,r,y)
        stats['Q']+=1

for n in range(1,10):
    for w in product('abc',repeat=n):
        if set(w)-{'a'}:check(''.join(w))
for q in range(1,8):
    for zz in product('bc',repeat=q):
        for m in range(1,2*q+2):
            invtest(''.join(zz),m)
for _ in range(600):
    q=rng.randrange(1,30)
    w=''.join('a'*rng.randrange(10)+rng.choice('bcdefgh') for j in range(q))+'a'*rng.randrange(6)
    check(w)
for _ in range(100):
    q=rng.randrange(2,20)
    invtest(''.join(rng.choices('bcdefg',k=q)),rng.randrange(1,50))
print(stats)
