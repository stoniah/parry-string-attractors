"""Independent accounting from actual predecessor/successor sets."""
from itertools import product
from random import Random
from collections import Counter
import sys
stats=Counter()
class Doc:
    def __init__(self,w,p,q):
        self.w=w; self.S=set(w); self.sig=len(self.S); self.L={};self.R={}; self.I={}
        t=p+w+q
        for i in range(1,len(w)+1):
            for j in range(i+1,len(w)+2):
                x=t[i:j];self.L.setdefault(x,set()).add(t[i-1]);self.R.setdefault(x,set()).add(t[j]);self.I.setdefault(x,set()).add(i)
        self.M={x for x in self.L if len(self.L[x])>=2 and len(self.R[x])>=2}
        self.a=len(self.M); self.uR=sum(len(self.R[x]) for x in self.M);self.uL=sum(len(self.L[x]) for x in self.M)
        self.u=min(self.uL,self.uR);self.s=self.sig+2+self.u
        self.root=self.sig+2
        assert 2*self.a<=self.u and 2*(self.uR+self.root)<=self.s**2
def check(A,B):
    stats["pairs"]+=1
    C=A.L.keys()&B.L.keys(); c=len(A.S&B.S)
    F={x for x in C if not A.L[x]&B.L[x]}; G=C-F
    roots={x for x in F if x[:-1] not in F}
    assert len(roots)<=c+min(c*A.a,A.uR)+min(c*B.a,B.uR)
    assert len(roots)<=c+A.uR-A.a+B.uR-B.a
    def side(D,E):
        ex=sum(len(D.R[x])-1 for x in F); assert ex<=D.u-D.a
        groups={}
        for x in G:
            if len(D.R[x])>=2 and len(D.L[x])==1 and len(E.L[x])>=2:
                groups.setdefault(frozenset(E.I[x]),[]).append(x)
        assert len(groups)<=E.a
        for xs in groups.values():
            assert sum(len(D.R[x])-1 for x in xs)<=D.u-D.a and len(xs)<=D.a
        stats["class_charges"]+=len(groups)
        return ex
    eF=side(A,B)+side(B,A)+len(roots); assert eF==sum(len(A.R[x]|B.R[x])-1 for x in F)
    stats["F"]+=len(F);stats["roots"]+=len(roots)
    residual=set()
    jR=jL=A.sig+B.sig-c+3;extra=rem=0;factual=0
    for x in A.M|B.M|C:
        L=A.L.get(x,set())|B.L.get(x,set()); R=A.R.get(x,set())|B.R.get(x,set())
        if len(L)<2 or len(R)<2:continue
        jR+=len(R); jL+=len(L)
        unpaid=R.copy()
        for D in A,B:
            if x in D.M:unpaid-=D.R[x]
        extra+=len(unpaid)
        if x in F:factual+=len(unpaid)
        if x in G:
            for D in A,B:
                if len(D.R[x])>1:unpaid-=D.R[x]
            if unpaid:
                assert not A.R[x]&B.R[x] and len(unpaid)<=2
                rem+=1;residual.add(x)
    a,b,u,v=A.a,B.a,A.u,B.u
    if c:
        assert len(roots)+rem<=c+c*(a+b)
        for D,E in [(A,B),(B,A)]:
            classR=Counter();classS=Counter()
            predecessor={x[:-1]:min(A.L[x[:-1]]&B.L[x[:-1]]) for x in roots if len(x)>1}
            for x in roots:
                if len(x)==1:continue
                y=x[:-1];doc=E if predecessor[y] not in E.L[x] else D
                assert y in doc.M and predecessor[y] not in doc.L[x]
                key=(doc,frozenset(doc.I[y]))
                classR[key]+=1
                assert classR[key]<=min(c,len(doc.R[y])-1)
            for x in residual:
                doc=D if len(D.L[x])>=2 else E
                key=(doc,frozenset(doc.I[x]))
                classS[key]+=1
                assert classS[key]==1 and classR[key]==0
            assert len(roots)+rem<=c+D.uR-D.a+c*E.a
            if D.uR==D.u and D.s>=E.s:
                stats["cheap"]+=1
                jj=D.root+D.uR+E.root+E.uR+extra
                assert jR<=jj<=D.s*E.s
                if E.u>=4:stats["large_v"]+=1
                else:stats["small_v"]+=1
            if len(roots)+rem>c+D.uR-D.a+(c-1)*E.a:stats["mut_less_one"]+=1
        assert extra<=u*b+v*a+2*(u-a+v-b+len(roots)+rem)
    if factual>eF:stats["mut_drop_factor_two"]+=1
    assert extra<=(A.s-1)*(B.s-1)
    assert factual<=2*eF and rem<=a+b
    assert extra<=u*b+v*a+2*(u+v+len(roots))<=A.s*B.s
    stats["nonlocal"]+=extra;stats["remaining"]+=rem
    P,Q=sorted([A,B],key=lambda D:D.s,reverse=True)
    s,t=P.s,Q.s
    assert min(jL,jR)<=s*t-1
def exhaust(S,n):
    W=[''.join(w) for k in range(n+1) for w in product(S,repeat=k)]
    A=[Doc(w,'^','#') for w in W];B=[Doc(w,'#','$') for w in W]
    for a in A:
        for b in B:check(a,b)
    print(S,n,stats,flush=True)
print(sys.version)
exhaust('01',7);exhaust('012',5)
rng=Random(31122026)
for _ in range(3000):
    W=[''.join(rng.choices('01234'[:rng.randrange(1,6)],k=rng.randrange(1,41))) for _ in range(2)]
    check(Doc(W[0],'^','#'),Doc(W[1],'#','$'))
print(stats)
