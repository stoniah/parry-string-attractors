"""Read-only math oracle. All candidate structures are rebuilt per prefix."""
from collections import defaultdict, Counter
import sys
print(sys.version)
def bad(w):
    masks={x:sum(1<<j for j,z in enumerate(w) if z==x) for x in set(w)}
    M=defaultdict(int)
    for i in range(len(w)):
        for j in range(i+1,len(w)+1):
            M[w[i:j]]|=(1<<j)-(1<<i)
    D={v for v,m in M.items() if all(mm&~m for mm in masks.values())}
    return D,{v for v in D if not any(t in v and t!=v for t in D)},M
def groups(w):
    C=set()
    raw=set()
    anchors={}
    for y,m in Counter(w).items():
        if m<2: continue
        occ=[i for i,z in enumerate(w) if z==y]
        u=''
        while occ[0]>len(u) and len({w[i-len(u)-1] for i in occ})==1:
            u=w[occ[0]-len(u)-1]+u
        d=len(u)+1
        L=defaultdict(list)
        for i in occ:
            L[w[i-d] if i>=d else None].append(i)
        for x,J in L.items():
            if x is None or x==y:continue
            t=x+u+y
            raw.add(t)
            if len(J)<w.count(x):
                C.add(t)
                anchors[t]=next((v[0],x,u) for k,v in L.items() if k!=x)
        chains=[]
        for i in occ:
            if not chains or i-chains[-1][-1]!=d:chains.append([])
            chains[-1].append(i)
        lo=min(chains,key=len)
        if len(lo)<max(map(len,chains)):
            t=y+(u+y)*len(lo)
            raw.add(t)
            C.add(t)
            anchors[t]=(lo[-1],None,u)
            assert m-len(lo)*len(chains)==sum(w.startswith(t,i) for i in occ)
    return C,raw,anchors
def visit(w,previous):
    D,B,M=bad(w)
    C,raw,A=groups(w)
    assert B<=C<=D,(w,B,C,D)
    assert len(raw-previous)<=2,(w,raw,previous)
    for t in B:
        i,x,u=A[t]
        if x:
            assert x not in u
            X=[j for j,z in enumerate(w) if z==x]
            T=[j for j in X if w.startswith(t,j)]
            left,right=0,len(T)
            while left<right:
                mid=(left+right)//2
                if X[mid]==T[mid]:left=mid+1
                else:right=mid
            assert not M[t]>>X[left]&1
        for z in set(w):
            if z==x:continue
            j=w.rfind(z,0,i+1)
            if j<0:j=w.index(z)
            assert not M[t]>>j&1,(w,t,z,i,j)
    return raw
def rec(w,m,n,Q):
    if len(w)==n:return 0
    ct=0
    for z in range(m+1):
        s=w+str(z)
        R=visit(s,Q)
        ct+=1+rec(s,max(m,z+1),n,R)
    return ct
print('restricted growth prefixes <=10',rec('',0,10,set()))
