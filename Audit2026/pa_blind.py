"""Parry blind oracle. Execute with Python >= 3.10, assertions enabled."""
from itertools import product,combinations
from random import Random
from collections import Counter
import sys
rng=Random(170291)
cnt=Counter()
def bits(m):
    while m:
        b=m&-m
        yield b
        m-=b
def masks(w,mode='ordinary'):
    """Each distinct substring of each required trim gives one independent constraint."""
    n=len(w)
    trims=[(0,0)] if mode=='ordinary' else product((0,1),repeat=2)
    all_masks=set()
    for l,r in trims:
        a={}
        for i in range(l,n-r):
            delta=(1<<(i+1))-(1<<i)
            for j in range(i+1,n-r+1):
                m=delta
                if l and 'L' in mode and w[i-1]!=w[i]: m|=1<<(i-1)
                if r and 'R' in mode and w[j-1]!=w[j]: m|=1<<j
                k=w[i:j]
                a[k]=a.get(k,0)|m
                delta|=1<<j
        all_masks.update(a.values())
    return sorted(all_masks,key=int.bit_count)
def possible(edges,t):
    if not edges: return True
    if not t: return False
    if t==1:
        m=edges[0]
        for c in edges[1:]:
            m &= c
            if not m: return False
        return True
    return any(possible([c for c in edges if not c&b],t-1) for b in bits(edges[0]))
def hit(edges,*M):
    m=sum(1<<(i-1) for i in set(M))
    return all(c&m for c in edges)
def expand(v,p,q):
    return ''.join('0'*(p if x=='0' else q)+'1' for x in v)
def T(v,u):
    s='1'+expand(v,u,u-1)
    return s[int(v[0]=='0'):len(s)-int(v[-1]=='0')]
def certificate(v):
    if v[0]==v[-1]:
        return any(possible(masks(v,a),2) for a in ('L','R'))
    return possible(masks(v,'LR'),2)
def arbitrary():
    for n in range(2,12):
        for x in product('01',repeat=n):
            w=''.join(x)
            if '11' in w or '1' not in w: continue
            c=certificate(w)
            assert c==certificate(w[::-1])
            cnt['mixed_without_11']+=1
            for u in (2,3,6):
                t=T(w,u)
                assert t[::-1]==T(w[::-1],u)
                assert t[0]==w[0] and t[-1]==w[-1]
                assert possible(masks(t),2)==c,(w,u,c)
                cnt['one_map']+=1
    for _ in range(90):
        w=''.join(rng.choice(('0','01')) for _ in range(rng.randrange(9,24)))
        if '1' not in w: continue
        if rng.randrange(2):w=w[::-1]
        c=certificate(w)
        u=rng.randrange(2,8)
        assert possible(masks(T(w,u)),2)==c,(w,u,c)
        cnt['random_one_map']+=1
def language(seq,N):
    x,y='0','1'
    for p,q in seq:
        x,y=x*p+y,x*q+y
        if min(len(x),len(y))>=N:break
    assert min(len(x),len(y))>=N
    # tail bigrams are always precisely 00,01,10 so this exhausts factors
    for i in range(1,N+1):
        yield {w[j:j+i] for w in (x+x,y+x,x+y) for j in range(len(w)-i+1)}
def shortest(us,p,q,P,Q,tail):
    def W(a,c,b):return '0'*a+'1'+expand(c,p,q)+'0'*b
    if p>=2*q+3-int(bool(us)):
        v=W(0,'01',q+1); h=2
    elif 2 in (P,Q):
        v=W(0,'1001',0); h=3
    else:
        v=W(q+1,'010',q+1); h=4
    n=len(v)
    A=B=1
    for u in us:A,B=u*A+B,(u-1)*A+B
    N=A*n-(A-B)*(h+1)
    for u in us[::-1]:v=T(v,u)
    assert len(v)==N and (v==v[::-1])==(h!=2)
    seq=[(u,u-1) for u in us]+[(p,q),(P,Q)]+[tail]*16
    for i,words in enumerate(language(seq,N),1):
        bad=set()
        assert {w[::-1] for w in words}==words
        for w in words:
            if not possible(masks(w),2):bad.add(w)
            if i<=20 or w in bad or rng.randrange(20)==0:
                assert possible(masks(w,'strict'),3),w
                cnt['simultaneous_3']+=1
            cnt['factor_occurrence_classes']+=1
        assert bad==({v,v[::-1]} if i==N else set()),(seq,i,N,bad,v)
    cnt['delayed' if us else 'direct']+=1
    cnt['max_len']=max(cnt['max_len'],N)
def switch():
    D=[(p,q) for p in range(2,5) for q in range(1,p)]
    for seq in list(product(D,repeat=3))+[tuple(rng.sample(D,4)) for i in range(25)]:
        x,y='0','1'
        L=[1];M=[1]
        for n,(p,q) in enumerate(seq,1):
            x,y=x*p+y,x*q+y
            L.append(len(x));M.append(len(y))
            if n==len(seq):break
            P,Q=seq[n]
            a=sum(L[:-1]); s=sum(M[1:-1]); b=len(x)-s;e=L[-2]-s
            Tn=2*len(x)-L[-2]-1
            w=x*P+y
            if n==1:
                for m in range(1,L[1]):assert hit(masks(w[:m]),1)
            for m in range(len(x),min(len(w),85)):
                E=masks(w[:m])
                early=hit(E,a,b)
                late=hit(E,e,len(x))
                assert early or m>Tn
                assert late or m<Tn
                if n>1:assert (early and late)==(m==Tn),(seq,n,m,Tn,early,late)
                if m>=Tn:
                    assert all(hit(E,e+i*L[-2],len(x)) for i in range(p-1))
                cnt['prefix_lengths_with_directive']+=1
            cnt['prefix_levels']+=1
def mutation():
    # replacing adjacent-code threshold with direct one would miss this witness
    v='1'+expand('01',4,1)+'00'
    assert possible(masks(v),2) and not possible(masks(T(v,2)),2)
    # the borderline example lacks the required certificate
    assert not certificate(v)
    # endpoint deletions without neighbor relaxation are too strict
    assert not possible(masks('101','strict'),2) and possible(masks(T('101',2)),2)
    # alternate switch too early and too late
    x='00010001000101'; w=x*2
    assert not hit(masks(w[:22]),2,14) and not hit(masks(w[:24]),5,12)
    # choose wrong gap lengths
    assert not possible(masks('001000101000100'),2)
    assert possible(masks('01000101000100'),2)
    print('mutation checks passed',flush=True)
if __name__=='__main__':
    print(sys.version, 'seed=170291',flush=True)
    assert __debug__
    mutation()
    arbitrary()
    print(cnt,flush=True)
    switch()
    print(cnt,flush=True)
    for us in ([],[2]):
        for p in range(3,8):
            for q in range(1,p-1):
                for P,Q in ((2,1),(4,2),(4,1)):
                    shortest(us,p,q,P,Q,rng.choice([(2,1),(3,1),(5,3)]))
        print(cnt,flush=True)
    for us,p,q,P,Q in [([2,2],4,1,4,3),([2,3],4,1,3,1),([3],3,1,3,1),([4],3,1,2,1)]:
        shortest(us,p,q,P,Q,(3,1))
        print(cnt,flush=True)
