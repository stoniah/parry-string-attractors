"""Independent suffix-order and literal tests. Run with Python 3.11."""
from itertools import product
from collections import Counter
import sys
cnt=Counter()
def repeats(s):
    # Lex order partitions adjacent suffixes into LCP intervals.
    # Different predecessors across a child boundary certify a fork.
    # The next pass handles all remaining LCP candidates.
    a=sorted(range(len(s)),key=lambda i:s[i:])
    c={}
    for i,j in zip(a,a[1:]):
        if i and j and s[i-1]==s[j-1]:continue
        k=0
        while max(i,j)+k<len(s) and s[i+k]==s[j+k]: k+=1
        if k:c[s[i:i+k]]=True
    # A maximal repeat need not have different predecessors just across
    # its child boundaries. Check ALL LCP nodes against occurrence lists.
    for i,j in zip(a,a[1:]):
        k=0
        while max(i,j)+k<len(s) and s[i+k]==s[j+k]: k+=1
        if k and s[i:i+k] not in c:
            t=s[i:i+k]
            f=s.find(t)
            while True:
                u=s.find(t,f+1)
                if u<0:break
                if f==0 or s[f-1]!=s[u-1]:
                    c[t]=True
                    break
                f=u
    return set(c)
def br(s):
    return {s[i:j] for i in range(len(s)) for j in range(i+1,len(s)+1)
            if any(s.startswith(s[i:j],u) and (not i or s[i-1]!=s[u-1]) and
                   (u+j-i==len(s) or s[j]!=s[u+j-i]) for u in range(i+1,len(s)-j+i+1))}
def words(length):return [''.join(t) for t in product('ab',repeat=length)]
def phi(z):return ''.join('ab' if x=='a' else 'a' for x in z)+'a'
def enc(w,k=dict(d=1,c=2,a=3,b=4,A=5,B=6)):
    return ''.join('1'+'0'*k[t] for t in w)
def test(z,p,mut=False):
    n=len(z)
    S=[z[i:] for i in range(n)]
    T=[w[::-1].upper() for w in S]
    a=''.join(z+'c'*j for j in range(1,p+1))
    b='d'.join(x+'c'*p+y for x,y in zip(S,T))
    E=(lambda t:enc(t,dict(d=5,c=2,a=3,b=4,A=1,B=6))) if mut else enc
    A=E(a)+'1'
    B=E(b)+'1'
    grid={'0'+E(x+'c'*j)+'100' for x in S[1:] for j in range(1,p)}
    assert len(grid)==(n-1)*(p-1)
    if mut:return len(grid-repeats(A+B))
    ma,mb=repeats(a),repeats(b)
    assert ma==repeats(z)|{'c'*i for i in range(1,p)}|{'c'*i+z+'c'*(i+1) for i in range(p-1)}
    assert len(mb)<=p+5*n-3
    for s,m in [(a,ma),(b,mb)]:
        mm=repeats(E(s)+'1')
        for x in mm:
            if x.count('1')<2:continue
            u=''.join('dcabAB'[len(v)-1] for v in x.strip('0').split('1')[1:-1])
            assert u in m
    assert {'00'+E('c'*i)+'1' for i in range(1,p)}<=repeats(A)
    assert {'0'+E(S[i]+'c'*p+T[i])+'10' for i in range(1,n-1)}<=repeats(B)
    for join in (A+B,A+'#'+B):
        r=repeats(join)
        assert grid<=r and {x[::-1] for x in r}==repeats(join[::-1])
        cnt['grids']+=len(grid)
        cnt['joins']+=1
    cnt['pairs']+=1
print(sys.version)
for i in range(1,10):
    for w in words(i):
        assert repeats(w)==br(w)
        assert repeats(phi(w))=={'a'}|{phi(x) for x in repeats(w)}
        cnt['morphism']+=1
for i in range(2,7):
    for w in words(i):
        for p in (2,3):test(w,p)
f='a'
for j in range(4):
    f=phi(f)
    for p in (2,4):test(f,p)
print(cnt)
lost = test('aba',2,True)
assert lost == 2
print('mutant lost', lost)
for a in ['']+sum((words(n) for n in range(1,6)),[]):
    for b in ['']+sum((words(n) for n in range(1,6)),[]):
        assert len(repeats(a+'#'+b))<=len(repeats(b))+4*len(a)
        cnt['necessity']+=1
def degrees(s):
    m=repeats(s)
    r=l=len(set(s))+2
    for x in m:
        occ=[i for i in range(len(s)) if s.startswith(x,i)]
        r+=len({s[i+len(x):i+len(x)+1] for i in occ})
        l+=len({s[i-1:i] if i else '' for i in occ})
    return l,r
for p in range(2,8):
    for q in range(p,15):
        u='abcdefg'[:p]
        a=''.join('z'+u[:i][::-1]+u[:i] for i in range(1,p+1))
        b=''.join(chr(128+i)+u+u[::-1] for i in range(q))
        assert degrees(a)==(7*p,7*p)
        assert degrees(b)==(3*p+3*q+1,)*2
        for j in ('','#'):
            assert degrees(a+j+b)==(p*q+10*p+2*q-2+len(j),)*2
            cnt['growing']+=1
print(cnt)
import random
rng=random.Random(43719)
for k in range(12):
    n=rng.randrange(7,15)
    test(''.join(rng.choices('ab',k=n)),rng.randrange(2,7))
print(cnt)
