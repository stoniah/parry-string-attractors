"""Direct unordered pair masks and position checks. Run with PYTHONPATH=."""
if not __debug__:
    raise RuntimeError('Assertions must be enabled')

from collections import Counter
from itertools import combinations
from functools import cache
from random import Random
from fractions import Fraction

def D(i):
    if i == 0: raise ValueError
    return ((i & -i).bit_length() - 1) & 1

@cache
def pair_masks(n):
    p = [0]*n
    for z, (i,j) in enumerate(combinations(range(n), 2)):
        p[i] |= 1<<z
        p[j] |= 1<<z
    return p

def pairs(w):
    n=len(w)
    p=pair_masks(n)
    v=(1<<(n*(n-1)//2))-1
    marks=[0]*n
    for k in range(1,n+1):
        m={}
        for i in range(n-k+1):
            marks[i] |= p[i+k-1]
            u=w[i:i+k]
            m[u] = m.get(u,0) | marks[i]
        for x in m.values():
            v &= x
        if not v: break
    return v.bit_count()

def counts(n):
    B=32
    while n>=B: B*=2
    data=bytes(D(i) for i in range(1,3*B+1))
    words=[data[i:i+n] for i in range(2*B)]
    words_count={w:pairs(w) for w in set(words)}
    return B,Counter(words_count.values()),[words_count[w] for w in words[:B]],[words_count[w] for w in words[B:]]

def digits(N):return sum((1 if j%2 else -1)*(N>>j&1) for j in range(N.bit_length()))
def ts(n,h):return [max(0,min(n-x*h,(x+4)*h-2-n)) for x in (16,20,24)]

if __name__ == '__main__':
    from PeriodDoubling.spectrum import histogram, three_density, starts, runs
    rng=Random(3979)
    seen=0
    N=0
    failSign=failWeights=differentBlocks=failT=0
    for i in range(1,1048577):
        N+=D(i)
        assert 3*N-i==digits(i)
    for n in list(range(16,65))+[81,95,96,127,128]:
        B,d,c0,c1=counts(n)
        h=B//32
        seen+=sum(d.values())
        w0,w1=Counter(c0),Counter(c1)
        w=w0+w0+w1
        assert histogram(n)==(dict(d),dict(w))
        for label, sequence in enumerate((c0, c1)):
            pieces = runs(n, label)
            end = 0
            for i, t, j in pieces:
                assert i == end+1 and t >= i and sequence[i-1:t] == [j]*(t-i+1)
                end = t
            assert end == B
        assert starts(n, 0) == {}
        t1,t2,t3=ts(n,h)
        assert w0[0]==t1+t2
        assert w1[0]==4*t1+2*t2+2*t3
        assert three_density(n)==Fraction(w[0],3*B)
        failWeights += (w!=w1+w1+w0)
        failT += (w1[0]-w0[0]!=3*t1+2*t2+t3)
        differentBlocks += (Counter(c1)!=Counter(c0))
        for _ in range(4):
            X=rng.randrange(1,10000)
            prefix=bytes(D(i) for i in range(1,X+n+1))
            C=Counter((c0,c1)[D(1+i//B)][i%B] for i in range(X))
            assert dict(C) == starts(n, X)
            Y,R=divmod(X,B)
            partial=Counter((c0,c1)[D(Y+1)][:R])
            for j in d:
                assert 3*(C[j]-partial[j])==Y*w[j]+(w1[j]-w0[j])*digits(Y)
                failSign += 3*(C[j]-partial[j])!=Y*w[j]-(w1[j]-w0[j])*digits(Y)
            for _ in range(2):
                k=rng.randrange(X)
                assert pairs(prefix[k:k+n])==(c0,c1)[D(1+k//B)][k%B]
    print('words',seen,'mutants',failSign,failWeights,differentBlocks,failT)
