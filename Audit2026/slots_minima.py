"""Enumerate all rank-normalized words with both endpoints b and 1..3 high occurrences."""
from menu_independent import bb,inv
import itertools as it
import math

def slots(z):
    expose=[]
    for j in range(len(z)+1):
        m=z[j:]+'a'+z[:j]
        x=bb(m)
        assert inv(x)==m
        w=x[1:]+x[:1]
        for op,fn in [('I',inv),('B',bb)]:
            v=fn(w)
            d,c=inv(v[-1:]+v[:-1]).split('a')
            y=c+d
            assert sorted(z)==sorted(y)
            if y[0]>'b' or y[-1]>'b':
                expose.append((op,j))
    return expose

def closed(n):
    for h in range(1,4):
        for sig in it.product('cde',repeat=h):
            if set(sig)!=set('cde'[:len(set(sig))]):continue
            for places in it.combinations(range(1,n-1),h):
                z=['b']*n
                for pos,t in zip(places,sig):z[pos]=t
                yield ''.join(z)

total=tests=0
for n,want in enumerate([6,3,3,3,3,3,2,2,2,2],start=3):
    results=[(len(slots(z)),z) for z in closed(n)]
    assert len(results)==sum(k*math.comb(n-2,h) for h,k in enumerate([1,3,13],1))
    print(n,len(results),min(results))
    assert min(results)[0]==want
    total+=len(results)
    tests+=len(results)*2*(n+1)
print(total,tests)
for n,(r,q) in enumerate([(5,2),(5,3),(6,3)],start=13):
    z='bbcbd'+'b'*r+'d'+'b'*q
    a=slots(z)
    print(n,z,a)
    assert len(z)==n and a==[('I',2)]
