"""Finite-menu check from definitions. Standard library only."""
import itertools as it
import sys
from functools import lru_cache

@lru_cache(None)
def bb(w):
    rows=[]
    n=len(w)
    while w:
        for i in range(len(w),0,-1):
            t=w[:i]
            if all(t<t[j:]+t[:j] for j in range(1,i)):
                break
        for j in range(i):
            r=t[j:]+t[:j]
            rows.append(((r*(2*n))[:2*n],r[-1]))
        w=w[i:]
    return ''.join(last for _,last in sorted(rows))

@lru_cache(None)
def inv(w):
    psi=sorted(range(len(w)),key=w.__getitem__)
    seen=set()
    f=[]
    for i in range(len(w)):
        s=''
        while i not in seen:
            seen.add(i)
            i=psi[i]
            s+=w[i]
        if s:f.append(s)
    r=''.join(f[::-1])
    assert bb(r)==w
    return r

@lru_cache(None)
def hits(z):
    assert z[0]==z[-1]=='b' and z[1]>'b'
    bases=[0,len(z)]+[i for i,c in enumerate(z) if c>'b']
    assert len(bases)==5
    ok=set()
    for cut in range(1+len(z)):
        m=z[cut:]+'a'+z[:cut]
        w=bb(m)
        assert inv(w)==m
        w=w[1:]+w[:1]
        for op,fn in [('B',bb),('I',inv)]:
            v=fn(w)
            d,c=inv(v[-1:]+v[:-1]).split('a')
            r=c+d
            assert sorted(r)==sorted(z)
            if r[0]>'b' or r[-1]>'b':
                ok.update((op,i,cut-o) for i,o in enumerate(bases))
    return ok

def test(sig,words,k):
    assert all(w.replace('b','')==sig for w in words)
    h=[hits(w) for w in words]
    assert all(h)
    templates=sorted(set.union(*h))
    sets=[{j for j,s in enumerate(h) if t in s} for t in templates]
    combos=list(it.combinations(sets,k))
    best=max(len(set.union(*a)) for a in combos)
    print(sig,len(words),len(templates),len(combos),best,words)
    assert best==len(words)-1
    for i in range(len(words)):
        assert any(len(set.union(*a))==best and i not in set.union(*a) for a in combos)
    for w in words:
        print(w, ' '.join(op+str(d) for op,i,d in sorted(hits(w)) if i==0))

if __name__=='__main__':
    print(sys.version)
    test('cdd','bcbddbb bcbbddbb bcbbbddb bcdbbbdbb bcdbbbbdb bcbdbbbdb bcbbbdbdb bcbbdbbbdb bcbbdbbbdbb bcbbbdbbbdb'.split(),2)
    test('dcc','bdccbb bdcbbcbb bdcbbbcb bdbbccbb bdbbcbcb bdbcbbbcb bdbbcbcbb bdbbcbbcb bdbbbbbcbcb'.split(),2)
    words=['bd'+'b'*i+'c'+'b'*j+'e'+'b'*(1+k) for n in range(7) for i in range(n+1) for j in range(n-i+1) for k in [n-i-j]]
    for size in range(2,8):
        witness=next((a for a in it.combinations(words,size) if not set.intersection(*map(hits,a))),None)
        if witness:break
    test('dce',witness,1)
