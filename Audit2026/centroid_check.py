import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from itertools import product
from random import Random
from Transversals.centroid import _Rules
rng=Random(55019)
def level(n):
    return (n-1).bit_length()
def unfold(g,r):
    stack=[(r,0)]
    while stack:
        x,d=stack.pop()
        if g.pair[x] is None: yield x,d
        else:
            a,b=g.pair[x]
            stack.extend(((b,d+1),(a,d+1)))
def recalc(g, lengths, widths):
    h=[0]*len(lengths)
    for k in range(len(h),len(g.pair)):
        a,b=g.pair[k]
        assert a<k and b<k
        lengths.append(lengths[a]+lengths[b])
        widths.append(widths[a]+widths[b])
        h.append(1+max(h[a],h[b]))
    assert (lengths,widths,h)==(g.length,g.width,g.height)
def test_weights(weights):
    n=len(weights)
    for flip in (False,True):
        g=_Rules(n)
        g.length=list(weights)
        result=g.suffixes(list(range(n)),flip)
        recalc(g,list(weights),[1]+[0]*(n-1))
        assert len(g.pair)<=6*n and result[-1] is None
        for i,root in enumerate(result[:-1]):
            actual=list(unfold(g,root))
            expected=list(range(i,n))
            if flip: expected.reverse()
            assert [v for v,_ in actual]==expected
            for v,d in actual:
                assert d<=2+3*(level(g.length[root])-level(weights[v])),(weights,i,v,d)
def at(g,r,i):
    while g.pair[r] is not None:
        a,b=g.pair[r]
        if i<g.length[a]: r=a
        else: r,i=b,i-g.length[a]
    return r
def dag(pairs,m=2):
    g=_Rules(m)
    for a,b in pairs: r=g.cat(a,b)
    h,s=g.balance(r)
    for z in g,h: recalc(z,[1]*m,[1]+[0]*(m-1))
    N=g.length[r]
    assert N==h.length[s] and h.width[s]==g.width[r]
    assert h.height[s]<=11*level(N),(N,h.height[s])
    assert len(h.pair)<=m+8*len(pairs)
    if N<=300:
        assert [x for x,_ in unfold(g,r)]==[x for x,_ in unfold(h,s)]
    else:
        for i in [0,1,N-2,N-1]+[rng.randrange(N) for _ in range(50)]:
            assert at(g,r,i)==at(h,s,i)
    return h.height[s], len(h.pair)
def enum(k,pairs=(),used=0):
    if k==0:
        if used==(1<<(len(pairs)+1))-1:
            dag(pairs)
            return 1
        return 0
    return sum(enum(k-1,pairs+((a,b),),used|(1<<a)|(1<<b))
               for a,b in product(range(len(pairs)+2),repeat=2))
if __name__=='__main__':
    print(sys.version)
    count=0
    for n in range(1,7):
        for seq in product((1,2,3,7,8),repeat=n):
            test_weights(seq)
            count+=1
    print('weight vectors',count)
    for n in range(1,6): print('reachable DAGs',n,enum(n))
    for j in range(300):
        n=rng.randrange(1,121)
        test_weights([max(1,(1<<rng.randrange(64))+rng.randrange(-1,2)) for _ in range(n)])
        pairs=[(0,1)]
        for r in range(3,3+n):
            x=(r-1,rng.randrange(r))
            pairs.append(x if rng.randrange(2) else x[::-1])
        dag(pairs)
    print('random',300)
    for f in (lambda r: (r-1,1), lambda r: (r-1,1)[::(-1)**r], lambda r:(r-1,r-1),lambda r:(r-2,r-1)):
        print('deep',dag([(0,1)]+[f(r) for r in range(3,8195)]))
