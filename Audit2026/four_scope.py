"""Reproduce the two missing small-q hypotheses without repository imports."""
from math import lcm

def cuts(w):
    return [w[i:]+w[:i] for i in range(len(w))]

def tables(w):
    if not w:
        yield []
        return
    for i in range(1,len(w)+1):
        a,b = w[:i],w[i:]
        if all(a<x for x in cuts(a)[1:]):
            for factors in tables(b):
                if not factors or a >= factors[0]:
                    yield [a]+factors

def direct(w):
    fs, = tables(w)
    m = lcm(*(len(f) for f in fs))
    rows = sorted(r*(m//len(r)) for f in fs for r in cuts(f))
    return min(cuts(''.join(r[-1] for r in rows)))

def test(q):
    k = q*q+4
    vertices = {'a'+'c'*k} if q==1 else {'a'+'c'*i+'b'+'c'*(k-i) for i in range(k+1)}
    for w in vertices:
        assert {direct(t) for t in cuts(w)} == vertices
    print('q',q,'k',k,'vertices',len(vertices),'cuts',len(vertices)*(q+k),
          'one-step pairs',len(vertices)**2,'diameter',int(len(vertices)>1))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test(1)
    test(2)
