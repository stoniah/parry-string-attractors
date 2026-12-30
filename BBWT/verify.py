"""Independent reference transform, path checker and canonical patterns."""
from functools import lru_cache
from transform import inverse


@lru_cache(maxsize=131072)
def reference(w):
    # The least nonempty suffix is the last Lyndon factor. Remove successively.
    # Compare infinite periodic rows by prefixes of length 2n (Fine-Wilf).
    rows, n = [], len(w)
    while w:
        i = min(range(len(w)),key=lambda j:w[j:])
        w, f = w[:i],w[i:]
        for j in range(len(f)):
            v = f[j:]+f[:j]
            rows.append(((v * (2*n//len(f) + 1))[:2*n],v[-1]))
    return ''.join(last for _,last in sorted(rows))


def certify(start, path, goal):
    w = start
    for op in path:
        if isinstance(op,int):
            if w:
                i = (-op) % len(w)
                w = w[i:]+w[:i]
        elif op == 'B':
            w = reference(w)
        else:
            assert op == 'I'
            z = inverse(w)
            assert reference(z) == w, (w,z)
            w = z
    assert w == goal, (start,path,w,goal)


def patterns(n):
    # Unique generation: append a letter already present, or insert a new
    # rank anywhere in the alphabet. The parent is obtained by deleting the
    # last letter and closing a gap in the set of occupied ranks, if any.
    def gen(w,k):
        if len(w) == n:
            yield w
            return
        for i in range(k):
            yield from gen(w+chr(97+i),k)
        for i in range(k+1):
            c = chr(97+i)
            v = ''.join(x if x < c else chr(ord(x)+1) for x in w)
            yield from gen(v+c,k+1)
    yield from gen('',0)
