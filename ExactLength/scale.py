"""Two-size CDAWG examples and ratios. See scale.md. Letters start at zero."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.join_check import compact_size


def wide(p, q):
    """p valleys, q copies of a peak. Parameters need only be at least two."""
    if min(p, q) < 2:
        raise ValueError('use p,q >= 2')
    a = [x for i in range(1, p+1)
         for x in (p, *reversed(range(i)), *range(i))]
    b = [x for i in range(q)
         for x in (p+1+i, *range(p), *reversed(range(p)))]
    return a, b


def seed(q):
    """A Fibonacci-type word over letters 3 and 4."""
    if q < 1:
        raise ValueError('use q >= 1')
    z = [3]
    while len(z) < q:
        z = [y for x in z for y in ((3, 4) if x == 3 else (3,))]+[3]
    return z


def auxiliary(p, z):
    """Six symbols numbered by the zero run in their binary code."""
    if p < 2 or len(z) < 2 or not set(z) <= {3, 4}:
        raise ValueError('use p >= 2 and a seed of length >= 2 on {3,4}')
    a = [x for j in range(1, p+1) for x in z+[2]*j]
    b = []
    for i in range(len(z)):
        if i:
            b.append(1)
        b.extend(z[i:])
        b.extend([2]*p)
        b.extend(x+2 for x in reversed(z[i:]))
    return a, b


def encode(w):
    out = []
    for x in w:
        out.append(1)
        out.extend([0]*x)
    out.append(1)
    return out


def binary(p, q):
    """Output length O((p+q)^2), materialized only for experiments."""
    a, b = auxiliary(p, seed(q))
    return encode(a), encode(b)


def edges(a, b):
    for w in (a, b, a+[max(a+b)+1]+b, a+b):
        yield compact_size(w), compact_size(w[::-1])


def main(extended):
    sizes = range(2, 32 if extended else 8)
    for p in sizes:
        for q in sizes:
            counts = (7*p, 3*p+3*q+1, p*q+10*p+2*q-1, p*q+10*p+2*q-2)
            assert list(edges(*wide(p, q))) == [(z, z) for z in counts]
    print('growing alphabet pairs', len(sizes)**2)
    pairs = [(p, q) for q in (2, 3, 4, 8, 16, 32) for p in range(2, min(6, q)+1)]
    if extended:
        pairs.extend([(2, 45), (3, 74), (4, 120), (6, 180), (8, 256)])
    print('binary: p q n len(A) len(B) then forward/reverse A B marked plain')
    for p, q in pairs:
        n = len(seed(q))
        a, b = binary(p, q)
        sa, sb, sep, plain = edges(a, b)
        assert 2*(p-1) <= min(sa) and 2*(n-2) <= min(sb)
        assert min(sep+plain) >= 2*(n-1)*(p-1)
        st = min(sa)*min(sb)
        assert min(sep) <= st-1 and min(plain) <= 5*st-1
        print(p, q, n, len(a), len(b), sa, sb, sep, plain, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
