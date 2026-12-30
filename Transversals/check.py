"""Independent finite tests for the proofs in this directory."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from math import comb, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Sturmian.extrema import count, words
from Transversals.fast import recognize
from Transversals.transversals import (
    all_work, binary, canonical, is_maximizer, maximum, ternary,
)


def grammar(k, n):
    """Enumerate all straight-line descriptions with k rules up to length n."""
    out = defaultdict(set)

    def visit(rules):
        x = len(rules)-1
        limit = n-(k-x-1)

        def extend(w):
            if x+1 == k:
                if len(set(w)) == k:
                    out[len(w)].add(canonical(w))
            else:
                visit(rules+[w])

        for u, v in product(rules, repeat=2):
            if len(u)+len(v)+1 <= limit:
                extend(u+(x,)+v)
        for u in rules:
            for d in range(3, (limit+1)//(len(u)+1)+1):
                extend(u+((x,)+u)*(d-1))

    visit([()])
    return out


def leading(n, k):
    """Exact contribution of the principal families, up to renaming."""
    q = (k+1)//2
    if k % 2:
        return comb(n-2*q, q-1) if n >= 3*q-1 else 0
    return q*sum(comb(n-u*v-2*q+2, q-2)
                 for u in range(3, n+1)
                 for v in range(3, (n-3*q+4)//u+1))


def test(big):
    total = generated = best = 0
    for k, limit, g in [(2, 15, 120), (3, 11, 64), (4, 10, 30), (5, 9, 12)]:
        if not big:
            limit = min(limit, 7)
            g = 8
        built = grammar(k, g)
        for n in range(k, g+1):
            actual = built[n]
            generated += len(actual)
            assert all(all_work(w) and recognize(w) for w in actual)
            if k in (2, 3):
                assert len(actual) == (binary if k == 2 else ternary)(n), (k, n)
            if k >= 3:
                assert len(actual) >= leading(n, k)
        print('Grammar', k, 'through', g, sum(map(len, built.values())), flush=True)
        for n in range(k, limit+1):
            opt = maximum(n, k)
            periodic = tuple(i % k for i in range(n))
            assert count(periodic, k) == opt
            works = set()
            for w in words(n, k):
                f = Counter(w).values()
                cap = prod(f)
                low, high = min(f), max(f)
                c = count(w, k)
                assert c <= opt and is_maximizer(w) == (c == opt), (w, c, opt)
                assert all_work(w) == recognize(w) == (c == cap), (w, c, cap)
                if c == cap:
                    works.add(w)
                if low >= 2 and w != periodic:
                    assert (2*low*c <= high*cap or
                            (k == 2 and low*low*c <= (2*low-1)*cap)), (w, c)
                total += 1
                best += c == opt
            assert works == built[n], (k, n)
    if big:
        rng = Random(1415)
        for _ in range(5000):
            k = rng.randrange(1, 45)
            w = [rng.randrange(k) for _ in range(rng.randrange(130))]
            assert recognize(w) == all_work(w)
        half = list(range(25000))
        assert not recognize(half+half[::-1])
        for w in (range(50000), [0]*50000, half+[-1]+half, [1, 0]*25000+[1]):
            assert recognize(w)
        print('Additional recognizer tests', 5005)
    print('Words up to renaming', total, 'maximizers', best, 'generated', generated)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    test(parser.parse_args().extended)
