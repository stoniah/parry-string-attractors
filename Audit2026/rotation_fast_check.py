"""Differential checks of the optimized two-stack index. Run with Python -B."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

from rotation_oracle import below, compare, direct, factors, key, rows

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'BBWT/notes'))
import rotation_fast as sweep

seed = 3102026
rng = Random(seed)
stats = Counter()


def check(w, small):
    n = len(w)
    expected = direct(w)
    assert sweep.profile(w) == expected
    assert sweep.profile(w, 1, n+1) == expected
    assert sweep.profile(w, 4*n, 1) == expected
    p = min(range(n), key=lambda i: w[i:]+w[:i])
    w = w[p:]+w[:p]
    idx = sweep.FastIndex(w)
    init, edits = sweep.transitions(idx)
    cuts = sweep.CutRanks(idx, init, edits)
    for t in range(n):
        rotated = w[t:]+w[:t]
        a = rows(rotated, factors(rotated))
        b = a if small else rng.choices(a, k=3)
        for q, j in b:
            i = (j+t) % n
            assert compare(q, key(w, cuts.owner(t, i))) == 0
            assert cuts.rank(t, i) == below(a, q)
            stats['cut ranks'] += 1
        stats['rotations'] += 1
    stats['words'] += 1
    if small and n <= 5:
        intervals = [(l, r) for l in range(n) for r in range(l+1, n+1)]
        for x, y in intervals:
            for lo, hi in intervals:
                z = [i for i in sorted(range(n), key=lambda i: w[i:])[lo:hi] if x <= i < y]
                assert idx._rectangle(x, y, lo, hi) == (len(z), min(z, default=n), max(z, default=-1))
                stats['rectangles'] += 1
        for l, r in intervals:
            for i in range(l, r):
                q = (i, l, r)
                for a, b in intervals:
                    for j in range(a, b):
                        t = (j, a, b)
                        assert idx.compare(q, t) == compare(key(w, q), key(w, t))
                        stats['comparisons'] += 1


def trace(w):
    # This trace measures calls and catalog sizes, never infers asymptotics.
    counts = Counter()
    real = sweep.CutRanks.rank
    raw = sweep.FastIndex._raw
    rectangle = sweep.FastIndex._rectangle
    import optimal
    catalog = optimal.catalog

    def rank(idx, t, i):
        counts['rank'] += 1
        return real(idx, t, i)

    def pieces(*args):
        counts['raw'] += 1
        return raw(*args)

    def boxes(*args):
        counts['box'] += 1
        return rectangle(*args)

    def builds(idx, descriptors, d):
        counts['blocks'] += 1
        counts['catalog'] += len(descriptors)
        assert len(descriptors) <= idx.n + 4*(idx.n//d)*d <= 5*idx.n
        return catalog(idx, descriptors, d)

    with patch.object(sweep.CutRanks, 'rank', rank), patch.object(sweep.FastIndex, '_raw', pieces), \
            patch.object(sweep.FastIndex, '_rectangle', boxes), patch.object(optimal, 'catalog', builds):
        ans = sweep.profile(w)
        assert len(ans) == len(w)
    print(len(w), dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    stop = '--extended' in sys.argv
    for alphabet, limit in [('ab', 9 if stop else 5), ('abc', 6 if stop else 3)]:
        for n in range(1, limit+1):
            for t in product(alphabet, repeat=n):
                check(''.join(t), True)
    for w in ['aabaac', 'aababb', 'aabb'*4, 'a'*55+'bc', 'ab'*30+'ac', 'a'*35,
              'cba'*10+'a'*16, tuple(range(43))]:
        check(w, False)
    assert direct('aabb') == [4, 3, 2, 3]
    assert direct('aabbaabb') == [4, 5, 6, 5]*2
    for w, t, i, name in [('ab', 1, 1, 'birth'), ('abb', 2, 0, 'end')]:
        idx = sweep.FastIndex(w)
        cuts = sweep.CutRanks(idx, *sweep.transitions(idx))
        cyc = w[t:]+w[:t]
        a = rows(cyc, factors(cyc))
        expected = below(a, next(q for q, j in a if (j+t) % len(w) == i))
        assert cuts.rank(t, i) == expected
        matrix = getattr(cuts, name)
        original = matrix.before
        with patch.object(matrix, 'before', lambda k, u: original(k, u-1)):
            assert cuts.rank(t, i) != expected
        stats['mutants caught'] += 1
    if stop:
        for n in range(1, 8):
            for t in product('ab', repeat=n):
                w = ''.join(t)
                if all(w < w[i:] for i in range(1, n)):
                    unit = direct(w+w)[:n]
                    assert min(unit) == unit[0] == direct(w)[0]
                    for e in range(2, 6):
                        assert direct(w*e) == unit*e == sweep.profile(w*e)
                        stats['powers'] += 1
        for n in range(1, 65):
            for m in (0, 1, n, 2*n+1):
                times = [rng.randrange(n+1) for _ in range(m)]
                matrix = sweep.Times(n, times)
                for k in range(m+1):
                    for t in range(n+1):
                        assert matrix.before(k, t) == sum(b < t for b in times[:k])
                        stats['time counts'] += 1
        for _ in range(40):
            check(''.join(rng.choices('abcaβΩ', k=rng.randrange(15, 80))), False)
        for t in ['a'*510+'bc', 'a'*127+'b'+'a'*126+'c', 'aabb'*128]:
            trace(t)
    print('seed', seed, dict(stats))
