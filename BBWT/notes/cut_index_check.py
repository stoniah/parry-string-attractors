"""Independent finite expansion checks for cut_index.py."""
from bisect import bisect_left
from collections import Counter
from functools import cache
from itertools import product
from random import Random

from cut_index import CutIndex
from deque_check import explicit, invalid


def verify(p, s, stats, sample=None):
    n = len(s)
    src, keys, last = explicit(s, False)
    order = sorted(range(n), key=lambda i: src[i][0])
    positions = range(n) if sample is None else sorted({0, n-1, sample.randrange(n)})
    for z in positions:
        found = [i-j*(b-a) for (i, a, b), m in p.crossings(z) for j in range(m)]
        expected = [i for i in range(n) if s[i:] <= s[z:] < src[i][0]]
        assert sorted(found) == expected, (s, p.d, z, found, expected)
        assert p.tree.winner(z) == min(range(z+1), key=lambda i: s[i:])
        stats['anchors'] += 1
    # Memoize repeated calls within one version only.
    p._locate = cache(p._locate)
    p.crossings = cache(p.crossings)
    for j in positions:
        assert p.source(j) == order[j]
        assert p.row_rank(j) == bisect_left(keys, src[j][0])
        assert p.row_rank(j, False) == order.index(j)
        c = last[j]
        assert p.access(j) == c
        k = last[:j].count(c)
        lf = sum(x < c for x in s)+k
        assert p.lf(j) == lf and p.psi(lf) == j
        assert p.select(c, k) == j
        for x in set(s) | {'!', '~'}:
            assert p.rank(x, j) == last[:j].count(x)
        stats['slots'] += 1
    for x in set(s) | {'!'}:
        assert p.rank(x, n) == last.count(x)
    del p._locate, p.crossings
    stats['versions'] += 1


def summaries(p, s, stats):
    def visit(t, l, w):
        if l >= len(s):
            return
        r = min(l+w, len(s))
        candidates = p.tree.candidates[t]
        assert candidates == sorted(set(candidates))
        assert len(candidates) <= 2*(r-l).bit_length()
        for u in ('', '!', '~', s, s[::-1], s[l:r]*2+'~'):
            assert min(s[i:r]+u for i in candidates) == min(s[i:r]+u for i in range(l, r))
            stats['continuations'] += 1
        if w > 1:
            visit(2*t, l, w//2)
            visit(2*t+1, l+w//2, w//2)
    visit(1, 0, p.tree.base)


def main():
    stats = Counter()
    invalid(lambda: CutIndex(''), ValueError)
    invalid(lambda: CutIndex('a', threshold=0), ValueError)
    invalid(lambda: CutIndex('a').select('z', 0))
    for alphabet, limit in [('01', 8), ('012', 5)]:
        for n in range(1, limit+1):
            for w in product(alphabet, repeat=n):
                s = ''.join(w)
                for d in (1, None, n+1):
                    p = CutIndex(s, threshold=d)
                    verify(p, s, stats)
                    if d is None:
                        summaries(p, s, stats)
    for s in ('bcac', 'a'*37, 'abb'*19+'ab'*5+'a', 'b'*12+'a'+'b'*27):
        for d in (1, None, len(s)+1):
            verify(CutIndex(s, threshold=d), s, stats)
    rng = Random(231)
    for n in (1, 13, 64, 121):
        for alphabet in ('ab', '13467'):
            s = (alphabet*n)[:n]
            p = CutIndex(s)
            for _ in range(24):
                i, c = rng.randrange(n), rng.choice(alphabet)
                p.substitute(i, c)
                s = s[:i]+c+s[i+1:]
                verify(p, s, stats, rng)
                stats['updates'] += 1
    print('cut index:', dict(stats))


if __name__ == '__main__':
    main()
