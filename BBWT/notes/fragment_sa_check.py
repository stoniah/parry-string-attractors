"""Direct comparisons for the dynamic substring suffix selection reduction."""
from collections import Counter
from itertools import product
from random import Random

from fragment_sa import Substrings
from cut_index_check import verify


def check(p, s, l, r, sample=None):
    v = p.view(l, r)
    sa = sorted(range(l, r), key=lambda i: s[i:r])
    slots = range(r-l) if sample is None else sorted({0, r-l-1, sample.randrange(r-l)})
    for j in slots:
        assert v[j] == sa[j] and v.rank(sa[j]) == j, (s, l, r, j)
    return len(slots)


def main():
    intervals = slots = updates = 0
    stats = Counter()
    for alphabet, limit in [('ab', 6), ('abc', 4)]:
        for n in range(1, limit+1):
            for w in product(alphabet, repeat=n):
                s = ''.join(w)
                p = Substrings(s)
                for l in range(n):
                    for r in range(l+1, n+1):
                        slots += check(p, s, l, r)
                        intervals += 1
                        verify(p.fragment(l, r), s[l:r], stats)
    rng = Random(556)
    for s in ('a'*75, 'abc'*28, 'baababa'*12):
        p = Substrings(s)
        for _ in range(36):
            l = rng.randrange(len(s))
            r = rng.randrange(l+1, len(s)+1)
            slots += check(p, s, l, r, rng)
            intervals += 1
            verify(p.fragment(l, r), s[l:r], stats, Random(223+l+r))
            i, c = rng.randrange(len(s)), rng.choice('abcz')
            p.substitute(i, c)
            s = s[:i]+c+s[i+1:]
            updates += 1
        slots += check(p, s, 0, len(s), rng)
        intervals += 1
        verify(p.fragment(0, len(s)), s, stats, Random(190))
    print("fragment BBWT:", dict(stats))
    print('fragment SA:', intervals, 'intervals,', slots, 'slots,', updates, 'updates')


if __name__ == '__main__':
    main()
