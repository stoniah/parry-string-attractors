"""Differential checks of the static index using direct substring sets."""
from itertools import product
from random import Random

from DynamicBWT.cut_queries import CutQueries


def check(index, s, l, c, r, h=None):
    seen = set()
    want = {}
    for i in range(l, r):
        for j in range(i+1, r+1):
            w = s[i:j]
            if i < c < j:
                want.setdefault(w, (c-i, j-c))
            else:
                seen.add(w)
    expected = {xy for w, xy in want.items() if w not in seen}
    got = []
    strips = index.strips(l, c, r, h)
    for a, x, b, y in strips:
        got.extend((u, v) for u in range(a+1, x+1) for v in range(b+1, y+1))
    assert len(got) == len(expected) and set(got) == expected, (s, l, c, r, h, strips)
    if h is None:
        assert index.count(l, c, r) == len(expected)


def main():
    count = 0
    for alphabet, n in [('01', 7), ('012', 5)]:
        for chars in product(alphabet, repeat=n):
            s = ''.join(chars)
            index = CutQueries(s)
            for l in range(n-1):
                for c in range(l+1, n):
                    for r in range(c+1, n+1):
                        check(index, s, l, c, r)
                        count += 1
    rng = Random(9348)
    for s in ('a'*150, 'aabab'*28, 'ba'*50+'ca'*20,
              ''.join(rng.choices('01', k=145))):
        index = CutQueries(s)
        for _ in range(80):
            l, c, r = sorted(rng.sample(range(len(s)+1), 3))
            for h in (None, 1, 3, 10, 17, 26):
                check(index, s, l, c, r, h)
                count += 1
    print('cut queries', count)


if __name__ == '__main__':
    main()
