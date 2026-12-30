"""Independent check of the alphabet-size extremal problem in extrema.md."""
from argparse import ArgumentParser
from itertools import product


def words(n, k, prefix=(), used=0):
    """All words using k letters, up to renaming by first appearance."""
    if len(prefix) == n:
        if used == k:
            yield prefix
        return
    if n-len(prefix) >= k-used:
        for x in range(min(k, used+1)):
            yield from words(n, k, prefix+(x,), max(used, x+1))


def count(w, k):
    tests = {}
    for i in range(len(w)):
        for j in range(i+1, len(w)+1):
            t = w[i:j]
            tests[t] = tests.get(t, 0) | ((1 << j)-(1 << i))
    masks = set(tests.values())
    choices = [[1 << i for i, x in enumerate(w) if x == c] for c in range(k)]
    return sum(all(bits & v for v in masks)
               for bits in map(sum, product(*choices)))


def bound(n, k):
    m, r = divmod(n, k)
    if r == k-1:
        return m*(m+1)**r
    if r == 0:
        return 1 if m == 1 else m**k-m**(k-2)
    raise ValueError('this checker covers only residues 0 and k-1')


def check(big):
    total = 0
    for k, limit in ((2, 15), (3, 9), (4, 8)):
        for n in range(k, (limit if big else min(limit, 7))+1):
            if n % k not in (0, k-1):
                continue
            optimum = bound(n, k)
            canonical = tuple(i % k for i in range(n))
            assert count(canonical, k) == optimum
            for w in words(n, k):
                c = count(w, k)
                assert c <= optimum, (w, c)
                if k == 2 and n >= 5:
                    assert (c == optimum) == (w == canonical), w
                total += 1
    print('Extremal words checked up to renaming', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    check(parser.parse_args().extended)
