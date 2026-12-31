"""Independent literal coverage test. No graph, DFS or repository imports."""
from itertools import combinations, permutations
from math import comb
from random import Random


def count(w, limit=None):
    n = len(w)
    m = n // 3
    assert all(w.count(a) == m for a in '012')
    # A bit for every triple. Its three base-m digits index occurrences.
    all_bits = (1 << (m**3)) - 1
    marks = [0]*n
    for d, a in enumerate('012'):
        step = m**d
        base = all_bits // ((1 << (step*m))-1) * ((1 << step)-1)
        for j, i in enumerate(i for i, x in enumerate(w) if x == a):
            marks[i] = base << (j*step)
    good = all_bits
    for length in range(1, (limit or n)+1):
        hits = {}
        for i in range(n-length+1):
            v = w[i:i+length]
            for j in range(i, i+length):
                hits[v] = hits.get(v, 0) | marks[j]
        for x in hits.values():
            good &= x
        if not good:
            break
    return good.bit_count()


def words(m):
    # Representatives up to letter renaming, with no pruning.
    for extra in combinations(range(1, 3*m), m-1):
        rest = [i for i in range(1, 3*m) if i not in extra]
        for ones in combinations(rest[1:], m-1):
            w = ['0']*(3*m)
            for i in rest:
                w[i] = '1' if i == rest[0] or i in ones else '2'
            yield ''.join(w)


def target(m):
    h = m//2
    if m <= 9:
        return 2*m*(m-1)
    if m % 2:
        return 2*h**3 + h*h - h - 2
    return 2*h*h*(h-1)


def check(w):
    m = len(w)//3
    actual = count(w)
    if len(set(w[:3])) == 3 and w == w[:3]*m:
        assert actual == m**3-m, w
    else:
        assert actual <= target(m), (w, actual)
    return actual


def run():
    for m in range(2, 5):
        histogram = {}
        for w in words(m):
            c = check(w)
            histogram[c] = histogram.get(c, 0)+1
        assert sum(histogram.values()) == comb(3*m, m)*comb(2*m, m)//6
        assert sorted(histogram)[-2:] == [target(m), m**3-m]
        print('all', m, sum(histogram.values()), histogram[target(m)])
    # Omitting long factors gives a false bound even for a six-periodic word.
    w = '012210'*5+'012'
    assert count(w, 4) == 275 and count(w) == 268
    for h in range(5, 14):
        assert check('001122'*h) == target(2*h)
        for v in ('012210', '012201'):
            assert check(v*h+'012') == target(2*h+1)
        assert check('122010'*h) < target(2*h)
    blocks = list(words(2))
    for block in blocks:
        for h in (5, 6):
            check(block*h)
            for final in permutations('012'):
                check(block*h+''.join(final))
    rng = Random(251231)
    for _ in range(400):
        h = rng.randrange(5, 10)
        m = 2*h+rng.randrange(2)
        # Clipped and full A=01 groups, randomized internal lengths.
        clipped = int(m % 2 == 0 and rng.randrange(2))
        a = [0]+[1]*(h-1)+[m % 2]
        for _ in range(m-clipped-sum(a)):
            a[rng.randrange(len(a))] += 1
        w = '1'*clipped+'22'.join('01'*x for x in a)+'0'*clipped+'2'*(m % 2)
        assert check(w) == check(w[::-1].translate(str.maketrans('012', '201')))
    print('periodic and clipped cases passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    run()
