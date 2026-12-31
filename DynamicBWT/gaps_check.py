"""Independent suffix-order and literal verifiers for encoded length sets."""
from collections import Counter
from itertools import product, accumulate
from random import Random

from gaps import distances, parameters, spell

stats = Counter()


def profile(w):
    # Sort finite suffixes by doubling. Each contributes one interval of
    # new lengths, strictly above its LCP with its predecessor.
    n = len(w)
    sa = list(range(n))
    ids = list(map(int, w))
    step = 1
    while step < n:
        ids += [-1]*step
        keys = [(ids[i], ids[i+step]) for i in range(n)]
        sa.sort(key=keys.__getitem__)
        ids = [0]*n
        for a, b in zip(sa, sa[1:]):
            ids[b] = ids[a]+(keys[a] != keys[b])
        if ids[sa[-1]] == n-1:
            break
        step *= 2
    diff = [0]*(n+2)
    h = 0
    for i, rank in enumerate(ids):
        if rank:
            p = sa[rank-1]
            while i+h < n and p+h < n and w[i+h] == w[p+h]:
                h += 1
        else:
            h = 0
        diff[h+1] += 1
        diff[n-i+1] -= 1
        h = max(0, h-1)
    return list(accumulate(diff))[1:-1]


def verify(ell, p, q, errors, padding, raw=False):
    b, _ = parameters(ell, p, q)
    dist = distances(ell, p, q, errors)
    assert len(set(dist[1:])) == len(dist)-1
    tail = 4*q*b+padding
    w = spell(dist, tail)
    assert w.count('1') == 1+2*b-ell
    d = profile(w)
    if raw:
        assert d == [len({w[i:i+j] for i in range(len(w)-j+1)}) for j in range(1, len(w)+1)]
        stats['literal'] += 1
    numerator = (b-ell)*q+p
    slack = [numerator*j-q*v for j, v in enumerate(d, 1)]
    assert min(slack) >= 0
    assert [j for j, x in enumerate(slack, 1) if x == 0] == [
        4*q*i for i, e in enumerate(errors, ell) if not e]
    for i, e in enumerate(errors[:-1], ell):
        assert slack[4*q*i-1] == e*q
    # Compare against a second formula only where every singleton is available.
    for j in range(1, dist[-1]+1):
        particular = 1+j+sum(min(a, max(0, j-z)) for a, z in zip(dist, dist[1:]))
        assert particular == d[j-1]
    stats['words'] += 1
    stats['lengths'] += len(w)
    stats['peak_n'] = max(stats['peak_n'], len(w))
    return w, tuple(slack)


def exhaustive():
    for q in range(2, 6):
        for p in range(1, q):
            for ell in range(4, 10):
                b, _ = parameters(ell, p, q)
                width = b-ell-1
                family = {}
                for inner in product((0, 1), repeat=width):
                    bits = (1,)+inner+(1,)
                    word, slack = verify(ell, p, q, bits, 0, ell == 4 and q <= 3)
                    family[inner] = word
                assert len(set(family.values())) == 2**width
                assert len(set(map(len, family.values()))) == 1
                for bits, w in family.items():
                    for i, e in enumerate(bits):
                        if e == 1:
                            continue
                        other = family[bits[:i]+(1,)+bits[i+1:]]
                        x, y = [j for j, pair in enumerate(zip(w, other)) if pair[0] != pair[1]]
                        assert x+1 == y and w[x:y+1] == '10' and other[x:y+1] == '01'
                        stats['swaps'] += 1


if __name__ == '__main__':
    exhaustive()
    rng = Random(8802)
    for _ in range(38):
        q = rng.randint(2, 10)
        p = rng.randint(1, q-1)
        ell = rng.randint(4, 28)
        b, _ = parameters(ell, p, q)
        errors = [1]+rng.choices([0, 1], k=b-ell-1)+[1]
        verify(ell, p, q, errors, rng.randint(0, 8*q*b))
    print(dict(stats))
