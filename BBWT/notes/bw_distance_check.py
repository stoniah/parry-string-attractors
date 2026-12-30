"""Direct tests of the two separate arguments in bw-distance.md, Python 3."""
from collections import Counter, defaultdict
from itertools import product
from math import prod
from random import Random

from bw_witness import (MARK, HEAD, instance, data, dimensions, protected,
                        certificates, gain_bound)


def runs(x):
    return int(bool(x))+sum(a != b for a, b in zip(x, x[1:]))


def aligned(x, y):
    """Minimum unit edit script by dynamic programming."""
    cost = {}
    back = {}
    for i in range(len(x)+1):
        for j in range(len(y)+1):
            if i == j == 0:
                cost[i, j] = 0
                continue
            cost[i, j], back[i, j] = min(
                (cost[i-u, j-v]+int(u != v or x[i-1] != y[j-1]), (i-u, j-v))
                for u, v in [(1, 0), (0, 1), (1, 1)] if i >= u and j >= v)
    i, j = len(x), len(y)
    budget = cost[i, j]
    stretches = []
    while i or j:
        r, s = i, j
        while (i or j) and cost[i, j] == cost[back[i, j]]:
            i, j = back[i, j]
        if i < r:
            assert x[i:r] == y[j:s]
            stretches.append((i, j, r-i))
        if i or j:
            i, j = back[i, j]
    assert len(stretches) <= budget+1
    return budget, stretches


def upper(x, y, D, U, a):
    k, stretches = aligned(x, y)
    n = max(len(x), len(y))
    pool, near, pairs = set(), set(), {}
    counts = defaultdict(Counter)
    for i, j, length in stretches:
        pool.update(range(i+max(0, length-U), i+length))
        for t in range(1, length-D+1):
            pairs[i+t] = j+t
            if length-t < U:
                near.add(i+t)
            else:
                counts[x[i+t:i+t+U]][x[i+t-1]] += 1
    assert n-len(pairs) <= k+(k+1)*D
    assert len(pool) <= (k+1)*U
    live = {i for i in pairs if i in near or
            counts[x[i:i+U]].most_common(1)[0][0] == x[i-1]}
    assert (len(pairs)-len(live))*(U+1) <= n*(n.bit_length()-1)
    edges = []
    for i in sorted(near):
        if i not in live:
            continue
        for j in sorted(live):
            if x[i-1] != x[j-1] and x[i:i+D] == x[j:j+D]:
                edges.append((i, j))
                live.difference_update((i, j))
                break

    def residual(w, indices):
        return ''.join(w[i-1] for i in sorted(indices, key=lambda i: w[i:]+w[:i]))
    assert residual(x, live) == residual(y, [pairs[i] for i in live])
    assert (a+1)**(len(edges)*D) <= n**(n+a*len(pool))
    if edges:
        def mass(d):
            contexts = [(x+x)[i+len(x)-d:i+len(x)] for i in range(len(x))]
            c = Counter(contexts)
            return [c[s] for s in contexts]

        def potential(m):
            return prod(m)*prod(m[e] for e in pool)**a

        old = mass(0)
        for t in range(D):
            new = mass(t+1)
            for i, j in edges:
                e, f = i+t, j+t
                assert e in pool and new[e]+new[f] <= old[e] == old[f]
            assert (a+1)**len(edges)*potential(new) <= potential(old)
            old = new
    return len(edges)


def lower(h, d, copies, pad):
    x, y, edits = instance(h, d, copies, pad)
    n, k, w, step = dimensions(h, d, copies)
    assert [i for i in range(len(x)) if x[i] != y[i]] == edits
    remove = set()
    for flag in edits:
        marker = flag-len(MARK)
        start = marker-2*h*d
        remove.update(range(start-2*w, start))
        remove.update(range(marker, flag+2))
        remove.update(i+1 for i in range(start, marker, 2) if x[i] == '1')
    assert len(remove) == k*(2*w+7+d)
    gaps = sum(protected(digits, i, j, h)
               for _, _, edited, digits in data(h, d, copies) if edited
               for i in range(d) for j in range(h))
    assert gaps == certificates(h, d, copies)

    def direct(s):
        assert s.count(HEAD) == 1 and s.count(MARK) == k*(2*h+1)
        # Truncation is certified by strict ordering of *every* adjacent key.
        cap = 2*step+len(HEAD)+2*w+pad
        def key(i):
            return s[i:i+cap]
        order = sorted(range(len(s)), key=key)
        assert order[0] == 0 and s.endswith('1')
        assert all(key(i) < key(j) for i, j in zip(order, order[1:]))
        if n+pad < 1500:
            assert order == sorted(order, key=lambda i: s[i:]+s[:i])
        out = ''.join(s[i-1] for i in order)
        kept = ''.join(s[i-1] for i in order if i not in remove)
        return runs(out), runs(kept), runs(s[-1]+'$'+out[1:])

    p, q, r = direct(x)
    u, v, t = direct(y)
    assert v-q >= 2*gaps and u-p >= gain_bound(h, d, copies)
    assert t-r == u-p
    return u-p


def main():
    words = [''.join(z) for t in range(1, 6) for z in product('01', repeat=t)]
    count = matched = 0
    for x, y in product(words, repeat=2):
        for end in ('', '$'):
            for D, U, a in [(1, 2, 1), (1, 4, 5), (2, 3, 3), (2, 5, 2)]:
                matched += upper(x+end, y+end, D, U, a)
                count += 1
    rng = Random(71)
    for _ in range(600):
        x = ''.join(rng.choices('0001112', k=rng.randrange(10, 65)))
        y = list(x)
        for _ in range(rng.randrange(1, 10)):
            i = rng.randrange(len(y))
            y[i:i+rng.randrange(2)] = rng.choices('012', k=rng.randrange(2))
        D = rng.randrange(1, 7)
        matched += upper(x, ''.join(y), D, rng.randrange(D, 22), rng.randrange(1, 9))
        count += 1
    print('upper trials, matched edges:', count, matched)
    for h, d, f in [(4, 1, 1), (4, 2, 1), (4, 3, 2), (4, 4, 1), (8, 2, 3),
                    (8, 3, 1), (16, 2, 1), (32, 1, 7), (128, 1, 1)]:
        print('h, d, bundles, observed gain:', h, d, f, lower(h, d, f, d*f))
    for b in (20, 21, 64):
        h = 2**b
        for d in (1, 2, 3, 4, 20, 200):
            for f in (1, h-1):
                n, k, w, _ = dimensions(h, d, f)
                assert w <= 4*d*b and n <= 64*k*d*h*h
                assert gain_bound(h, d, f)*256 >= k*d*h
    print('36 unexpanded size and certificate checks')


if __name__ == '__main__':
    main()
