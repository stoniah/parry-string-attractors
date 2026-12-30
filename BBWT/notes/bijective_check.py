"""Direct checks of the BBWT gap sweep and the binary sensitivity construction."""
from collections import Counter
from itertools import product
from random import Random

from bijective_witness import witness, removed, OLD
from optimal_check import reference


def duval(s):
    out = []
    i = 0
    while i < len(s):
        j, k = i+1, i
        while j < len(s) and s[k] <= s[j]:
            k = i if s[k] < s[j] else k+1
            j += 1
        while i <= k:
            out.append(s[i:i+j-k])
            i += j-k
    return out


def runs(s):
    return int(bool(s))+sum(x != y for x, y in zip(s, s[1:]))


def order(factors):
    """Sort periodic rotations by doubling, stopping at distinct ranks or 2n."""
    text = ''.join(factors)
    n = len(text)
    jump = list(range(1, n+1))
    i = 0
    for f in factors:
        jump[i+len(f)-1] = i
        i += len(f)
    rank = list(map(ord, text))
    depth = 1
    while depth < 2*n:
        radix = max(rank)+1
        keys = [a*radix+rank[j] for a, j in zip(rank, jump)]
        rows = sorted(range(n), key=keys.__getitem__)
        rank = [0]*n
        k = 0
        for prev, cur in zip(rows, rows[1:]):
            k += keys[prev] != keys[cur]
            rank[cur] = k
        if k+1 == n:
            break
        jump = [jump[j] for j in jump]
        depth *= 2
    return rows


def lower(h, copies, sigma, pad):
    factors, y, m, _ = witness(h, copies, sigma, pad=pad)
    x = ''.join(factors)
    assert [i for i in range(len(x)) if x[i] != y[i]] == [3]
    assert duval(x) == factors and duval(y) == [y]
    drop = removed(factors)
    assert len(drop) == 8*m+14
    moving = {}
    off = len(OLD)
    for i, f in enumerate(factors[2:-1]):
        off += len(f)
        if i % 2 == 0:
            moving.update((off-d, h-d) for d in range(1, h+1))
    base = None
    profiles = []
    groups = {}
    for blocks, trim in [(factors, 0), ([y], 0), ([y[1:]], 1)]:
        s = ''.join(blocks)
        assert duval(s) == blocks
        rows = order(blocks)
        # Each factor ends in 1. Text predecessors equal BBWT labels.
        emitted = ''.join(s[i-1] for i in rows)
        filtered = [i+trim for i in rows if i+trim not in drop]
        stable = [i for i in filtered if i not in moving]
        if base is None:
            base = stable
        assert stable == base
        residual = ''.join(x[i-1] for i in filtered)
        end = 0
        for r, i in enumerate(filtered):
            if i not in moving:
                continue
            p = moving[i]
            if blocks is factors:
                left = r-2*(p+1)
                groups[i] = left
                pattern = '1'*p+'00'+'1'*(p+2)
            else:
                left = r-(p+1)
                assert left == groups[i]
                pattern = '1'*p+'010'+'1'*(p+1)
            assert end <= left and residual.startswith(pattern, left)
            end = left+len(pattern)
        assert len(groups) == h*m
        profiles.append((runs(emitted), runs(residual)))
    (a, b), (c, e), (f, g) = profiles
    assert e-b == g-b == 2*m*h
    assert min(c, f)-a >= 2*m*h-2*len(drop)
    return len(x), m, e-b, c-a, f-a

def sweep(s, q, D):
    """Test every intermediate ordering, including exact endpoint charges."""
    n = len(s)
    cap = 4*n+3
    assert q <= D
    def rep(w):
        return (w*((cap+len(w)-1)//len(w)))[:cap]

    rotations, succ, labels, cuts = [], [], [], []
    for f in duval(s):
        start = len(rotations)
        if not cuts or cuts[-1][1] != f:
            cuts.append((start, f))
        for j in range(len(f)):
            rotations.append(rep(f[j:]+f[:j]))
            labels.append(f[j-1])
            succ.append(start+(j+1) % len(f))
    deleted = {i for i, _ in cuts}
    assert all(s[i-1] == labels[i] for i in range(n) if i not in deleted)
    # Restrict the joint predictor to within-text contexts of length D
    # and all cyclic factors. Only its effectiveness on crossing rows matters.
    samples = [(s[i:i+D], s[i-1]) for i in range(n-D+1)]
    samples += [(z[:D], c) for z, c in zip(rotations, labels)]
    mass = Counter(samples)
    best = {}
    for (key, c), v in mass.items():
        best[key] = max((v, c), best.get(key, (-1, '')))
    errors = 0
    for j, (key, c) in enumerate(samples):
        if best[key][1] != c:
            deleted.add(j if j < max(0, n-D+1) else j-max(0, n-D+1))
            errors += 1
    assert (D+1)*errors <= 2*n*((2*n).bit_length()-1)

    def comparison(keys, i, j):
        return (keys[i], -i) < (keys[j], -j)

    old = [(s[i:]+rep('$'))[:cap] for i in range(n)]
    initial = old
    low = rep('$')
    stop = n
    paid, endpoints = {}, set()
    for start, f in reversed(cuts):
        high = rep(f)
        good = low[:2*q] == high[:2*q] and len(f) > q
        new = [(s[i:stop]+high)[:cap] for i in range(stop)]+rotations[stop:]
        assert new[start:] == rotations[start:]
        assert sorted(range(stop), key=lambda i: (old[i], -i)) == sorted(
            range(stop), key=lambda i: (new[i], -i))
        for i in range(stop):
            if i in deleted:
                continue
            d = stop-i
            for j in range(stop, n):
                if j in deleted or labels[i] == labels[j]:
                    continue
                if comparison(old, i, j) == comparison(new, i, j):
                    continue
                assert comparison(old, i, j) and d < D
                e = j
                for k in range(d):
                    assert s[i+k] == s[e]
                    e = succ[e]
                assert low < rotations[e] < high
                if good and d >= q:
                    assert e not in endpoints
                    endpoints.add(e)
                    paid[i, stop] = e
                deleted.add(i)
                break
        low, stop, old = high, start, new
    assert old == rotations
    if n <= 16:
        full = ''.join(labels[i] for i in sorted(range(n), key=rotations.__getitem__))
        assert full == reference(s)
    for e in endpoints:
        j = e
        for _ in range(q-1):
            j = succ[j]
            assert j not in endpoints
    assert len(endpoints)*q <= n

    def output(keys):
        return ''.join(labels[i] for i in sorted(range(n), key=lambda i: (keys[i], -i))
                       if i not in deleted)
    assert output(initial) == output(rotations)
    return len(paid)


def main():
    cases = hits = 0
    for size, limit in [(2, 10), (3, 6)]:
        for length in range(1, limit+1):
            for digits in product('012'[:size], repeat=length):
                for q in (1, 2):
                    hits += sweep(''.join(digits), q, length+1)
                    cases += 1
    rng = Random(966)
    for _ in range(320):
        length = rng.randrange(10, 64)
        s = ''.join(rng.choices('0001112', k=length))
        q = rng.randrange(1, 5)
        hits += sweep(s, q, rng.randrange(q, length+1))
        cases += 1
    print('sweep trials and separated charges:', cases, hits)
    for h in (1, 2, 3):
        for copies, sigma, pad in [(1, 2, 0), (3, 3, 7)]:
            print('size, keys, filtered, substitution, deletion:',
                  lower(h, copies, sigma, pad))
    f, y, _, _ = witness(1)
    assert sweep(''.join(f), 1, len(y)+1) > 0


if __name__ == '__main__':
    main()
