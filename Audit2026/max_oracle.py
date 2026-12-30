"""Finite check of the maximum number of alphabet-sized string attractors.

Run with Python 3.11+ via python3 -B Audit2026/max_oracle.py from the root.
The candidate is imported only for comparison with independent counts.
Indices start at zero. Each exhaustive class has one representative up to
renaming (reversals are retained). The theorem only enters after enumeration.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod
import random

SEED = 312071
rng = random.Random(SEED)
stats = Counter()
killed = {}


def canonical(w):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in w)


def representatives(n, limit):
    def extend(prefix, size):
        if len(prefix) == n:
            if size > 1:
                yield prefix
            return
        for x in range(min(limit, size + 1)):
            yield from extend(prefix + (x,), max(size, x + 1))
    yield from extend((0,), 1)


def covers(w):
    # A mark hits a factor iff it lies in the union of ALL its occurrences.
    union = {}
    for i in range(len(w)):
        interval = 0
        for j in range(i, len(w)):
            interval |= 1 << j
            f = w[i:j+1]
            union[f] = union.get(f, 0) | interval
    return union


def literal(w, k):
    # Cross-check without letter restriction, interval bit sets or pruning.
    seen = {w[i:j] for i in range(len(w)) for j in range(i+1, len(w)+1)}
    ans = 0
    for marks in combinations(range(len(w)), k):
        touched = {w[i:j] for p in marks for i in range(p+1)
                   for j in range(p+1, len(w)+1)}
        ans += touched == seen
    return ans


def count(w, masks, check_bridge=False):
    pos = [[1 << i for i, t in enumerate(w) if t == x] for x in sorted(set(w))]
    constraints = sorted(set(masks.values()), key=int.bit_count)
    stats['rainbow tuples'] += prod(map(len, pos))
    if check_bridge:
        k = len(pos)
        r = len(w) % k
        bridge = masks.get(w[k-1:k+r+1], 0) if len(w) >= k+r+1 else 0
        stats['bridge tuples'] += prod(map(len, pos))
    total = 0
    for marks in product(*pos):
        mask = sum(marks)
        ok = True
        for region in constraints:
            if not (region & mask):
                ok = False
                break
        if check_bridge and ok != (not bridge or bool(mask & bridge)):
            raise AssertionError(('bridge', w, marks, ok, bridge))
        total += ok
    return total


def bound(n, k):
    m, r = divmod(n, k)
    cap = m**(k-r) * (m+1)**r
    if m == 1 or r == k-1:
        return cap
    return cap - 2**r * m**(k-r-2)


EXTRAS = {tuple(map(int, s)) for s in ('0011', '0001', '000122',
                                         '010102', '01010233')}


def equality(w, freq, periodic):
    n, k = len(w), len(freq)
    if n < 2*k:
        edges = Counter((x, y) for x, y in zip(w, w[1:])
                        if x != y and freq[x] == freq[y] == 2)
        return max(freq.values()) <= 2 and all(v == 2 for v in edges.values())
    return periodic or (n == 2*k and (w in EXTRAS or canonical(w[::-1]) in EXTRAS))


def check(w, category):
    w = canonical(w)
    freq = Counter(w)
    n, k = len(w), len(freq)
    periodic = all(x == i % k for i, x in enumerate(w))
    sets = covers(w)
    value = count(w, sets, periodic)
    if n <= 8 and category == 'exhaustive':
        brute = literal(w, k)
        stats['all subsets'] += comb(n, k)
        if value != brute:
            raise AssertionError(('two oracles', w, value, brute))
    expected = bound(n, k)
    maximizer = equality(w, freq, periodic)
    if value > expected or (value == expected) != maximizer:
        raise AssertionError(('theorem', w, value, expected, maximizer))
    if category == 'exhaustive':
        # Mutations are checked against the actual count, not the formula.
        m, r = divmod(n, k)
        cap = m**(k-r) * (m+1)**r
        if m == 1 and max(freq.values()) <= 2 and value < cap:
            killed.setdefault('all balanced short words tie', w)
        if n == 2*k and not periodic and value == expected:
            killed.setdefault('omit extras k=' + str(k), w)
        if m >= 2 and 0 < r < k-1 and periodic:
            if value != cap - m**(k-r-2):
                killed.setdefault('drop 2^r', w)
            pairs = {f: v for f, v in sets.items() if len(f) <= 2}
            if 'only pairs matter' not in killed and count(w, pairs) != value:
                killed['only pairs matter'] = w
        if m == r == 2 and k >= 4 and sorted(freq.values()) == [2]*(k-1)+[4]:
            if value < expected:
                killed.setdefault('unbalanced product tie suffices', w)
    stats[category] += 1
    return value


def tie_count(n, k):
    # Number of maximizing words up to renaming alone. For n<2k the
    # singleton letters give g gaps. Choose a double runs and b pairs
    # of matching gaps, then compose the remaining doubled letters.
    if n > 2*k:
        return 1
    if n == 2*k:
        return {2: 4, 3: 5, 4: 3}.get(k, 1)
    g, r = 2*k-n+1, n-k
    total = 0
    for a in range(min(g, r)+1):
        for b in range(min((g-a)//2, r-a)+1):
            ways = factorial(g) // (factorial(g-a-2*b)*factorial(a)
                                     * factorial(b)*2**b)
            sizes = comb(r-a-1, b-1) if b else int(r == a)
            total += ways*sizes
    return total


def run():
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path.cwd()))
    from Transversals.maximizers import counts
    assert counts(2, 1) == (1, 1, 1)
    for n in range(2, 17):
        limit = n if n <= 10 else (3 if n == 11 else 2)
        best = {}
        ties = Counter()
        fixed = Counter()
        orbits = Counter()
        for w in representatives(n, limit):
            k = max(w) + 1
            value = check(w, 'exhaustive')
            if value > best.get(k, -1):
                best[k], ties[k] = value, 0
                fixed[k] = orbits[k] = 0
            if value == best[k]:
                ties[k] += 1
                rev = canonical(w[::-1])
                fixed[k] += w == rev
                orbits[k] += w <= rev
        for k in range(2, limit+1):
            if counts(n, k) != (ties[k], fixed[k], orbits[k]):
                raise AssertionError(('orbits', n, k, ties, fixed, orbits))
            if best[k] != bound(n, k) or ties[k] != tie_count(n, k):
                raise AssertionError(('maximum', n, k, best, ties))
        print('n', n, 'ties in order k=2..' + str(limit), *(ties[k] for k in range(2, limit+1)), flush=True)
    for k in range(2, 9):
        for m in range(1, 5):
            for r in range(k):
                w = tuple(i % k for i in range(m*k+r))
                check(w, 'periodic')
                # Rotate at the partial block and reverse the last full block.
                t = len(w) - r
                check(w[t:] + w[:t], 'rotation')
                check(w[:t-k] + w[t-k:t][::-1] + w[t:], 'block reversal')
                check(tuple(sorted(w)), 'constant runs')
    for i in range(800):
        n = rng.randint(11, 34)
        k = rng.randint(2, 6)
        w = [j % k for j in range(n)]
        if i % 4 == 0:
            w[k:] = rng.choices(range(k), k=n-k)
        if i % 4 < 2:
            rng.shuffle(w)
        elif i % 4 == 2:
            a, b = rng.sample(range(n), 2)
            w[a], w[b] = w[b], w[a]
        else:
            a, b = rng.sample(range(k), 2)
            w[a] = b
        v = check(w, 'random')
        permutation = rng.sample(range(k), k)
        other = check([permutation[x] for x in reversed(w)], 'reverse and rename')
        if other != v:
            raise AssertionError(('symmetry', w, v, other))
    if len(killed) != 7:
        raise AssertionError(('mutations surviving', killed))
    print('seed', SEED, 'checks', dict(stats))
    print('first witnesses against mutations', killed)


if __name__ == '__main__':
    run()
