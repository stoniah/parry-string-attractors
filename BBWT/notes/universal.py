"""Old source positions whose projected BWT labels survive every extension.

See universal.md. No extension is needed to choose the positions.
"""
from itertools import groupby
from math import isqrt


def _factors(s):
    """Duval, on integer ranks. Yield half-open intervals."""
    i = 0
    while i < len(s):
        j, k = i + 1, i
        while j < len(s) and s[k] <= s[j]:
            k = i if s[k] < s[j] else k + 1
            j += 1
        period = j - k
        while i <= k:
            yield i, i + period
            i += period


def _classes(keys):
    order = sorted(range(len(keys)), key=keys.__getitem__)
    ranks = [0] * len(keys)
    rank = 0
    for j, i in enumerate(order):
        if j and keys[i] != keys[order[j - 1]]:
            rank += 1
        ranks[i] = rank
    return ranks


def _contexts(s, cycles, d, u):
    """Class numbers at dyadic depths d <= u using cyclic doubling."""
    jump, label = list(range(1, len(s) + 1)), s.copy()
    for a, b in cycles:
        jump[b - 1] = a
        label[a:b] = [s[b - 1]] + s[a:b - 1]
    length, rank = 1, s
    while True:
        if length == d:
            short = rank
        if length == u:
            return short, rank, label
        rank = _classes([(x, rank[j]) for x, j in zip(rank, jump)])
        jump = [jump[j] for j in jump]
        length *= 2


def _depths(n, c):
    # Round down to powers of two. For small n/c use the same recipe
    # with a >= 1 and cap d by u. No floating-point powers.
    log = n.bit_length()
    a = max(1, isqrt(isqrt(n // (c * log))))
    u = max(1, n // (c * a))
    d = min(u, isqrt(n * log // (c * ((a + 1).bit_length() - 1))))
    return 1 << (d.bit_length() - 1), 1 << (u.bit_length() - 1)


def _keep(s, cycles, spans, omit):
    n = len(s)
    if not spans:
        return []
    d, u = _depths(n, len(spans))
    short, long, label = _contexts(s, cycles, d, u)
    near = [False] * n
    for a, b in spans:
        omit.update(range(max(a, b - d + 1), b))
        for i in range(max(a, b - u + 1), b):
            near[i] = True
    # The modal label comes from ALL rows, including those omitted.
    order = sorted(range(n), key=lambda i: (long[i], label[i]))
    for _, group in groupby(order, long.__getitem__):
        rows = list(group)
        modal = max((sum(1 for _ in bucket), v)
                    for v, bucket in groupby(rows, label.__getitem__))[1]
        omit.update(i for i in rows if not near[i] and label[i] != modal)

    # For each near vertex, match any live vertex of another color.
    # A previous unsuccessful search stays unsuccessful under deletions.
    order = sorted((i for i in range(n) if i not in omit),
                   key=lambda i: (short[i], label[i]))
    for _, group in groupby(order, short.__getitem__):
        rows = list(group)
        left, right = 0, len(rows) - 1
        for i in rows:
            if near[i] and i not in omit:
                while rows[left] in omit:
                    left += 1
                while rows[right] in omit:
                    right -= 1
                for j in (rows[left], rows[right]):
                    if label[i] != label[j]:
                        omit.update((i, j))
                        break
    return [i for i in range(n) if i not in omit]


def extension_positions(text, bijective=True):
    """Return zero-based positions in source order. False handles both C and S."""
    if not text:
        return []
    n, s = len(text), _classes(text)
    if not bijective:
        return _keep(s, [(0, n)], [(0, n)], {0})
    # The last factor in P followed by a fresh maximum contains the
    # entire region susceptible to a crossing for any possible extension.
    fixed = list(_factors(s + [n]))
    start, end = fixed.pop()
    assert start < n and end == n + 1
    omit = set()
    prev = None
    for a, b in _factors(s):
        v = s[a:b]
        if a >= start and v != prev:
            omit.add(a)
        prev = v
    assert start in omit
    return _keep(s, fixed + [(start, n)], [(start, n)], omit)


def replacement_positions(text, sites):
    """For C and S, allow each listed position to expand to any string."""
    n = len(text)
    sites = sorted(set(sites))
    if any(i < 0 or i >= n for i in sites):
        raise ValueError("site outside word")
    spans = [(a + 1, b) for a, b in zip([-1] + sites, sites + [n]) if a + 1 < b]
    return _keep(_classes(text), [(0, n)], spans, set(sites) | {a for a, _ in spans})
