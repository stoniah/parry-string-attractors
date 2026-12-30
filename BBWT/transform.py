"""BBWT, its stable-sort inverse and primitive moves on Unicode strings.
An integer rotates right by that many places. B and I apply BBWT and
its inverse. All algorithms here favor auditability over performance.
"""
from functools import cmp_to_key, lru_cache


def rotate(w, r):
    if not w:
        return w
    r %= len(w)
    return w[-r:] + w[:-r]


def lyndon_factors(w):
    """Duval's algorithm, in nonincreasing order."""
    i = 0
    while i < len(w):
        j, k = i + 1, i
        while j < len(w) and w[k] <= w[j]:
            k = i if w[k] < w[j] else k + 1
            j += 1
        size = j - k
        while i <= k:
            yield w[i:i+size]
            i += size


def omega_cmp(x, y):
    return (x + y > y + x) - (x + y < y + x)


@lru_cache(maxsize=32768)
def bbwt(w):
    """Direct definition using rotations of Lyndon factors."""
    rows = [rotate(f, r) for f in lyndon_factors(w) for r in range(len(f))]
    rows.sort(key=cmp_to_key(omega_cmp))
    return ''.join(x[-1] for x in rows)


def psi(last):
    """Stable sorted positions, the inverse LF permutation (zero-based)."""
    return sorted(range(len(last)), key=last.__getitem__)


@lru_cache(maxsize=32768)
def cycles(last):
    """From each least unvisited row, read one Lyndon word via inverse LF."""
    nxt = psi(last)
    seen = set()
    parts = []
    for start in range(len(last)):
        if start in seen:
            continue
        i = start
        letters = []
        while i not in seen:
            seen.add(i)
            i = nxt[i]
            letters.append(last[i])
        assert i == start
        parts.append(''.join(letters))
    return tuple(parts)


def inverse(last):
    return ''.join(reversed(cycles(last)))


def apply(w, op):
    if op == 'B':
        return bbwt(w)
    if op == 'I':
        return inverse(w)
    if isinstance(op, int):
        return rotate(w, op)
    raise ValueError(op)


def replay(w, path):
    for op in path:
        w = apply(w, op)
    return w


def forward_only(w, path):
    """Lazily replace I by B^(period-1). No time guarantee."""
    for op in path:
        if op == 'I':
            target = inverse(w)
            while w != target:
                w = bbwt(w)
                yield 'B'
        else:
            w = apply(w, op)
            yield op
