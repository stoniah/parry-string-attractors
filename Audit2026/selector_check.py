"""Cross-check row and emitter projections via the CFL stack.
Run from the root with python3 -B -m Audit2026.selector_check.
"""
from itertools import product, combinations
from random import Random
from functools import lru_cache
import BBWT.notes.universal as u
rng = Random(170903)

@lru_cache(maxsize=50000)
def lyfac(t):
    if not t:
        return ()
    fs = []
    for s in t:
        f = s
        while fs and fs[-1] < f:
            f = fs.pop() + f
        fs.append(f)
    return tuple(fs)


def projection(t, picks, T):
    fs = lyfac(t) if T == 'B' else (t + ('$' if T == 'S' else ''),)
    rows = []
    o = 0
    m = 2 * len(t) + 2
    for f in fs:
        for i in range(len(f)):
            if o + i in picks:
                z = f[i:] + f[:i]
                key = (z * (m // len(f) + 1))[:m]
                rows.append((key, f[i - 1]))
        o += len(f)
    assert len(rows) == len(picks)
    return ''.join((l for _, l in sorted(rows)))


def words(a, n):
    return [''.join(p) for k in range(n + 1) for p in product(a, repeat=k)]


def extension(w, vs):
    for T in 'BCS':
        sel = u.extension_positions(w, T == 'B')
        assert sorted(set(sel)) == sel
        idx = set(sel)
        expect = projection(w, idx, T)
        for v in vs:
            got = projection(w + v, idx, T)
            assert got == expect, (w, v, T, idx, got, expect)
    return 3 * len(vs)


def replacement(w, sites, vs):
    sel = u.replacement_positions(w, sites)
    assert sorted(set(sel) - set(sites)) == sel
    idx = set(sel)
    ref = {T: projection(w, idx, T) for T in 'CS'}
    for v in vs:
        s = ''
        moved = set()
        rep = dict(zip(sites, v))
        for i, x in enumerate(w):
            if i in idx:
                moved.add(len(s))
            s += rep.get(i, x)
        for T in 'CS':
            got = projection(s, moved, T)
            assert got == ref[T], (w, sites, v, T, idx, got, ref[T])
    return len(vs) * 2
print('extension', sum((extension(w, words('abc', 3)) for w in words('ac', 9))))
print('replace', sum((replacement(w, S, list(product(['', 'a', 'c', 'bd'], repeat=k))) for w in words('ac', 7) for k in range(min(2, len(w)) + 1) for S in combinations(range(len(w)), k))))


def rand(a, n):
    return ''.join(rng.choices(a, k=n))
cnt = 0
for i in range(500):
    n = rng.randrange(1, 151)
    al = rng.choice(['ab', 'acb', 'abcdef'])
    root = rand(al, rng.choice([1, 3, 7, n]))
    w = (root * n)[:n]
    vs = [rand('%ac~', rng.randrange(101)) for _ in range(3)]
    cnt += extension(w, vs)
    k = rng.randrange(n + 1)
    sites = rng.sample(range(n), k)
    cnt += replacement(w, sites, [[rand('%ac~', rng.randrange(4)) for _ in sites] for _ in range(3)])
print('random', cnt)


def mutant():
    for w in words('01', 10):
        if not w:
            continue
        for T in 'BCS':
            idx = set(u.extension_positions(w, T == 'B'))
            idx.add(0)
            for v in words('01', 4):
                if projection(w, idx, T) != projection(w + v, idx, T):
                    return (w, v, T, idx)
assert mutant() == ('0', '1', 'B', {0})


def actual_emitters(t, picks, T):
    fs = lyfac(t) if T == 'B' else (t + ('$' if T == 'S' else ''),)
    idx = set()
    st = 0
    for f in fs:
        for i in range(len(f)):
            if st + i in picks:
                idx.add(st + (i + 1) % len(f))
        st += len(f)
    return projection(t, idx, T)


def convert(w, picks):
    fs = lyfac(w + '~')
    a = len(w) + 1 - len(fs[-1])
    out = {i - 1 for i in picks if i >= a}
    st = 0
    for f in fs[:-1]:
        out.update((st + (i - 1) % len(f) for i in range(len(f)) if st + i in picks))
        st += len(f)
    assert len(out) == len(picks)
    return out


def physical(w, vs):
    ids = set(u.extension_positions(w, True))
    J = convert(w, ids)
    for v in vs:
        s = w + v
        assert actual_emitters(s, J, 'B') == projection(s, ids, 'B'), (w, v, ids, J)
    return len(vs)
print('physical B remap', sum((physical(w, words('abcd', 3)) for w in words('ac', 9))))


def physical_mutant():
    for w in words('01', 10):
        ids = set(u.extension_positions(w, True))
        old = actual_emitters(w, ids, 'B')
        for v in words('01', 4):
            new = actual_emitters(w + v, ids, 'B')
            if old != new:
                return (w, v, ids, old, new)
assert physical_mutant() == ('00010', '11', {1, 2, 3}, '100', '010')
from math import isqrt
depthcount = 0
for n in list(range(1, 1001)) + [2 ** q + eps for q in range(10, 65) for eps in (-1, 0, 1)]:
    for c in range(1, n + 1) if n <= 1000 else [1, max(1, n // (16 * n.bit_length())), n]:
        d, v = u._depths(n, c)
        assert 1 <= d <= v <= n
        assert d & d - 1 == v & v - 1 == 0
        L = n.bit_length()
        a = max(1, isqrt(isqrt(n // (c * L))))
        b = (a + 1).bit_length() - 1
        if n >= 16 * c * L:
            assert a * a * b * c * L <= n
            assert 16 * d * d * c * b >= n * L >= d * d * c * b
            assert 4 * v * c * a >= n >= v * c * a
        depthcount += 1
print('depth checks', depthcount)
