"""Independent check of universal BBWT suffix envelope. Run as Python.
No repository imports. CFL via definition (longest Lyndon prefix).
"""
from itertools import product
from collections import Counter
from functools import cache
from random import Random


@cache
def ly(w):
    return bool(w) and all((w < w[i:] for i in range(1, len(w))))


@cache
def cfl(w):
    if not w:
        return ()
    i = next((i for i in range(len(w), 0, -1) if ly(w[:i])))
    return (w[:i],) + cfl(w[i:])


def rows(fs, k):
    keys = []
    lab = []
    shift = []
    for f in fs:
        st = len(keys)
        for i in range(len(f)):
            keys.append(((f[i:] + f[:i]) * (k // len(f) + 1))[:k])
            lab.append(f[i - 1])
            shift.append(st + (i + 1) % len(f))
    return (keys, lab, shift)


def check(w, vs):
    n = len(w)
    fs = cfl(w)
    aug = cfl(w + '~')
    a = n + 1 - len(aug[-1])
    assert aug[-1] == min(((w + '~')[i:] for i in range(n + 1)))
    assert a < n and fs == aug[:-1] + cfl(w[a:])
    blocks = set()
    i = 0
    prev = None
    for f in fs:
        if i >= a and prev != f:
            blocks.add(i)
        i += len(f)
        prev = f
    assert a in blocks and len(blocks) <= (n - a).bit_length()
    D = min(n, 2 + n % 3)
    U = min(n, D + 1 + n % 4)
    K = 2 * (n + max(map(len, vs)))
    key, lab, nxt = rows(fs, K)
    for i in range(a, n):
        assert key[i].startswith(w[i:])
    # Work with old cycles and the enlarged pool, independently of universal.py.
    pool = set(range(max(a, n - U), n))
    z = min(pool)
    while nxt[z] != min(pool) and nxt[z] == z + 1:
        z += 1
    z = nxt[z]
    for _ in range(D - 1):
        pool.add(z)
        z = nxt[z]
    assert len(pool) <= U + D - 1
    keep = set(range(n)) - blocks - set(range(max(n - D + 1, a), n))
    near = {i for i in keep if i >= a and n - i < U}
    for i in near:
        j = i
        for _ in range(D):
            assert j in pool
            j = nxt[j]
    modal = {}
    for i in keep - near:
        modal.setdefault(key[i][:U], Counter())[lab[i]] += 1
    keep -= {i for i in keep - near if lab[i] != modal[key[i][:U]].most_common(1)[0][0]}
    for i in sorted(near):
        if i not in keep:
            continue
        for j in sorted(keep):
            if key[i][:D] == key[j][:D] and lab[i] != lab[j]:
                keep -= {i, j}
                break

    def projected(k, l):
        return ''.join((l[i] for i in sorted(keep, key=lambda x: (k[x], x))))
    ref = projected(key, lab)
    for v in vs:
        new = cfl(w + v)
        assert new[:len(aug) - 1] == aug[:-1]
        k, l, _ = rows(new, K)
        i = 0
        for f in new:
            if i < n < i + len(f):
                assert i in blocks
            i += len(f)
        for i in range(n):
            assert k[i] == key[i] if i < a else k[i].startswith(w[i:])
            assert i in blocks or l[i] == lab[i]
        assert projected(k, l) == ref
    return len(vs)


def words(al, lo, hi):
    return [''.join(t) for i in range(lo, hi + 1) for t in product(al, repeat=i)]

# Exhaustion and larger randomized checks.
for al, n, m in [('01', 9, 5), ('012', 6, 3)]:
    vs = words(al, 0, m)
    print(al, n, m, sum((check(w, vs) for w in words(al, 1, n))))
rng = Random(17091)


def rand(al, n):
    return ''.join(rng.choices(al, k=n))
print('random', sum((check(rand(al, rng.randint(10, 55)), [rand(al, rng.randint(1, 35)) for _ in range(5)]) for al in ['01', '01234'] for _ in range(100))))
w = '01100010'
k, l, s = rows(cfl(w), 20)
assert cfl(w) == ('011', '0001', '0') and cfl(w + '1') == ('011', '000101')
assert k[2][:2] == k[6][:2] and l[2] != l[6] and (s[6] not in {5, 6, 7})
print('pool mutant detected', k[2][:2], l[2], l[6], s[6])


def out(w, t):
    fac = cfl(w) if t == 'B' else (w + ('$' if t == 'S' else ''),)
    k, l, _ = rows(fac, 2 * len(w) + 2)
    order = sorted(range(len(k)), key=k.__getitem__)
    word = ''.join((l[i] for i in order))
    return (word, order, 1 + sum((x != y for x, y in zip(word, word[1:]))))
cnt = 0
for h in range(2, 11):
    for z in [5, 7, 23]:
        s = '0' * z + '1'
        for j in range(1, h + 1):
            t = '0' + '011' * j
            s += t + '0000' + '1' * (3 + h - j) + '001'
            s += t + '01000' + '1' * (3 + j) + '001'
        s += '0' + '011' * (h + 2) + '01'
        for t in 'CSB':
            before = out(s, t)[2]
            for q in (1, 2, 3, 7, 24):
                after = out(s + '1' + '0' * (q - 1), t)[2]
                assert before - after == 2 * h - int(q > 1 and t != 'C')
                cnt += 1
print('quartet padded drops', cnt)
for m in range(2, 50):
    s = '000' + '01' * m
    starts = list(range(3, len(s), 2))
    for t in 'CSB':
        for v in ['001', '111']:
            ids = [i for i in out(s + v, t)[1] if i in starts]
            assert ids == (starts if v == '111' else starts[::-1])
print('all row-ID order reversal witnesses detected')


def pool_mutant(w, v):
    """Find a possible edge escaping the original pool, ignoring exact coincidences."""
    n = len(w)
    fs = cfl(w)
    k, l, nxt = rows(fs, 2 * n)
    a = 0
    for f in cfl(w + v):
        if a < n < a + len(f):
            break
        a += len(f)
    else:
        return
    blocks = set()
    i = 0
    prev = None
    for f in fs:
        if i >= a and prev != f:
            blocks.add(i)
        i += len(f)
        prev = f
    for D in range(2, n):
        for U in range(D + 1, n + 1):
            keep = set(range(n)) - blocks - set(range(max(n - D + 1, a), n))
            near = {i for i in keep if i >= a and n - i < U}
            pool = set(range(max(a, n - U), n))
            for i in sorted(near):
                x = i
                for d in range(1, D):
                    x = nxt[x]
                    if x in pool:
                        continue
                    for j in sorted(keep):
                        if k[i][:D] != k[j][:D] or l[i] == l[j]:
                            continue
                        if j not in near:
                            c = Counter((l[y] for y in keep - near if k[y][:U] == k[j][:U]))
                            if c[l[j]] < max(c.values()):
                                continue
                        return (w, v, fs, cfl(w + v), D, U, i, j, d, x, pool)
print('first pool mutant', next((r for w in words('01', 1, 8) for v in words('01', 1, 5) if (r := pool_mutant(w, v)))))
