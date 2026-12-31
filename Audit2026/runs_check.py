"""Replay the three-edge minimum-run theorem from definitions. No project imports."""
from collections import Counter
from itertools import product
from random import Random
import re
import sys


def B(w):
    # Concatenation of two strictly increasing Lyndon words is Lyndon.
    stack = []
    for c in w:
        stack.append(c)
        while len(stack) >= 2 and stack[-2] < stack[-1]:
            v = stack.pop()
            stack[-1] += v
    rows = []
    for u in stack:
        for i in range(len(u)):
            r = u[i:] + u[:i]
            key = (r * (2 * len(w) // len(r) + 1))[:2*len(w)]
            rows.append((key, r[-1]))
    return ''.join(c for _, c in sorted(rows))


def cycles(w):
    # Forward LF, sorted by minimum row. Return the last factor first.
    lf = [None] * len(w)
    for rank, i in enumerate(sorted(range(len(w)), key=w.__getitem__)):
        lf[i] = rank
    for i in range(len(w)):
        if lf[i] is None:
            continue
        j, s = i, ''
        while lf[j] is not None:
            s = w[j] + s
            lf[j], j = None, lf[j]
        assert i == j
        yield s


def I(w):
    return ''.join(reversed(list(cycles(w))))


def J(w):
    f, *fs = cycles(w[-1] + w[:-1])
    return f + ''.join(reversed(fs))


def S(w):
    d, c = I(w[-1] + w[:-1]).split('a')
    return c + d


def cut(z, i):
    v = B(z[i:] + 'a' + z[:i])
    w = v[1:] + v[:1]
    assert S(w) == z
    return w


def exposed(z):
    return z[0] > 'b' or z[-1] > 'b'


def finish(z):
    if exposed(z):
        return 0
    assert z.endswith('bb')
    t = 'b' + B(z[1:-1]) + 'b'
    assert J(t) == z and t.startswith('bb')
    assert S(I(cut(t, 2)))[0] == max(z)
    return 2


def check(z):
    assert not exposed(z) and z[1] > 'b' and z[-2] > 'b'
    blocks = [(m.start(2), m[2], len(m[1])) for m in re.finditer('(b+)([^b]+)', z)]
    a = blocks[0][1]
    later = [(i, s, r) for i, s, r in blocks[1:] if s >= a]
    heavy = [(i, s) for i, s, r in later if r > 1]
    if not later:
        assert all(z > z[j:] for j in range(1, len(z)) if z[j] == 'b')
        assert J(z) == S('a' + z) and S(B('a' + z))[0] > 'b'
        return 'initial'
    if any(all(x < y for _, y in heavy) for _, x, _ in later):
        branch, pos = ('between' if heavy else 'none'), 1 + len(a)
    elif len(heavy) == 1:
        i, y = heavy[0]
        h = max(s for _, s, _ in blocks)
        if y == h:
            t = max(s[j:] for _, s, _ in blocks for j in range(len(s)))
            if h < t:
                w = cut(z, 0)
                assert w[-2] > 'b' and exposed(S(B(w)))
                return 'proper'
            branch, pos = 'split', i-1
        elif y[0] == z[1]:
            branch, pos = 'clip', i+1
        else:
            return 'outside'
    else:
        return 'outside'
    w = cut(z, pos)
    assert w.split('a')[1][:1] > 'b', (z, pos, w)
    v = B(w)
    assert I(v) == w
    target = S(v)
    if branch == 'split':
        assert w.endswith('bb') and v.startswith('bb')
    else:
        assert w[-1] > 'b' and exposed(target)
    if v.endswith('a'):
        if branch == 'split':
            assert I('a' + v[:-1]).endswith('bba') and target.endswith('bb')
            if not exposed(target):
                branch = 'fallback'
        else:
            assert target[-1] > 'b'
    else:
        assert target[0] > 'b'
    assert 1 + finish(target) <= 3
    return branch


def short(alphabet, last):
    for n in range(3, last+1):
        for u in product(alphabet, repeat=n-2):
            if 'b' not in (u[0], u[-1]):
                yield 'b' + ''.join(u) + 'b'


def stress(seed, total):
    rng = Random(seed)
    for _ in range(total):
        high = rng.choice(['cd', 'cde', 'cdef', 'cdefg'])
        a = rng.choice(high)
        t = high[-1]*rng.randint(1, 5) + rng.choice(['', high[0]])
        options = [a, a + t, t, high[0] + t, high[0], high[-1]]
        pieces = ['b', a]
        j = rng.randrange(2, 15)
        gap = rng.randrange(j)
        for i in range(j):
            x = rng.choice(options)
            r = rng.randint(2, 25) if i == gap or x < a else 1
            pieces.extend(['b'*r, x])
        yield ''.join(pieces) + 'b'


def run():
    for alphabet, last in [('bcd', 12), ('bcde', 10)]:
        c = Counter(map(check, short(alphabet, last)))
        print(alphabet, sum(c.values()), sorted(c.items()), flush=True)
        extra = Counter()
        for z in short(alphabet, last):
            m = multi(z)
            if m is not None:
                k = check(z)
                assert k in ('between', 'outside')
                if k == 'between':
                    extra['overlap'] += 1
                extra[m] += 1
        print('multiple runs', extra)
    table = str.maketrans('cdefg', 'fhnxz')
    c = Counter()
    for z in stress(25117531, 3000):
        k = check(z)
        assert k == check(z.translate(table))
        c[k] += 1
    print('seeded', sum(c.values()), sorted(c.items()))


def multi(z):
    blocks = [(m.start(2), m[2], len(m[1])) for m in re.finditer('(b+)([^b]+)', z)]
    a = blocks[0][1]
    h = max(x for _, x, _ in blocks)
    gaps = [(i, s, r) for i, s, r in blocks if r > 1]
    if len(gaps) < 2:
        return None
    for i, s, _ in gaps:
        if s != h:
            continue
        if any(j != i and y <= a for j, y, _ in gaps):
            continue
        sizes = [d for j, _, d in gaps if j != i]
        if not (max(sizes) == 2 or (min(sizes) >= 3 and sizes != [3])):
            continue
        t = max(x[j:] for _, x, _ in blocks for j in range(len(x)))
        if t > h:
            assert B(z)[-1] > 'b' and exposed(S(B(cut(z, 0))))
            return 'proper'
        w = cut(z, i-1)
        prefix = w.split('a')[0]
        t0 = len(prefix) - len(prefix.rstrip('b'))
        assert w.endswith('bb') and t0 != 1 and (t0 == 0 or min(sizes) > 2), (z, i, w)
        pair(w)
        y = S(B(w))
        assert finish(y) <= 2
        return 'multi' if exposed(y) else 'multi-fallback'
    return None


def pair(w):
    s = w.split('a')[0]
    t = len(s) - len(s.rstrip('b'))
    if t == 1:
        return 'excluded'
    v = B(w)
    assert v.startswith('bb')
    y = S(v)
    assert exposed(y) or y.endswith('bb'), (w, v, y)
    if v.endswith('b'):
        l = v[-1] + v[:-1]
        r = len(w) - len(w.rstrip('b'))
        assert r+1 == len(l)-len(l.lstrip('b'))
        f = list(cycles(l))
        assert f.count('b') == t
        if t == 0:
            assert y.endswith('bb') if len(f) == 1 else y[-1] > 'b'
            return 'one' if len(f) == 1 else 'many'
        assert f[1:t+1] == ['b']*t and y.endswith('bb')
        return 'fixed'
    assert y.endswith('bb')
    return 'wrap' if v.endswith('a') else 'high'


def least(z):
    blocks = [(m[2], len(m[1])) for m in re.finditer('(b+)([^b]+)', z)]
    a = blocks[0][0]
    gaps = [r for _, r in blocks if r > 1]
    if not gaps or min(gaps) < 3 or gaps == [3] or min(blocks)[0] < a:
        return None
    w = cut(z, 1 + len(a))
    assert w[-1] > 'b' and w.split('a')[0].endswith('bb')
    v = B(w)
    y = S(v)
    assert y.endswith('bb') if v[-1] == 'b' else y[-1] > 'b'
    assert finish(y) <= 2
    return 'direct' if exposed(y) else 'fallback'


def long_runs():
    for alphabet, last in [('bcd', 12), ('bcde', 10)]:
        c = Counter()
        for z in short(alphabet, last):
            k = least(z)
            if k:
                c[k] += 1
                if check(z) == 'outside' and multi(z) is None:
                    c['additional'] += 1
        print('least', alphabet, c)
    rng = Random(25117533)
    c = Counter()
    for _ in range(1000):
        z = 'bc'
        size = rng.randint(1, 12)
        for _ in range(size):
            r = rng.randint(4 if size == 1 else 3, 16)
            z += 'b'*r + rng.choice(['c', 'cd', 'd', 'ddd', 'de', 'dfe'])
            if rng.randrange(2):
                z += 'b' + rng.choice(['c', 'd', 'ff'])
        k = least(z+'b')
        assert k
        c[k] += 1
    print('least seeded', c)


def guards():
    # Build the forward table on all short words, then compare the LF inverse.
    for n in range(1, 8):
        tab = {B(w): w for w in map(''.join, product('abcd', repeat=n))}
        assert len(tab) == 4**n and all(I(y) == w for y, w in tab.items())
    # A wrap can yield a closed vertex, and a single b before p matters.
    assert S(B(cut('bcbbdb', 3))) == 'bcdbbb'
    assert S(B('bcbabb')) == 'bbbcb'
    # Removing the common-initial condition or allowing two equal rivals
    # can put a b immediately after the marker. Splitting below H can fail.
    assert 'ab' in cut('bcbbdbdcb', 5)
    assert 'ab' in cut('bcbbcbbcb', 3)
    w = cut('bcbbdbdcddb', 3)
    assert w.endswith('cb') and S(B(w)) == 'bcdbbbdddcb'
    assert S(B(cut('bcbbbdbbbdb', 4))) == 'bdbdbbbbbcb'
    assert multi('bcbdbbcdbbdb') == 'multi-fallback'
    w = cut('bdccbbbbdccbbccdccbccbbbbdccbbcdccbcdccbccb', 9)
    assert w[-1] > 'b' and w.split('a')[0].endswith('bb') and S(B(w)).endswith('bb')
    # Outside the five endpoint tests obtained from Zheng's J identity.
    for z, k in [('bdbbcdbdbbdb', 'split'),
                 ('bdbddddcbbbbbbbbbbbbbbcddddcbbbdb', 'clip'),
                 ('bfbbbbbbbbbbcfbfbfbbbbbbbbbbbfb', 'fallback')]:
        v = z[1:-1]
        assert all(min(x[0], x[-1]) > 'b'
                   for x in (v, B(v), I(v), B(B(v)), I(I(v))))
        assert B(z)[-1] == 'b' and B('a'+z)[-1] > 'b'
        assert any(z[i:] > z for i in range(1, len(z)) if z[i] == 'b')
        assert 'ab' in cut(z, 2) and check(z) == k


def extra():
    c = Counter()
    for n in range(1, 9):
        for x in map(''.join, product('bcd', repeat=n)):
            if max(x) != 'b':
                for i in range(n+1):
                    c[pair(x[:i]+'a'+x[i:]+'bb')] += 1
    print('marked', sum(c.values()), sorted(c.items()))
    d = Counter()
    for n in range(3, 10):
        for x in map(''.join, product('bcd', repeat=n)):
            if x[-1] == 'b':
                continue
            for i in range(2, n):
                if x[i-2:i] == 'bb':
                    v = B(x[:i] + 'a' + x[i:])
                    y = S(v)
                    assert y.endswith('bb') if v[-1] == 'b' else y[-1] > 'b'
                    d[v[-1]] += 1
    print('high end', sum(d.values()), sorted(d.items()))

    rng = Random(25117532)
    c = Counter()
    for n in range(1500):
        high = rng.choice(['d', 'de', 'defg'])
        a, t = 'c', high[-1]*rng.randint(1, 5)
        size = 2 if n % 3 == 2 else rng.randint(3, 10)
        j = rng.randrange(size)
        z = 'b' + a
        for i in range(size):
            r = 2 if n % 3 == 0 else rng.randint(4 if size == 2 else 3, 10)
            if i == j:
                z += 'b'*rng.randint(2, 15) + t
            else:
                z += 'b'*r + rng.choice([t, high[0], high[0]+'c' if len(high) > 1 else t])
            if rng.randrange(3) == 0:
                z += 'b' + rng.choice([a, a+t, t])
        k = multi(z+'b')
        assert k is not None
        c[k] += 1
    print('multiple', sum(c.values()), sorted(c.items()))


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Use Python with assertions enabled')
    guards()
    run()
    extra()
    long_runs()
