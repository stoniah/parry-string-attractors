"""Two separate deterministic referee checks with no project imports.

The first compares ordinary edges, reduced graphs and the opposite-letter
permissions in tight.md, using integer masks. The second recomputes all
five states on complete words with their last symbol removed.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Statement-first tests
from itertools import product, permutations

def edges(w, D=None):
    z = [i for i, x in enumerate(w) if x == '0']
    o = sum((1 << i for i, x in enumerate(w) if x == '1'))
    ans = {i: o for i in z}
    for a, b in [(0, 0)] if D is None else product(range(2), repeat=2):
        n = len(w) - b
        for d in range(1, n - a + 1):
            occ = {}
            for i in range(a, n - d + 1):
                j = i + d
                l = int(a and D & 1 and (w[i - 1] != w[i]))
                r = int(b and D & 2 and (w[j] != w[j - 1]))
                key = w[i:j]
                occ[key] = occ.get(key, 0) | (1 << j + r) - (1 << i - l)
            for s in occ.values():
                for k in tuple(ans):
                    if not s >> k & 1:
                        ans[k] &= s
                        if not ans[k]:
                            del ans[k]
                if not ans:
                    return {}
    return ans

def count(w, D=None):
    return sum((x.bit_count() for x in edges(w, D).values()))

def graph(w):
    rows = set(edges(w).values())
    assert len(rows) <= 5, (w, rows)
    return min((' '.join(sorted(set((''.join((str(r >> i & 1) for r in p)) for i in range(len(w)) if any((r >> i & 1 for r in p)))))) for p in permutations(rows)))

def pred(t):
    k = len(t)
    if k == 1:
        return t[0]
    a, b = t[-2:]
    X = a if b == 1 else (b - 1) * (a * b + 1)
    Y = b * (b + 1) if a == 1 else X
    if k == 2:
        return Y if a == 1 else X + b - 1
    d = t[-3]
    if k == 3:
        return d * X + Y
    A, B = (d * a, a) if b == 1 else ((d + 1) * a * b * (b - 1), (d + 1) * (b - 1))
    import math
    return A * math.prod((v + 1 for v in t[:-3])) + B * ((1 + (k % 2 == 0)) * math.prod((v + 1 for v in t[k % 2 == 0:-3:2])) + (k == 5 and t[1] == b == 1))

def expand(w, u):
    return ('1' if w[0] == '1' else '') + '1'.join(('0' * (u - int(x)) for x in w)) + ('1' if w[-1] == '1' else '')

def ct(w, T):
    import math
    K = 2 ** len(T)
    U = math.prod(T)
    j = len(w) - 1
    if w in ('0' * j + '1', '1' + '0' * j):
        return (j - 1) * (K // 2) * (U + 1) if j >= 2 else U // T[0] * (K // 2 * (T[0] - 1) + 1)
    c, l, r, b = [count(w, i) for i in range(4)]
    L = K if w[0] == '1' else U
    R = K if w[-1] == '1' else U
    return K * U * c + L * (l - c) + R * (r - c) + (w[0] != w[-1]) * (b - l - r + c)

def balanced(w):
    for d in range(2, len(w)):
        v = [w[i:i + d].count('1') for i in range(len(w) - d + 1)]
        if max(v) - min(v) > 1:
            return False
    return True

def binary(n):
    return map(''.join, product('01', repeat=n))
total = 0
exc = 0
for k in range(1, 11):
    for t in product(range(1, 5), repeat=k):
        a, b = ('1', '0')
        for d in t:
            a, b = (b, b * d + a)
            if len(b) > 100:
                break
        if len(b) > 100:
            continue
        total += 1
        c = count(b)
        assert c == pred(t), (t, b, c, pred(t))
        exc += int(k == 5 and t[1] == t[-1] == 1)
print(total, exc)
total = 0
nz = 0
for n in range(2, 12):
    for w in binary(n):
        if '11' in w or '1' not in w:
            continue
        for t in [(2,), (3,), (5,), (2, 2), (2, 3), (3, 2), (2, 2, 2)]:
            b = w
            for u in t:
                b = expand(b, u)
            if len(b) > 105:
                continue
            total += 1
            c = count(b)
            nz += int(c > 0)
            assert c == ct(w, t), (w, t, b, c, ct(w, t))
print(total, nz)
G = {}
g = 0
for n in range(2, 17):
    best = 0
    winners = []
    for w in binary(n):
        t = count(w)
        if t == best:
            winners.append(w)
        elif t > best:
            best = t
            winners = [w]
        if t and balanced(w):
            g += 1
            G.setdefault(graph(w), w)
    assert best == n // 2 * ((n + 1) // 2) - (n % 2 == 0 and n >= 4)
    if n >= 5:
        assert len(winners) == 2
print(g, G, graph('000101000101000'))
for w in ('01001010100101010010', '001010010100101'):
    print(w, graph(w))
m = 0
for n in range(2, 11):
    for w in binary(n):
        if '11' in w or '1' not in w or w in ('0' * (n - 1) + '1', '1' + '0' * (n - 1)):
            continue
        for u in (2, 3, 4):
            x = expand(w, u)
            c, l, r, b = [count(w, i) for i in range(4)]
            L = u if w[0] == '0' else 2
            R = u if w[-1] == '0' else 2
            p = [2 * u * c, 2 * u * c + L * (l - c), 2 * u * c + R * (r - c), ct(w, (u,))]
            a = [count(x, i) for i in range(4)]
            assert p == a, (w, u, a, p)
            m += 1
print(m)
for j in range(1, 5):
    for u in range(2, 5):
        x = expand('0' * j + '1', u)
        print(j, u, count(x), [count(x, i) for i in range(4)], edges(x))
m = 0
for n in range(2, 11):
    for w in binary(n):
        if '11' in w or '1' not in w or w in ('0' * (n - 1) + '1', '1' + '0' * (n - 1)):
            continue
        C = [edges(w, d) for d in range(4)]
        for u in (2, 3, 4):
            x = expand(w, u)
            start = [int(w[0]) + sum((u + 1 - int(c) for c in w[:i])) for i in range(n)]
            for D in (None, 0, 1, 2, 3):
                p = {}
                for i, c in enumerate(w):
                    if c != '0':
                        continue
                    for j, b in enumerate(w):
                        if b != '1':
                            continue
                        for off, side in product(range(u), range(2)):
                            hl = side == 1 if w[0] == '0' else off == u - 1
                            hr = side == 0 if w[-1] == '0' else off == 0
                            H = int(hl) + 2 * int(hr)
                            if C[(3 if D is None else D) & H].get(i, 0) >> j & 1:
                                z = start[i] + off
                                p[z] = p.get(z, 0) | 1 << start[j] - 1 + u * side
                a = edges(x, D)
                assert a == p, (w, u, D, a, p)
                m += 1
print(m)

# Proof review, complete.md lines 62–78

def explicit(ds):
    prev, w = ('1', '0')
    for d in ds:
        prev, w = (w, w * d + prev)
    return w

def states(w):

    def pairs(cropped=False, permission=0):
        s = w[:-1] if cropped else w
        hits = {}
        for i in range(len(s)):
            for j in range(i + 1, len(s) + 1):
                u = s[i:j]
                hi = j + int(cropped and permission & 1 << int(w[j]) != 0)
                hits[u] = hits.get(u, 0) | (1 << hi) - (1 << i)
        ans = set()
        m = (1 << len(w)) - 1
        H = set(hits.values())
        for i, c in enumerate(w):
            if c == '0':
                y = m
                for h in H:
                    if not h >> i & 1:
                        y &= h
                ans.update(((i, j) for j, d in enumerate(w) if d == '1' and y >> j & 1))
        return ans
    q = pairs()
    return [len(q & pairs(True, k)) for k in range(4)] + [len(q)]
checked = 0
for k in range(3, 8):
    for ds in product(range(1, 4) if k <= 5 else range(1, 3), repeat=k):
        d, a, b = ds[-3:]
        A, B = (d * a, a) if b == 1 else ((d + 1) * a * b * (b - 1), (d + 1) * (b - 1))
        for j, p in enumerate(reversed(ds[:-3]), 4):
            A *= p + 1
            if j % 2:
                B *= p + 1
        h = explicit(ds)[:-1]
        if len(h) > 140:
            continue
        X = A + B
        Q = [A, X if k % 2 == 0 or (k == 3 and b == 1) else A, X if k % 2 else A, X, X]
        assert states(h) == Q, ds
        checked += 1
print(checked)
