"""Seven minima. Independent row comparator, block reduction and route replay."""
from functools import cmp_to_key
from collections import Counter
from itertools import product
from random import Random
import re
import sys


def B(w):
    # Duval. Compare cycles by concatenation, without expanding to uniform length.
    i, rows = 0, []
    while i < len(w):
        j, k = i+1, i
        while j < len(w) and w[k] <= w[j]:
            k = i if w[k] < w[j] else k+1
            j += 1
        while i <= k:
            v = w[i:i+j-k]
            rows.extend(v[a:] + v[:a] for a in range(len(v)))
            i += j-k

    def cmp(a, b):
        return (a+b > b+a) - (a+b < b+a)

    return ''.join(u[-1] for u in sorted(rows, key=cmp_to_key(cmp)))


def inv(w):
    step = sorted(range(len(w)), key=w.__getitem__)
    seen, ans = set(), ''
    for i in range(len(w)):
        if i not in seen:
            j, s = i, ''
            while j not in seen:
                seen.add(j)
                j = step[j]
                s += w[j]
            assert j == i
            ans = s + ans
    return ans


def S(w):
    left, right = inv(w[-1]+w[:-1]).split('a')
    return right+left


def cut(z, i):
    v = B(z[i:]+'a'+z[:i])
    w = v[1:]+v[0]
    assert S(w) == z
    return w


def exposed(z):
    return max(z[0], z[-1]) > 'b'


def reverse(z):
    w = 'b'+B(z[1:-1])+'b'
    assert inv('b'+w[:-1]) == z[1:-1]+'bb'
    return w


def finish(y):
    if not exposed(y):
        assert y.endswith('bb')
        v = reverse(y)
        assert v.startswith('bb') and exposed(S(inv(cut(v, 2))))


def witness(z, i, follower, match=False):
    w = cut(z, i)
    assert w.split('a')[1][:1] == follower > 'b', (z, i, w)
    if match:
        assert w[0] == follower
    u = B(w)
    assert inv(u) == w
    y = S(u)
    if not exposed(y):
        assert not match and u[-1] == 'a' and w.endswith('bb') and y.endswith('bb')
        finish(y)
        return 'fallback'
    return 'direct'


def test(z):
    parts = list(re.finditer('(b+)([^b]+)', z))
    assert z.count('b') == 7 and len(parts) in (4, 5) and z[-2] > 'b'
    if B(z)[-1] != 'b' or B('a'+z)[-1] == 'b':
        return 'earlier'
    if all(z[i:] < z for i in range(1, len(z)) if z[i] == 'b'):
        return 'top'
    T = max(s[j:] for m in parts for s in [m[2]] for j in range(len(s)))
    if len(parts) == 5:
        return five(z, parts, T)
    a, c, d = (len(m[1]) for m in parts[1:])
    A, U, V, H = (m[2] for m in parts)
    if A == T:
        assert sum(len(m[1]) >= 2 and m[2] == T for m in parts) <= 1
        return 'first'
    assert U == T and V.endswith(T) and V != T and not A.endswith(T)
    assert (a, c, d) in [(1, 2, 2), (1, 3, 1)]
    t = T[-1]
    i, j = parts[2].start(2), parts[3].start(2)
    if d == 2:
        assert H > V and A != V
        if V > A:
            witness(z, i-1, t, True)
            return '122-middle'
        if H <= A or H == T:
            return '122-old'
        w = cut(z, j-1)
        assert w[0] == t and (H.endswith(T) or w.endswith('bb'))
        return '122-last-'+witness(z, j-1, H[-1], H.endswith(T))
    assert H <= A
    if V[0] <= A[0]:
        return '131-old'
    w = reverse(z)
    assert w[1:6] == H[-1]+'b'+t+'b'+t and 'bb' not in w[:-1]
    if w.endswith('bb'):
        finish(w)
    return '131-reverse'


def five(z, parts, T):
    x = [m[2] for m in parts]
    A, U, C, D, E = x
    r = next(j+1 for j, m in enumerate(parts) if len(m[1]) == 2)
    Y = x[r-1]
    if Y[0] <= A[0] or Y == T or any(A <= s < Y for s in x[1:]):
        return 'known'
    i = parts[r-1].start(2)-1
    t = T[-1]
    j = max((k for k in range(5) if x[k].endswith(T)),
            key=lambda k: z[parts[k].end():]) + 1
    assert x[j-1] != T and r >= 3
    if r == 3:
        assert U == T
        if j == 3:
            assert D < A
            if E == Y:
                witness(z, len(A)+1, D[-1])
                return '3-tie'
            witness(z, i, t, True)
            return '3-split'
        assert j == 4 and E < A
        if D >= Y:
            witness(z, i, t, True)
            return '3-split'
        assert D < A
        if t == max(z) or Y[-1] != max(z):
            witness(z, i, Y[-1])
            return '3-safe'
    elif r == 4:
        assert j == 4 and E < A
        if C == T:
            witness(z, i, t, True)
            return '4-split'
        assert U == T and C < E
    else:
        assert U == T and j == 3 and C < D < A
    w = reverse(z)
    assert w[4] == 'b' and w[5] == t and w[1:4].count('b') == 0
    hits = [k for k, ch in enumerate(w[6:-1], 6) if ch == 'b']
    a, b, c, d = hits
    assert a < b < b+1 < c < c+1 < d
    if w.endswith('bb'):
        finish(w)
        return str(r)+'-end'
    if b == a+1:
        assert w.index('bb') == a and w.count('bb') == 1
        nxt = test(w)
        if r == 3:
            assert t < max(z) and nxt in ('earlier', 'top', 'known')
        return str(r)+'-again'
    return str(r)+'-isolated'


def stress():
    rng = Random(25117535)
    for _ in range(45000):
        a = rng.choice(['cd', 'cde', 'cdef', 'cdefg'])
        d = a[-1]

        def low():
            return ''.join(rng.choices(a[:-1], k=rng.randint(1, 3)))

        t = d*rng.randint(1, 2) + rng.choice(['', '', low(), low()+d])
        b = rng.choice([4, 5, 5])
        x = [rng.choice([low(), low(), low()+d, low()+t, t]) for _ in range(b)]
        i, j = sorted(rng.sample(range(b-1), 2))
        x[i], x[j] = t, low()+t
        gaps = [1]*(b-1)
        for _ in range(6-b):
            gaps[rng.randrange(b-1)] += 1
        yield 'b'+x[0]+''.join('b'*n+s for n, s in zip(gaps, x[1:]))+'b'


def short():
    for k in (4, 5):
        for gaps in product((1, 2, 3), repeat=k-1):
            if sum(gaps) == 5:
                for x in product(('c', 'd', 'cd', 'cc', 'dc', 'dd'), repeat=k):
                    yield 'b'+x[0]+''.join('b'*n+s for n, s in zip(gaps, x[1:]))+'b'


def directed():
    rng = Random(317909)
    for _ in range(12000):
        # A cyclic extension of ce can outrank ecd... beyond the initial ec.
        a = rng.choice(['cce', 'ce', 'cde', 'cdee', 'cceed'])
        t = rng.choice(['e', 'ecd', 'ecc', 'ec', 'eccd', 'ecce'])
        y = rng.choice(['d', 'de', 'dcd', 'dde'])
        low = rng.choice(['c', 'cc', 'ccd', 'cccd', 'cce', 'ccce'])
        v = rng.choice(['cc', 'ccc', 'c']) + t
        r = rng.choice([3, 4, 5])
        if r == 3:
            x = [a, t, y, v, low]
        elif r == 4:
            x = [a, t, low, 'd'+t, rng.choice(['cc', 'ccd', 'cce', 'cdd'])]
        else:
            x = [a, t, v, low, y]
        yield ''.join(('bb' if i == r else 'b')+s for i, s in enumerate(x, 1)) + 'b'


def guards():
    # A cyclic continuation in A can take the last row.
    z = 'bcdebeccebbbdeccebcb'
    assert test(z) == '131-reverse' and not reverse(z).endswith('bb')
    # Both internal cuts at the triple can fail the old test.
    z = 'bdbgbbbegbcb'
    for i in (5, 6):
        w = S(B(cut(z, i)))
        assert not exposed(w) and w[1] > 'b' and w[-2] > 'b'
    assert test(z) == '131-reverse'
    # Tied periodic blocks change the follower.
    z = 'bccbebbdebcbdeb'
    assert test(z) == '3-tie' and cut(z, 5).split('a')[1][0] == 'c'
    # Dropping strict separation of initial high letters can produce bb.
    assert 'bb' in B('cdbdbbbcdbc')


def run(words):
    c = Counter()
    for z in words:
        try:
            k = test(z)
            if k not in ('earlier', 'top', 'known'):
                assert test(z.translate(str.maketrans('cdefg', 'fhnxz'))) == k
        except AssertionError:
            print('failed', z)
            raise
        c[k] += 1
    print(sum(c.values()), sorted(c.items()), flush=True)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Use Python with assertions enabled')
    guards()
    run(short())
    run(stress())
    run(directed())
