"""Independent oracle for block and suffix-order reductions. Use Python 3.11+."""
from collections import Counter
from itertools import product
from random import Random
import sys


def rows(w):
    # Duval. Each entry is (periodic key, predecessor, remaining length).
    n = len(w)
    i = 0
    out = []
    while i < n:
        k, j = i, i+1
        while j < n and w[k] <= w[j]:
            k = i if w[k] < w[j] else k+1
            j += 1
        r = j-k
        while i <= k:
            a = w[i:i+r]
            for t in range(r):
                u = a[t:]+a[:t]
                out.append(((u*(2*n//r+1))[:2*n], u[-1], r-t))
            i += r
    return out


def column(rs):
    return ''.join(x[1] for x in sorted(rs, key=lambda x: x[0]))


def B(w):
    return column(rows(w))


def inverse(w):
    # Direct LF, reading cycles backwards.
    c = Counter(w)
    pos = {x: sum(c[y] for y in c if y < x) for x in c}
    lf = []
    for x in w:
        lf.append(pos[x])
        pos[x] += 1
    seen = set()
    for i in range(len(w)):
        if i not in seen:
            j, a = i, ''
            while j not in seen:
                seen.add(j)
                a = w[j]+a
                j = lf[j]
            assert j == i
            yield a


def I(w):
    return ''.join(reversed(list(inverse(w))))


def J(z):
    x, *fs = inverse(z[-1]+z[:-1])
    return x+''.join(reversed(fs))


def S(w):
    d, c = I(w[-1]+w[:-1]).split('a')
    return c+d


def cut(z, i):
    q = B(z[i:]+'a'+z[:i])
    return q[1:]+q[0]


def check_order(w, rs):
    count = 0
    for i, (a, x, _) in enumerate(rs):
        for j in range(i+1, len(w)):
            b, y, t = rs[j]
            if a < b:
                assert a[:t] < b[:t] and w[i:] < w[j:], (w, i, j)
                count += 1
            elif a == b:
                assert x == y
    return count


def exposed(z):
    return z[0] > 'b' or z[-1] > 'b'


def finish(z):
    if exposed(z):
        return 0
    if not z.startswith('bb'):
        assert z.endswith('bb')
        q = 'b'+B(z[1:-1])+'b'
        assert q.startswith('bb') and J(q) == z
        return 1+finish(q)
    w = cut(z, 2)
    assert S(w) == z and exposed(S(I(w)))
    return 1


def check(z, counts, examples):
    rs = rows(z)
    a, f = column(rs), B('a'+z)
    k, n = z.count('b'), len(z)
    h = n-k
    assert h and not exposed(z)
    top = max(z[i:] for i in range(n) if z[i] == 'b') == z
    assert top == (f.index('a') == k)
    blocks = [u for u in z.split('b') if u]
    assert len(blocks) <= min(h, k-1)
    if z.startswith('bb') or z.endswith('bb'):
        assert finish(z) <= 2
        counts['double'] += 1
        return
    local = all(z[i-1] != 'b' for i in range(1, n-1)
                if z[i] == 'b' and z[i+1] >= z[1])
    w = cut(z, 2)
    assert S(w) == z and w[-1] == z[1]
    follower = w[w.index('a')+1]
    if not top and local:
        assert follower > 'b'
    if top:
        assert S('a'+z) == J(z) and S(f)[0] > 'b'
    if follower > 'b':
        y = B(w)
        if y[-1] == 'a':
            assert S(y) == I(y[:-1]) and S(y)[-1] == z[1]
            examples.setdefault('wrap', z)
        else:
            assert S(y)[0] > 'b'
    if a[-1] != 'b':
        assert S(a+'a') == z and exposed(S(B(a+'a')))
    elif f[-1] == 'b':
        assert S('a'+z) == J(z)
        assert 2+finish(S(f)) <= (2 if h%2 == 0 else 4)
    else:
        # All tied unmarked winners must precede the marked winner.
        largest = max(r[0] for r in rs)
        j = max(range(n), key=lambda i: z[i:])
        assert z[j-1] > 'b' and 'b' in z[j:-1]
        assert all(i < j for i, r in enumerate(rs) if r[0] == largest)
        assert len(blocks) > 3 or top
        examples.setdefault('marked rescue' if top else 'not top', z)
    key = ('top' if top else 'cut' if follower > 'b' else
           'empty' if a[-1] != 'b' else 'marked' if f[-1] == 'b' else 'outside')
    if key == 'outside':
        assert k >= 6 and len(blocks) >= 4 and not local
        examples.setdefault('outside', z)
    counts[key] += 1


def mutations():
    assert rows('bb')[0][0] == rows('bb')[1][0] and 'bb' > 'b'
    # Converse of suffixOrder fails even for distinct periodic rows.
    w = 'cbcc'
    assert rows(w)[0][0] > rows(w)[2][0] and w < w[2:]
    w = cut('bcbcb', 2)
    assert B(w)[-1] == 'a' and S(B(w))[-1] == 'c'
    assert B('bdbcdbdb')[-1] == 'b' and B('abdbcdbdb')[-1] > 'b'
    assert S(B('abdbcdbdb'))[0] > 'b'
    for z in ('bdbbdbccdbcdb', 'bebbebcebdb'):
        ex = {}
        check(z, Counter(), ex)
        assert ex['outside'] == z
        if z == 'bdbbdbccdbcdb':
            assert all(cut(z, j).split('a')[1].startswith('b')
                       for j in range(1, len(z)) if z[j-1] > 'b')
        i = z.index('bb')+1
        assert exposed(S(B(cut(z,i))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    print(sys.version.split()[0])
    mutations()
    for a, lim in [('bcd', 12), ('bcde', 10)]:
        counts, examples = Counter(), {}
        strict = 0
        for n in range(1, lim-1):
            for v in map(''.join, product(a, repeat=n)):
                strict += check_order(v, rows(v))
                if max(v) != 'b':
                    check('b'+v+'b', counts, examples)
        print(a, lim, strict, counts.total(), counts, examples, flush=True)
    rng = Random(25117531)
    counts, examples = Counter(), {}
    for trial in range(1200):
        a = 'cdefghijklmnop'[:rng.randint(1,14)]
        blocks = [''.join(rng.choices(a, k=rng.randint(1,8)))
                  for _ in range(rng.randint(1,3 if trial%3 == 0 else 9))]
        z = 'b'+blocks[0]+''.join('b'*(1 if trial%3 == 1 else rng.randint(1,6))+t
                                  for t in blocks[1:])+'b'
        check_order(z, rows(z))
        check(z, counts, examples)
        f = lambda s: ''.join(chr(ord('b')+3*(ord(t)-ord('b'))) for t in s)
        assert B(f(z)) == f(B(z)) and S(B('a'+f(z))) == f(S(B('a'+z)))
    print('random', counts, examples)
