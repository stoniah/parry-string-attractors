"""Independent replay for the two largest-row tests. Python 3.11+, no project imports."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
import sys


@lru_cache(maxsize=16384)
def B(w):
    # Repeated least suffix, then enough characters for two periods.
    rows = []
    n = 2 * len(w)
    while w:
        i = min(range(len(w)), key=lambda j: w[j:])
        w, u = w[:i], w[i:]
        for j in range(len(u)):
            r = u[j:] + u[:j]
            rows.append(((r * (1+n//len(r)))[:n], r[-1]))
    return ''.join(x for _, x in sorted(rows))


def factors(w):
    # First-to-last permutation. Output least cycle first.
    step = sorted(range(len(w)), key=w.__getitem__)
    used = set()
    for i in range(len(w)):
        if i not in used:
            f = ''
            j = i
            while j not in used:
                used.add(j)
                j = step[j]
                f += w[j]
            assert j == i
            yield f


def I(w):
    return ''.join(reversed(list(factors(w))))


def R(w):
    return w[-1:] + w[:-1]


def S(w):
    d, c = I(R(w)).split('a')
    return c+d


def J(z):
    x, *fs = factors(R(z))
    return x + ''.join(reversed(fs))


def exposed(z):
    return z[0] > 'b' or z[-1] > 'b'


def finish(z):
    if exposed(z):
        return 0
    if not z.startswith('bb'):
        assert z.endswith('bb')
        y = 'b' + B(z[1:-1]) + 'b'
        assert J(y) == z and y.startswith('bb')
        return 1 + finish(y)
    q = B(z[2:] + 'abb')
    w = q[1:] + q[0]
    assert S(w) == z and S(I(w))[0] == max(z)
    return 1


def lens(z):
    # A mixed T does not imply failure. Count both predecessors independently.
    blocks = z[1:-1].split('b')
    t = max(u[j:] for u in blocks for j in range(len(u)))
    pred = {u[-1-len(t)] if u != t else 'b' for u in blocks if u.endswith(t)}
    return blocks, t, pred


def bad(z):
    return B(z)[-1] == 'b' and B('a'+z)[-1] != 'b'


def check(z, counts):
    assert not exposed(z) and max(z) > 'b'
    blocks, t, pred = lens(z)
    a, f = B(z), B('a'+z)
    assert a[-1] in pred and f[-1] in pred
    h = len(z)-z.count('b')
    bound = 2 if h % 2 == 0 else 4
    if z.startswith('bb') or z.endswith('bb'):
        assert finish(z) <= 2
        counts['double'] += 1
        return
    if len(blocks) <= 2:
        assert not bad(z)
    if len(blocks) == 3:
        u, v, w = blocks
        form = u == t and v != t and v.endswith(t) and v < w
        assert form == bad(z), (z, t, form)
    if a[-1] != 'b':
        w = a+'a'
        assert S(w) == z and S(B(w)) == J(B(a)) and exposed(S(B(w)))
    if f[-1] == 'b':
        assert S('a'+z) == J(z)
        q = R(f)
        fs = list(factors(q))
        assert q[:2] == 'bb' and q[2] > 'b' and q[3] != 'b'
        assert 'b' not in fs
        assert len(fs) % 2 == h % 2
        y = S(f)
        if len(fs) == 1:
            assert y.endswith('bb')
        else:
            assert y[-1] > 'b'
        assert 2 + finish(y) <= bound
        counts['single' if len(fs) == 1 else 'multiple'] += 1
    elif a[-1] != 'b':
        counts['empty'] += 1
    else:
        assert 'b' in pred and len(pred) >= 2
        counts['residual'] += 1
        if len(blocks) == 3:
            if z.count(max(z)) <= 2:
                assert max(z) not in blocks[-1]
            if z[-2] < max(z):
                y = J(z)
                assert y[1] < max(z)
                assert y.startswith('bb') or y.endswith('bb') or not bad(y)
                check(y, Counter())


def negative():
    # Plausible incorrect strengthenings.
    assert bad('bdbcdbdb')  # the two tests are not exhaustive
    assert len(lens('bcdbdb')[2]) == 2 and not bad('bcdbdb')
    assert S(B('abcbccb')) == 'bcccbb'  # not always exposed
    assert S(B('abcb')) == 'cbb' and len(list(factors(R(B('abcb'))))) == 1
    assert S(B('abcbcdb')) == 'bdbccb'  # check final b of B(pz)
    v = 'edbcccedbe'
    assert B(v) == 'edbccedbce'
    assert bad('b'+v+'b') and bad('b'+B(v)+'b')
    z = 'bcbbbdccb'
    a = B('a'+z)
    w = a[1:]+a[:1]
    assert a[-1] == 'b' and S(B(w)) == 'bccdbbbcb'  # wrong marked word


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    print(sys.version.split()[0])
    negative()
    for alphabet, length in [('bcd', 12), ('bcde', 10)]:
        counts = Counter()
        for n in range(1, length-1):
            for v in map(''.join, product(alphabet, repeat=n)):
                if max(v) != 'b':
                    check('b'+v+'b', counts)
        assert counts.total() == sum(len(alphabet)**n-1 for n in range(1, length-1))
        print(alphabet, length, counts.total(), counts, flush=True)
    rng = Random(25117531)
    counts = Counter()
    for _ in range(500):
        a = 'bcdefghijklmnop'[:rng.randint(2, 15)]
        v = ''.join(rng.choices(a, k=rng.randint(9, 62)))
        z = 'b'+v+'b' if max(v) > 'b' else 'bc'+v[1:]+'b'
        check(z, counts)
        w = ''.join(chr(ord('b')+5*(ord(x)-ord('b'))) for x in z)
        assert bad(z) == bad(w) and S(B('a'+w)) == ''.join(
            chr(ord('b')+5*(ord(x)-ord('b'))) for x in S(B('a'+z)))
    print('random', counts.total(), counts)
