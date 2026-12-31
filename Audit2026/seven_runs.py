"""Explore the seven-minimum case after the sufficient tests in minimum-runs.md."""
from collections import Counter
from random import Random
import re
import sys
from runs_check import B, S, check, cut, exposed, finish, least, multi


def residual(z):
    if z.count('b') != 7 or B(z)[-1] != 'b' or B('a'+z)[-1] == 'b':
        return False
    if 'ab' not in cut(z, 2):
        return False
    if not any(z[i:] > z for i in range(1, len(z)) if z[i] == 'b'):
        return False
    return check(z) == 'outside' and multi(z) is None and least(z) is None


def sample():
    rng = Random(25117534)
    for _ in range(60000):
        a = rng.choice(['cd', 'cde', 'cdef'])
        d = a[-1]

        def low():
            return ''.join(rng.choices(a[:-1], k=rng.randint(1, 3)))

        t = d*rng.randint(1, 3) + rng.choice(['', '', low()])
        b = rng.choice([4, 5])
        blocks = [rng.choice([t, t, low()+t, low()]) for _ in range(b)]
        i, j = sorted(rng.sample(range(b-1), 2))
        blocks[i], blocks[j] = t, low()+t
        gaps = [1]*(b-1)
        for _ in range(6-b):
            gaps[rng.randrange(b-1)] += 1
        yield 'b'+blocks[0]+''.join('b'*x+y for x, y in zip(gaps, blocks[1:]))+'b'


def run():
    c, e = Counter(), {}
    for z in sample():
        if not residual(z):
            continue
        key = tuple(len(m[0]) for m in re.finditer('b+', z))
        targets = [S(B(cut(z, i))) for i in range(1, len(z)) if z[i-1:i+1] == 'bb']
        ok = [y for y in targets if exposed(y) or y.endswith('bb')]
        if ok:
            assert finish(ok[0]) <= 2
        k = key, bool(ok)
        c[k] += 1
        if k not in e or len(z) < len(e[k]):
            e[k] = z
    print('seeded trials', sum(c.values()))
    for k in sorted(c):
        print(k, c[k], e[k])


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Use Python with assertions enabled')
    run()
