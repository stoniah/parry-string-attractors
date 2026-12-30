"""Check both mark-scan failures and compare small block models with suffix peeling."""
from itertools import product
from random import Random

from probe_check import rows
from cut_index import CutIndex
from deque_index import DequeIndex


def periodic(s, q):
    return any(s[d:] == s[:-d] for d in range(1, q+1))


def marks(x, tau, threshold):
    # For 3 <= tau <= 5, use the level-one equal-letter runs.
    assert 3 <= tau <= 5
    n = len(x)
    cuts = [0]+[j for j in range(1, n) if x[j-1] != x[j]]+[n]
    out = {c-tau for c in cuts if tau <= c <= n-tau
           and not periodic(x[c-tau:c+tau], tau//3)}
    for p, q in zip(cuts, cuts[1:]):
        if q-p >= threshold:
            out.update(j for j in (p-1, q-2*tau+1) if 0 <= j <= n-2*tau)
    return out


def grid(x, t):
    """Literal implementation of pair sampling. Slow extensions by design."""
    b, n = t//3, len(x)
    found = set()
    if not b:
        return found
    for i in range(0, n-2*b+1, b):
        p, q = i, i+2*b
        for d in range(1, b+1):
            if x[p:q-d] != x[p+d:q]:
                continue
            while p and x[p-1] == x[p-1+d]:
                p -= 1
            while q < n and x[q] == x[q-d]:
                q += 1
            if q-p >= t:
                found.add((p, q, d))
            break
    return found


def brute(x, t):
    result = set()
    for p in range(len(x)):
        for q in range(p+t, len(x)+1):
            for d in range(1, t//3+1):
                if x[p:q-d] == x[p+d:q]:
                    if (not p or x[p-1] != x[p-1+d]) and (q == len(x) or x[q] != x[q-d]):
                        result.add((p, q, d))
                    break
    return result


def test_marks():
    # KK Prop. 9.7 p.65, upper endpoint n-2*tau-alpha <= 0.
    assert len('ab')-2*1 == 0 and not periodic('ab', 1//3)
    assert marks('bbbaaaaabbb', 4, 4) == {1, 2}
    assert not marks('bbbaaaaabbb', 4, 7)
    for t in (3, 4, 5):
        misses = 0
        for x in product('ab', repeat=3*t-1):
            need = not periodic(x, t//3)
            assert bool(marks(x, t, t)) == need
            misses += bool(marks(x, t, 2*t-1)) != need
        print('scale, cases, long-only failures', t, 2**(3*t-1), misses)
    gen = Random(231231)
    for _ in range(500):
        t = gen.randint(1, 18)
        pattern = ''.join(gen.choices('abc', k=gen.randint(1, 6)))
        x = 'b'*gen.randrange(10)+pattern*gen.randint(1, 10)+'c'*gen.randrange(10)
        assert grid(x, t) == brute(x, t)


def test_models():
    gen = Random(2219)
    words = [''.join(v) for n in range(1, 8) for v in product('01', repeat=n)]
    words += ['0bbbaaaaabbbcccc', 'bcac', 'aa'+'ab'*15+'aaa'+'ab'*15+'z',
              'z'*5+'cba'*18, '01'*31, '1'*48, '10'*18+'00']
    words += [''.join(gen.choices('0001123', k=gen.randint(8, 39))) for _ in range(45)]
    slots = 0
    for x in words:
        d = DequeIndex()
        for c in x[::-1]:
            d.appendleft(c)
        d.appendleft('!')
        d.append('~')
        for s in (x, ''.join(chr(ord(c)+7) for c in x)):
            if s != x:
                d = DequeIndex()
                for c in '!'+s+'~':
                    d.append(c)
            v = d.fragment(1, 1+len(s), False)
            u = CutIndex(s)
            r = rows(s)
            lf = sorted(range(len(s)), key=lambda j: r[j][2])
            for j, (key, src, bit) in enumerate(r):
                strict = sum(a < key for a, _, _ in r)
                assert v.access(j) == u.access(j) == bit
                assert v.row_rank(src) == u.row_rank(src) == strict
                assert u.source(j) == src and u.row_rank(src, False) == j
                assert v.psi(j) == u.psi(j) == lf[j]
                assert v.lf(lf[j]) == u.lf(lf[j]) == j
                slots += 1
    print('base words and total slots with recoding', len(words), slots)


if __name__ == '__main__':
    test_marks()
    test_models()
