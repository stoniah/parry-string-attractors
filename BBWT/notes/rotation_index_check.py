"""Independent finite tests for the substring BBWT index and the rotation sweep."""
from argparse import ArgumentParser
from bisect import bisect_left
from random import Random

from optimal_check import words, explicit, bbwt, reference, challenges
from rotation_index import TextIndex, profile, optimal, lifetimes
from transform import lyndon_factors


def periodic(text, i, l, r):
    p = text[i:r]+text[l:i]
    return (p*(2*len(text)//len(p)+1))[:2*len(text)]


def check_view(x, l, r, rng=None):
    text = x.idx.text
    w = text[l:r]
    n = len(w)
    view = x.fragment(l, r)
    factors = list(lyndon_factors(w))
    # Check that a clipped suffix produces the right factor powers.
    assert [text[i:j] for (i, j), m in reversed(view.tail) for _ in range(m)] == list(
        lyndon_factors(text[view.x:r]))
    rows, letters = [], []
    a = l
    for f in factors:
        b = a+len(f)
        rows.extend(periodic(text, i, a, b) for i in range(a, b))
        letters.extend(f[-1:]+f[:-1])
        a = b
    ordered = sorted(rows)
    truth = ''.join(c for _, c in sorted(zip(rows, letters)))
    assert truth == reference(w) == bbwt(w)
    sample = range(n) if rng is None else [rng.randrange(n)]
    for j in sample:
        assert view.row_rank(l+j) == bisect_left(ordered, rows[j]), (text, l, r, j)
        q = view.key_at(j)
        assert periodic(text, *q) == ordered[j], (text, l, r, j, q)
        assert view.access(j) == truth[j]
        assert view.select(truth[j], truth[:j].count(truth[j])) == j
    if rng is None:
        for c in sorted(set(text+'?')):
            for j in range(n+1):
                assert view.rank(c, j) == truth[:j].count(c)
    else:
        z = rng.randrange(n+1)
        for c in (w[rng.randrange(n)], '?'):
            assert view.rank(c, z) == truth[:z].count(c)
        # Compare with an external key, which can fall in a strict gap.
        a = rng.randrange(len(text))
        b = rng.randrange(a+1, len(text)+1)
        q = (rng.randrange(a, b), a, b)
        assert view.less(q) == bisect_left(ordered, periodic(text, *q))


def all_views(extended):
    texts = views = rows = 0
    for sigma, limit in ([(2, 6), (3, 4)] if extended else [(2, 3)]):
        for w in words(sigma, limit):
            x = TextIndex(w)
            texts += 1
            for l in range(len(w)):
                for r in range(l+1, len(w)+1):
                    check_view(x, l, r)
                    views += 1
                    rows += r-l
    print('exhaustive inputs, views, rows', texts, views, rows, flush=True)


def check_structure(w):
    x = TextIndex(w)
    life = list(lifetimes(x.idx))
    charges = [0]*len(w)
    for b, e, l, r in life:
        for t in range(max(b, e-(r-l)), e):
            charges[t] += 1
    assert sum(charges) == x.cost
    assert all(cnt <= (len(w)-t+1).bit_length()-1 for t, cnt in enumerate(charges))
    for t in range(len(w)):
        factors = list(lyndon_factors(w[t:]))
        actual = [w[l:r] for b, e, l, r in life if b <= t < e]
        assert actual == factors, (w, t)
    return x


def profiles(extended):
    count = shifts = 0
    limits = [(2, 10), (3, 7), (4, 5)] if extended else [(2, 6), (3, 3)]
    for sigma, limit in limits:
        for w in words(sigma, limit):
            expected = explicit(w, reference)
            assert profile(w) == expected, w
            if len(w) <= 6:
                assert profile(w, budget=100, depth=1) == expected
            count += 1
            shifts += len(w)
        print('profiles cumulative', count, shifts, flush=True)


def large(extended):
    rng = Random(19747)
    tests = list(challenges()) if extended else ['banana', 'aaabaabaaabaabb', 'abcabcabcd']
    for _ in range(150 if extended else 8):
        n = rng.randint(8, 90 if extended else 22)
        p = ''.join(rng.choices('azbc'[:rng.randint(1, 4)], k=rng.randint(1, n)))
        text = list((p*n)[:n])
        text[rng.randrange(n)] = 'd'
        tests.append(''.join(text))
    for w in tests:
        x = check_structure(w)
        assert profile(w) == explicit(w, bbwt)
        for _ in range(5 if extended else 1):
            a = rng.randrange(len(w))
            b = rng.randint(a+1, len(w))
            check_view(x, a, b, rng)
    print('structured and seeded words', len(tests), flush=True)


def families(height):
    """Three logarithmic bounds. The second test uses one extra filler rank."""
    for h in range(1, height+1):
        m = 1 << h
        balanced = ''.join(chr(97+h-(i & -i).bit_length()) for i in range(1, m))
        idx = TextIndex(balanced)
        assert idx.cost == h*(m//2)
        spine = [chr(97+h)]*(2*m-2)
        for j in range(1, h+1):
            spine[(1 << j)-2] = chr(97+h-j)
        spine = ''.join(spine)
        idx = TextIndex(spine)
        assert len(idx.deferred[0]) == h
        zimin = ''.join(chr(96+(i & -i).bit_length()) for i in range(1, m+1))
        v = TextIndex(zimin).fragment(0, m-1)
        assert v.tail == [(((m-1)-(2*(1 << k)-1), (m-1)-((1 << k)-1)), 1)
                          for k in range(h)]
    print('three families through height', height, flush=True)


def costs(limit):
    """Compare lifetimes, neighboring suffix ranks and optimal binary splits."""
    def witness(n, depth=0):
        if not n:
            return ''
        a = (n-1)//2
        return witness(a, depth+1)+chr(97+depth)+witness(n-1-a, depth+1)

    score = 0
    for n in range(1, limit+1):
        score += n.bit_count()
        assert TextIndex(witness(n)).cost == score
    tested = 0
    for w in words(2, 10 if limit > 32 else 6):
        x = TextIndex(w)
        n = len(w)
        q = [w[i:] for i in range(n)]
        for b, e, i, r in lifetimes(x.idx):
            assert b == 1+max((j for j in range(i) if q[j] < q[i]), default=-1)
            assert r == min((j for j in range(i+1, n) if q[j] < q[i]), default=n)
        assert x.cost <= sum(i.bit_count() for i in range(1, n+1))
        tested += 1
    print('balanced lengths, binary words', limit, tested, flush=True)


def main(extended):
    assert profile('') == [] and optimal('') == (0, 0)
    assert optimal('aaabaabaaabaabb') == (14, 3)
    v = TextIndex('caabab').fragment(1, 5)
    for f, args in [(v.access, (-1,)), (v.rank, ('a', 5)), (v.select, ('z', 0))]:
        try:
            f(*args)
        except IndexError:
            continue
        raise AssertionError('missing bounds check')
    costs(256 if extended else 16)
    families(11 if extended else 5)
    profiles(extended)
    all_views(extended)
    large(extended)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p = ArgumentParser()
    p.add_argument('--extended', action='store_true')
    main(p.parse_args().extended)
