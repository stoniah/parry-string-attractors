"""Direct tests of run-product.md. No matrix product library is required."""
from argparse import ArgumentParser
from itertools import product as choices
from random import Random

from optimal_check import bbwt, runs
from run_product import ANCHOR, LEFT, Encoding, product
from substring_runs import batch
from substring_runs_check import cyclic
from transform import lyndon_factors


def expected(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def literal(w, limit=None):
    """Sort actual suffixes. Check that the bounded keys really distinguish them."""
    if limit is None:
        limit = len(w)
    keys = [w[i:i+limit] for i in range(len(w))]
    order = sorted(range(len(w)), key=keys.__getitem__)
    assert all(keys[i] < keys[j] for i, j in zip(order, order[1:]))
    return order, ''.join(w[i-1] for i in order)


def observations(enc, i, j, direct):
    l, r = enc.interval(i, j)
    w = enc.text[l:r]
    assert list(lyndon_factors(w)) == [w]
    order, y = literal(w)
    assert y.startswith('11')
    if direct:
        assert bbwt(w) == cyclic(w) == y
        assert cyclic(w+'$') == '1$'+y[1:]
    u, v = enc.band(i, j)
    assert enc.band(i, j, True) == (u+1, v+1)
    assert [z for z, p in enumerate(order) if w.startswith(ANCHOR, p)] == list(range(u, v))
    assert len(enc.prefixes) == 31
    widths = {}
    keep, remove = [], []
    for p in order:
        nxt = w.find(ANCHOR, p, p+len(LEFT)+3+len(ANCHOR)-1)
        if nxt < 0:
            keep.append(p)
        else:
            group = w[p:nxt+len(ANCHOR)]
            widths.setdefault(group, []).append(w[p-1])
            remove.append(p)
    assert len(remove) == (v-u)*(len(LEFT)+3)
    assert sorted(widths) == list(enc.prefixes)
    for prefix, (first, last, internal) in zip(enc.prefixes, enc.moving):
        actual = widths[prefix]
        assert (first, last) == (actual[0], actual[-1])
        if prefix != ANCHOR:
            assert internal == runs(actual)-1
    z = ''.join(w[p-1] for p in keep)
    offset = runs(y)-runs(z)-(runs(y[u:v])-1)
    assert enc.offset(i, j) == offset
    return (keep, z), runs(y[u:v]), runs(y), offset


def case(a, b, pairs, direct=False):
    enc = [Encoding(a, b, t) for t in (0, 1)]
    wanted = expected(a, b)
    answers = [[], []]
    for i, j in pairs:
        o = [observations(e, i, j, direct) for e in enc]
        assert o[0][0] == o[1][0]
        equal = sum(x == row[j] for x, row in zip(a[i], b))
        assert o[1][1]-o[0][1] == 2*equal-1
        assert abs(o[1][3]-o[0][3]) <= 93
        assert o[1][2]-o[0][2]-o[1][3]+o[0][3]+1 == 2*(
            len(b)-sum(a[i])-sum(row[j] for row in b)+2*wanted[i][j])
        for t in (0, 1):
            answers[t].append(o[t][2])
    if len(pairs) == len(a)**2:
        def oracle(text, queries):
            assert text == enc[0].text+enc[1].text
            assert len(queries) == 2*len(pairs)
            for t, e in enumerate(enc):
                for p, (i, j) in enumerate(pairs):
                    l, r = e.interval(i, j)
                    x, y = queries[t*len(pairs)+p]
                    assert text[x:y] == e.text[l:r]
            return answers[0]+answers[1]
        assert product(a, b, oracle) == wanted
    return len(pairs)


def matrix_pairs(k, h):
    for bits in choices(range(2), repeat=2*k*h):
        yield ([bits[i*h:(i+1)*h] for i in range(k)],
               [bits[k*h+i*k:k*h+(i+1)*k] for i in range(h)])


def amplified(a, b, copies, sign):
    # The entire text is sorted only through keys that are checked distinct.
    # Computing the true sorted order this way keeps the test oracle small.
    def noisy(text, queries):
        noise = (2*copies-94)//2
        for p, (l, r) in enumerate(queries):
            w = text[l:r]
            assert list(lyndon_factors(w)) == [w]
            _, y = literal(w, 256)
            yield runs(y)+noise*sign*(1 if p < len(queries)//2 else -1)
    assert product(a, b, noisy, copies=copies) == expected(a, b)


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    rng = Random(486257)
    total = direct = tests = 0
    for k, h in [(1, 2), (2, 2)]:
        for index, (a, b) in enumerate(matrix_pairs(k, h)):
            if not big and index >= 12:
                break
            literal_rotations = big or index < 3
            q = case(a, b, list(choices(range(k), repeat=2)), literal_rotations)
            tests += 1
            total += q
            direct += q*int(literal_rotations)
    print('exhaustive or capped pairs, entries, direct entries:', tests, total, direct)
    trials = 80 if big else 5
    extra = 0
    for p in range(trials):
        k, h = rng.randint(2, 7), rng.randint(2, 9)
        def bit():
            return p if p < 2 else rng.randrange(2)
        a = [[bit() for _ in range(h)] for _ in range(k)]
        b = [[bit() for _ in range(k)] for _ in range(h)]
        extra += case(a, b, list(choices(range(k), repeat=2)) if k <= 3 else
                      [(0, k-1), (k-1, 0), (rng.randrange(k), rng.randrange(k))])
    print('seeded pairs, entries:', trials, extra)
    count = 0
    for k, h in ([(1, 1), (2, 3), (3, 5), (4, 6)] if big else [(1, 1), (2, 2)]):
        a = [[rng.randrange(2) for _ in range(h)] for _ in range(k)]
        b = [[rng.randrange(2) for _ in range(k)] for _ in range(h)]
        for sign in (-1, 1):
            amplified(a, b, 64 if sign == -1 else 80, sign)
            count += k*k
    print('amplified entries with opposing noise:', count)
    a = [[1, 1, 0], [1, 0, 1]]
    b = [[0, 1], [0, 1], [1, 0]]
    for mode in ('bbwt', 'circular', 'sentinel'):
        assert product(a, b, lambda w, q: batch(w, q, mode)) == expected(a, b)
    print('end-to-end substring index checks: three conventions')


if __name__ == '__main__':
    main()
