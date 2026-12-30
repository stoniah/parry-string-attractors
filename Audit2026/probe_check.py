"""Independent finite-suffix peeling and literal periodic BBWT oracle."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys


def rows(word):
    # The last CFL factor is the smallest nonempty finite suffix.
    pieces, end = [], len(word)
    while end:
        left = min(range(end), key=lambda i: word[i:end])
        pieces.append((left, word[left:end]))
        end = left
    span = 2*max(len(f) for _, f in pieces)
    result = []
    for pos, f in pieces:
        for i in range(len(f)):
            t = f[i:]+f[:i]
            result.append(((t*(1+span//len(t)))[:span], pos+i, t[-1]))
    result.sort()
    assert all(x != y or a == b for (x, _, a), (y, _, b) in zip(result, result[1:]))
    return result


def runs(word):
    last = ''.join(c for _, _, c in rows(word))
    return 1+sum(a != b for a, b in zip(last, last[1:]))


# Only the systems under test import project code.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'BBWT'/'notes'))
from switch import encode
from probe_windows import encode_windows, any_hit


def check(matrix, vectors, stats, gen=None):
    k, h = len(matrix), len(matrix[0])
    a, b, w = encode(matrix), encode(matrix, True), encode_windows(matrix)
    assert len(set(r-l for l, r in w.windows)) == 1
    assert all(0 <= l < r <= len(w.text) < 2*(r-l) for l, r in w.windows)
    words = [list(e.text) for e in (a, b, w)]
    old = (0,)*h
    for v in vectors:
        for t, e in zip(words, (a, b, w)):
            for p, bit in e.changes(old, v):
                assert t[p] != bit
                t[p] = bit
        old = v
        d = [sum(x*y for x, y in zip(row, v)) for row in matrix]
        ans = [int(x > 0) for x in d]
        s = ''.join(words[0])
        r = rows(s)
        z = s.count('0')
        psi = sorted(range(len(s)), key=lambda j: r[j][2])
        for i, p in enumerate(a.starts):
            j = p+d[i]
            assert r[j][1] == a.queries[i] and sum(x < r[j][0] for x, _, _ in r) == j
            assert (r[p][1] != a.queries[i]) == ans[i] == (psi.index(p) < z)
            assert psi[z+a.before+i] == j
        state = ''.join(words[1])
        base = runs(state)

        def flip(pos, bit):
            assert words[1][pos] != bit
            words[1][pos] = bit

        masks = product((0, 1), repeat=k) if gen is None else [
            (1,)*k, tuple(gen.randrange(2) for _ in range(k))]
        for mask in masks:
            calls = []

            def read():
                cur = ''.join(words[1])
                calls.append(base if cur == state else runs(cur))
                return calls[-1]

            count = sum(x*y for x, y in zip(ans, mask))
            assert any_hit(b, mask, flip, read) == bool(count)
            assert calls == [base, base+2*count] and ''.join(words[1]) == state
            stats['subsets'] += 1
        t = ''.join(words[2])
        values = {interval: runs(t[slice(*interval)]) for interval in set(w.windows+w.suffixes)}
        for suffix in [False, True]:
            assert w.read(lambda l, r: values[l, r], suffix) == ans
        for wide, short in zip(w.suffixes, w.windows):
            assert values[wide] == values[short]
            assert runs(t[slice(*short)].rstrip('0'))+1 == values[wide]
        stats['adjacent differences per mode'] += k
        stats['vectors'] += 1
        stats['max length'] = max(stats['max length'], len(t), len(state))
    stats['matrices'] += 1


def mutations():
    # Minimum positive dimensions. The first two corruptions leave valid bit strings.
    b = encode([[1]], True)
    diffs = []
    for copies in [2, 1]:
        vals = []
        for j in [None, 0]:
            t = b.state([1], j)
            vals.append(runs(t[:len(t)-(2-copies)*9]))
        diffs.append(vals[1]-vals[0])
    assert diffs[0] == 2 and diffs[1] != 2
    w = encode_windows([[1]])
    t = w.text
    vals = [runs(t[l:r-1]) for l, r in w.windows]
    assert vals[1]-vals[0] != 0
    a = encode([[1]])
    s = a.state([1])
    z = a.text.count('0')
    v = rows(s)
    psi = sorted(range(len(s)), key=lambda j: v[j][2])
    assert psi[z+a.before] != a.starts[0]+1
    print('mutations, guard deltas, unpadded delta, stale Psi', diffs, vals[1]-vals[0],
          psi[z+a.before], a.starts[0]+1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    mutations()
    stats = Counter()
    for k, h in [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]:
        if not big and (k > 2 or h > 2):
            continue
        for bits in product((0, 1), repeat=k*h):
            check([bits[i*h:(i+1)*h] for i in range(k)], product((0, 1), repeat=h), stats)
    print('exhaustive', dict(stats), flush=True)
    stats, gen = Counter(), Random(3112)
    for i in range(24 if big else 3):
        k, h = gen.randint(2, 6), gen.randint(2, 5)
        matrix = [[gen.randrange(2) for _ in range(h)] for _ in range(k)]
        if i < 2:
            matrix = [[i]*h]*k
        check(matrix, [(1,)*h, (0,)*h, tuple(gen.randrange(2) for _ in range(h))], stats, gen)
    print('seed 3112', dict(stats))


if __name__ == '__main__':
    main()
