"""Literal substring rotations, sampled cells, and cross-gap tests."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'BBWT'/'notes'))
from algebra_grid import table, multiply
from algebra_runs import AlgebraIndex
from output_runs import SlidingIndex, OutputIndex
from substring_runs import RunIndex


def explicit(text, mode):
    if mode == 'sentinel':
        text += '\0'
    end = len(text)
    keys = []
    while end:
        i = min(range(end), key=lambda i: text[i:end]) if mode == 'bbwt' else 0
        f = text[i:end]
        for j in range(len(f)):
            t = f[j:]+f[:j]
            keys.append(((t*(1+2*len(text)//len(t)))[:2*len(text)], i+j, t[-1]))
        end = i
    return [None if c == '\0' else c for _, _, c in sorted(keys)]


def runs(chars):
    return int(bool(chars))+sum(a != b for a, b in zip(chars, chars[1:]))


def test_cells(gen, big):
    sums = Counter()
    for _ in range(500 if big else 60):
        d = 2**gen.randrange(1, 5)
        items = []
        for _ in range(gen.randrange(1, 5*d)):
            a = gen.randrange(d)
            b = gen.randrange(a+1, d+1)
            c = gen.randrange(d)
            which = gen.randrange(4)
            if which <= 2:
                a, b = 0, d
            if which >= 1:
                c = 0
            items.append((a, b, c, gen.randrange(4)))
        if gen.randrange(2):
            # Also exercise arbitrary mixed rectangles, without the chain promise.
            items.extend((gen.randrange(d), d, gen.randrange(d), 2) for _ in range(d))
            gen.shuffle(items)
        expected = [[runs([z for a, b, c, z in items if a <= i < b and j >= c])
                     for j in range(d)] for i in range(d)]
        assert table(items, d, sums) == expected
        # Force the matrix path and recursion on even very small cases.
        assert table(items, d, sums, threshold=0, cutoff=2) == expected
        sums['cells'] += d*d
    for d in (1, 2, 4, 8, 16, 32):
        a, b = [[[gen.randrange(-9, 10) for _ in range(d)] for _ in range(d)]
                for _ in range(2)]
        assert multiply(a, b, 1) == [[sum(x*y for x, y in zip(row, col))
                                      for col in zip(*b)] for row in a]
    print('sampled', dict(sums))


def inspect_grid(g, keys, counts):
    if g.left is None:
        return
    for i in range(len(g.events)//g.step+1):
        for j in range(len(g.sources)//g.step+1):
            values = [keys[g.lo+p][1] for p, (a, b, c) in enumerate(g.ordinals)
                      if a < g.step*i <= b and c < g.step*j]
            assert runs(values) == g.table[i][j]
            counts['grid samples'] += 1
    inspect_grid(g.left, keys, counts)
    inspect_grid(g.right, keys, counts)


def check(s, mode, pairs, counts, exhaustive=False):
    idx = AlgebraIndex(s, mode)
    counts.update(idx.stats)
    for level in idx.levels:
        for window in level:
            inspect_grid(window.grid, window.keys, counts)
    for l, r in pairs:
        view = idx.open(l, r)
        a = explicit(s[l:r], mode)
        n = len(a)
        assert [view.access(j) for j in range(n)] == a
        if exhaustive:
            ranges = [(i, j) for i in range(n+1) for j in range(i, n+1)]
        else:
            ranges = [(0, j) for j in range(n+1)]+[(j, n) for j in range(n)]
        for i, j in ranges:
            assert view.count(i, j) == runs(a[i:j]), (s, mode, l, r, i, j)
        starts = [0]+[j for j in range(1, n) if a[j] != a[j-1]]+[n]
        for j, (x, y) in enumerate(zip(starts, starts[1:])):
            assert view.run(j) == (x, y, a[x])
        counts['ranges'] += len(ranges)
        counts['runs'] += len(starts)-1
        counts['views'] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    gen = Random(126031)
    test_cells(gen, big)
    modes = ('bbwt', 'circular', 'sentinel')
    counts = Counter()
    for s, m in [('01', 7 if big else 4), ('012', 4 if big else 3)]:
        for n in range(1, m+1):
            for t in product(s, repeat=n):
                for mode in modes:
                    check(''.join(t), mode, [(i, j) for i in range(n)
                                             for j in range(i+1, n+1)], counts, True)
    print('exhaustive', dict(counts), flush=True)
    words = ['abacabadabacaba'*3, 'a'*37, 'ba'*25, 'a'*11+'b'*17+'aab'*7,
             'a'+'b'*14+'ca'+'b'*22, 'b'*17+'a'+'b'*19+'aaab']
    words += [''.join(gen.choices('0001123', k=gen.randrange(13, 61)))
              for _ in range(35 if big else 3)]
    counts = Counter()
    for s in words:
        pairs = [(0, len(s)), (1, len(s)-1)]
        for _ in range(18 if big else 3):
            i = gen.randrange(len(s))
            pairs.append((i, gen.randrange(i+1, len(s)+1)))
        for mode in modes:
            check(s, mode, pairs, counts)
    assert counts['splits'] and counts['matrix batches']
    print('structured and random', dict(counts))
    for cls, args in [(OutputIndex, ()), (SlidingIndex, (1,)), (RunIndex, ()), (AlgebraIndex, ())]:
        try:
            cls([None], *args, 'sentinel')
        except ValueError:
            continue
        raise AssertionError('sentinel collision')


if __name__ == '__main__':
    main()
