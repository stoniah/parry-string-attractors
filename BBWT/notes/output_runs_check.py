"""Independent expansion, gap, grid and moving-window tests."""
from argparse import ArgumentParser
from bisect import bisect_left
from itertools import chain, groupby, product
from random import Random

from optimal_check import words, reference, runs
from output_runs import Grid, OutputIndex, OutputWindow, PathWindow, RunView, SlidingIndex
from run_product import Encoding
from substring_runs_check import cyclic


def literal(w, mode):
    if mode == 'bbwt':
        return list(reference(w))
    # Inputs to this oracle are above the chosen sentinel.
    return [None if c == '\0' else c for c in cyclic(w+('\0' if mode == 'sentinel' else ''))]


def groups(y):
    start = 0
    for letter, group in groupby(y):
        end = start+len(list(group))
        yield start, end, letter
        start = end


def check(view, y, all_ranges=True):
    assert [view.access(i) for i in range(view.n)] == y
    assert view.count() == runs(y)
    assert [view.prefix(i) for i in range(len(y)+1)] == [
        runs(y[:i]) for i in range(len(y)+1)]
    for i, block in enumerate(groups(y)):
        assert view.run(i) == block
    total = 0
    if all_ranges:
        for i in range(len(y)+1):
            for j in range(i, len(y)+1):
                assert view.count(i, j) == runs(y[i:j])
                total += 1
    return total


def gap_cases(maximum):
    # All pairs of independently marked binary words with the same survivors.
    bucket = {}
    for n in range(maximum+1):
        for bits in product('ab', repeat=n):
            for mask in range(1 << n):
                word, edges = [], []
                for i, c in enumerate(bits):
                    if mask >> i & 1:
                        edges.append((len(word), c))
                    else:
                        word.append(c)
                bucket.setdefault(''.join(word), []).append((bits, edges))
    tested = 0
    for z, cases in bucket.items():
        for x, before in cases:
            for y, after in cases:
                view = RunView(lambda k: runs(x[:k]), x.__getitem__, len(z), before, after)
                assert [view.access(i) for i in range(len(y))] == list(y)
                for k in range(len(y)+1):
                    assert view.prefix(k) == runs(y[:k])
                tested += 1
    return tested


def random_grids(rng, trials):
    # Arbitrary lifetimes, simultaneous births and deaths, repeated thresholds.
    total = 0
    for _ in range(trials):
        n = rng.randint(13, 420)
        keys = [(0, rng.choice('abcc')) for _ in range(n)]
        records = []
        for j in range(n):
            a = rng.randrange(7)
            records.append((a, rng.randint(a+1, 8), rng.randrange(6)))
        grid = Grid(keys, records, 0, n)
        for t, r in product(range(8), range(7)):
            active = [j for j, (a, b, i) in enumerate(records) if a <= t < b and i < r]

            class Oracle:
                def select(self, k):
                    assert 0 <= k < len(active)
                    return active[k]

                def lower(self, j):
                    return bisect_left(active, j)

            for k in (0, len(active), rng.randint(0, len(active))):
                assert grid.count(keys, Oracle(), t, r, k) == runs(
                    [keys[p][1] for p in active[:k]])
                total += 1
    return total


def exercise(text, l, r, mode, obj, rng):
    expected = literal(text[l:r], mode)
    view = obj.open(l, r)
    assert [view.access(i) for i in range(view.n)] == expected
    assert view.count() == runs(expected)
    for _ in range(3):
        a = rng.randint(0, view.n)
        b = rng.randint(a, view.n)
        assert view.count(a, b) == runs(expected[a:b])
    target = list(groups(expected))
    i = rng.randrange(len(target))
    assert view.run(i) == target[i]


def stress(rng, big, modes):
    total = 0
    cases = ['abbb', 'aba', 'bba', 'abbabb', 'banana', 'mississippi', 'aabaabbab']
    for n in ([13, 41, 101] if big else [6]):
        cases.extend(['ab'*n+'ac', 'aaab'*n+'a', 'c'*n+'a'*n+'b'*n, 'a'*n,
                      ''.join(chr(1000+j) for j in reversed(range(n)))])
    for _ in range(45 if big else 3):
        v = ''.join(rng.choices('abcdef'[:rng.randint(2, 6)], k=rng.randint(2, 21)))
        w = list(v*rng.randint(1, 6))
        for _ in range(rng.randrange(len(w))):
            w[rng.randrange(len(w))] = rng.choice('abc')
        cases.append(''.join(w))
    for w in cases:
        n = len(w)
        width = rng.randint(1, n)
        ends = []
        for i in range(n):
            ends.append(max(i+1, ends[-1] if ends else 0, min(n, i+rng.randint(1, width))))
        for mode in modes:
            path = PathWindow(w, ends, mode)
            slide = SlidingIndex(w, width, mode)
            arbitrary = OutputIndex(w, mode)
            depth = rng.choice([1, 2, n+1])
            extreme = OutputWindow(w, mode, depth)
            for _ in range(10 if big else 3):
                l = rng.randrange(n)
                for obj, upper in [(path, ends[l]), (slide, min(l+width, n)),
                                   (arbitrary, n), (extreme, n)]:
                    r = upper if rng.randrange(2) else rng.randint(l+1, upper)
                    exercise(w, l, r, mode, obj, rng)
                    total += 1
            for obj in [arbitrary, extreme]:
                exercise(w, 0, n, mode, obj, rng)
                total += 1
    return total


def matrix(modes):
    a = [[1, 1, 0], [1, 0, 1]]
    b = [[0, 1], [0, 1], [1, 0]]
    enc = [Encoding(a, b, t) for t in (0, 1)]
    for mode in modes:
        xs = [OutputWindow(e.text, mode) for e in enc]
        for i, j in product(range(2), repeat=2):
            c = [x.open(*e.interval(i, j)).count(*e.band(i, j, mode == 'sentinel'))
                 for x, e in zip(xs, enc)]
            assert c[1]-c[0]+1 == 2*sum(u == v[j] for u, v in zip(a[i], b))


def faults():
    x = OutputIndex('aa')
    v = x.open(0, 2)
    for f in [lambda: x.open(0, 0), lambda: v.count(-1, 2), lambda: v.count(2, 1),
              lambda: v.run(1), lambda: v.run(-1), lambda: v.access(2),
              lambda: SlidingIndex('aaa', 0), lambda: SlidingIndex('abc', 1).open(0, 2),
              lambda: PathWindow('abc', [3, 2, 3]), lambda: PathWindow('a', [])]:
        try:
            f()
        except (IndexError, ValueError):
            continue
        raise AssertionError('invalid argument accepted')


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    modes = ('bbwt', 'circular', 'sentinel')
    rng = Random(839697)
    faults()
    print('gap pairs:', gap_cases(5 if big else 3))
    print('arbitrary grid prefixes:', random_grids(rng, 120 if big else 10))
    inputs = views = ranges = 0
    for w in chain(words(2, 7 if big else 4), words(3, 4 if big else 3)):
        for mode in modes:
            idx = OutputIndex(w, mode)
            slide = SlidingIndex(w, len(w), mode)
            for l in range(len(w)):
                for r in range(l+1, len(w)+1):
                    y = literal(w[l:r], mode)
                    ranges += check(idx.open(l, r), y)
                    check(slide.open(l, r), y)
                    views += 1
        inputs += 1
    print('words, transformed intervals, output ranges per index:', inputs, views, ranges)
    print('structured and seeded views:', stress(rng, big, modes))
    matrix(modes)
    print('matrix-product output bands verified for all three modes')


if __name__ == '__main__':
    main()
