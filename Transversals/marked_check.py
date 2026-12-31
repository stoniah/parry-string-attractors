"""Compare every subset of marks with literal enumeration on small words."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis_check import words
from Transversals.marked import MarkIndex
from Transversals.centroid import BalancedMarks
from Transversals.rare_check import graph


def check(w, rng, masks, builder=MarkIndex):
    edges, _ = graph(w, lengths=True)
    for row in edges:
        rng.shuffle(row)
    index = builder(edges)
    counts, cover = defaultdict(int), defaultdict(int)
    by_length = []
    for length in range(1, len(w)+1):
        for i in range(len(w)+1-length):
            t = w[i:i+length]
            if t not in counts:
                by_length.append((t, i))
            counts[t] += 1
            cover[t] |= ((1 << length)-1) << i
    for mask in masks:
        marks = [i for i in range(len(w)) if mask & (1 << i)]
        rng.shuffle(marks)
        expected = next(((i, i+len(t), counts[t]) for t, i in by_length
                         if not cover[t] & mask), None)
        got = index.shortest(marks)
        assert got == expected, (w, marks, got, expected)
    return len(masks)


def main(extended, builder=MarkIndex):
    rng = Random(48642)
    total = 0
    for n in range(9 if extended else 7):
        for w in words(n):
            total += check(w, rng, range(1 << n), builder)
    print(total, 'marked words through length', n, flush=True)
    count = 600 if extended else 60
    for _ in range(count):
        n = rng.randrange(2, 55)
        k = rng.randrange(1, n+1)
        w = list(range(k))+[rng.randrange(k) for _ in range(n-k)]
        rng.shuffle(w)
        check(tuple(w), rng, [rng.randrange(1 << n) for _ in range(15)], builder)
    for w in ((0,)*125, tuple(range(125)), (1, 0)*60,
              (0, 1, 0, 2, 0, 1, 0, 3)*12):
        check(w, rng, [rng.randrange(1 << len(w)) for _ in range(40)], builder)
    print(count, 'seeded words and four structured examples passed')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--centroid', action='store_true')
    args = parser.parse_args()
    main(args.extended, BalancedMarks if args.centroid else MarkIndex)
