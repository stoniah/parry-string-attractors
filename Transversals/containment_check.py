"""Direct matrix and independent link checks for edge-word containment."""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis_check import words, oracle
from Transversals.compact_demo import padded
from Transversals.containment import OccurrenceIndex
from Transversals.rare_check import graph


def check(w, rng, full):
    edges, links = graph(w, lengths=True)
    for row in edges:
        rng.shuffle(row)
    index = OccurrenceIndex(edges)
    assert index.links == [link and link[0] for link in links]
    failures = sorted((t.start, t.stop, t.copies) for t in index.failures())
    assert failures == [(*g[0], len(g)) for g in oracle(w, False)], w
    weights = [rng.randrange(-5, 6) for _ in index.words]
    y = index.apply(weights)
    z = index.apply(weights, transpose=True)
    assert index.apply(y, inverse=True) == weights
    assert index.apply(z, inverse=True, transpose=True) == weights
    if not full:
        return
    k = len(set(w))
    text = (k,)+w+(k+1,)
    factors = [text[t.start+1:t.stop+1] for t in index.words]
    assert len(set(factors)) == len(factors)
    def copies(t, p):
        return sum(t[i:i+len(p)] == p for i in range(len(t)-len(p)+1))
    for p, t in zip(factors, index.words):
        assert copies(text, p) == t.copies
        assert p and not any(text[j:j+len(p)] == p for j in range(t.start+1))
    matrix = [[copies(a, b) for b in factors] for a in factors]
    for rows, got in [(matrix, y), (zip(*matrix), z)]:
        assert got == [sum(a*b for a, b in zip(row, weights)) for row in rows]
    chosen = [i for i, t in enumerate(weights) if t > 0]
    assert index.minimal(chosen) == [i for i in chosen if sum(matrix[i][j] for j in chosen) == 1]


def main(extended):
    rng = Random(3781)
    count = 0
    for n in range(11 if extended else 8):
        for w in words(n):
            check(w, rng, n <= 8)
            count += 1
    print(count, 'words with link, containment and inversion checks', flush=True)
    for w in ((0,), (0, 0, 0, 1, 0, 0, 0, 0), (0, 1, 2, 0, 1, 3, 1, 2)):
        base = OccurrenceIndex(graph(w, lengths=True)[0]).failures()
        h = 60
        index = OccurrenceIndex(padded(w, h))
        assert sorted((t.start, t.stop, t.copies) for t in index.failures()) == sorted(
            (((t.start+1) << h)-1, t.stop << h, t.copies) for t in base)
        x = [rng.randrange(-100, 101) for _ in index.words]
        for mode in (False, True):
            assert index.apply(index.apply(x, transpose=mode), inverse=True, transpose=mode) == x
    print('depth-60 checks passed')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
