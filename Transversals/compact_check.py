"""Independent literal checks of the compressed shortest-witness algorithm."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis_check import words
from Transversals.compact import _Index, shortest_cdawg
from Transversals.rare_check import graph


def literal(w):
    masks = [0]*len(set(w))
    for i, a in enumerate(w):
        masks[a] |= 1 << i
    for length in range(2, len(w)+1):
        intervals = defaultdict(list)
        for i in range(len(w)-length+1):
            intervals[w[i:i+length]].append(i)
        bad = []
        for starts in intervals.values():
            union = 0
            for i in starts:
                union |= ((1 << length)-1) << i
            residual = tuple(m & ~union for m in masks)
            if all(residual):
                bad.append((starts[0], len(starts), residual))
        if bad:
            return length, bad
    return None


def check(w, rng, thorough=False):
    edges, _ = graph(w, lengths=True)
    for row in edges:
        rng.shuffle(row)
    if thorough:
        index = _Index(edges)
        k = len(set(w))
        text = (k,)+w+(k+1,)
        assert index.n == len(text)
        assert tuple(index._char(i) for i in range(index.n)) == text
        for i in range(index.n):
            j = rng.randrange(i+1, index.n+1)
            freq, pos = index._slice(i, j)
            c = Counter(text[i:j])
            assert freq == [c[a] for a in range(k+2)]
            for a, p in enumerate(pos):
                assert (i <= p < j and text[p] == a) if freq[a] else p == -1
    proof = shortest_cdawg(edges)
    expected = literal(w)
    if expected is None:
        assert proof is None, (w, proof)
        return
    length, bad = expected
    assert proof is not None, w
    assert sorted(proof.shortest) == [(i, f) for i, f, _ in bad], (w, proof, bad)
    i, _, residual = bad[0]
    assert (proof.start, proof.stop) == (i, i+length)
    assert proof.choices == tuple(m.bit_count() for m in residual)
    assert len(proof.marks) == len(residual)
    assert all(m & (1 << p) for m, p in zip(residual, proof.marks))
    if len(w) <= 7:
        hits = 0
        t = w[i:i+length]
        for marks in product(*([j for j, b in enumerate(w) if a == b]
                                for a in range(len(residual)))):
            misses = all(all(p < j or j+length <= p for p in marks)
                         for j in range(len(w)-length+1) if w[j:j+length] == t)
            if misses:
                hits += 1
        count = 1
        for n in proof.choices:
            count *= n
        assert hits == count


def main(extended):
    rng = Random(7834)
    seen = 0
    for n in range(11 if extended else 8):
        for w in words(n):
            check(w, rng, n <= 7)
            seen += 1
    print(seen, 'words through length', n, flush=True)
    samples = 2000 if extended else 100
    for _ in range(samples):
        n = rng.randrange(2, 48)
        k = rng.randrange(1, n+1)
        w = list(range(k))+[rng.randrange(k) for _ in range(n-k)]
        rng.shuffle(w)
        check(tuple(w), rng, True)
    tested = 0
    for u in ((), (1,), (1, 1), (1, 2, 1)):
        marker = len(set(u))+1
        for h in range(1, 6):
            for j in range(h, h+4):
                def block(size):
                    return u+((0,)+u)*size
                w = block(h)+(marker,)+block(j)
                check(w, rng, True)
                check(w[::-1], rng, True)
                tested += 2
    print(samples, 'seeded words and', tested, 'chain examples, both orientations included')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
