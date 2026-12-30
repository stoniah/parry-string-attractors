"""Compressed examples using identical Zimin padding in every gap."""
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis_check import words
from Transversals.compact import shortest_cdawg
from Transversals.marked import MarkIndex
from Transversals.rare_check import graph


def padded(word, h):
    """Build the graph directly from a nonempty base word and padding depth."""
    k = len(set(word))
    base, _ = graph(word, lengths=True)
    sink = len(base)-1
    scale = 1 << h
    result = [[] for _ in range(h+len(base))]
    for i in range(h+1):
        for j in range(i, h):
            result[i].append((j, j+1, 1 << j))
    for u, row in enumerate(base):
        for a, v, length in row:
            if a == k:
                result[0].append((k+h, h+sink, (len(word)+1)*scale+1))
                continue
            terminal = int(v == sink)
            width = (length-terminal)*scale+terminal
            for i in (range(h+1) if u == 0 else [u+h]):
                result[i].append((a+h, v+h, width))
    return result


def compare():
    for n in range(1, 6):
        for w in words(n):
            z = ()
            for h in range(1, 4):
                z = z+(h-1,)+z
                text = z+sum(((a+h,)+z for a in w), ())
                direct, _ = graph(text, lengths=True)
                # Compare rooted deterministic graphs independently of numbering.
                def signature(edges):
                    sig = [None]*len(edges)
                    for v in reversed(range(len(edges))):
                        sig[v] = tuple(sorted((a, width, sig[t]) for a, t, width in edges[v]))
                    return sig[0]
                assert signature(direct) == signature(padded(w, h))


def demo(h):
    for w in ((0, 0, 0, 1, 0, 0, 0, 0), (0, 1, 2, 0, 1, 3, 1, 2), (0, 1, 0)):
        small = shortest_cdawg(graph(w, lengths=True)[0])
        edges = padded(w, h)
        proof = shortest_cdawg(edges)
        scale = 1 << h
        n = (len(w)+1)*scale-1
        query = MarkIndex(edges)
        assert query.n == n
        if small:
            length = (small.stop-small.start-1)*scale+1
            assert proof.stop-proof.start == length
            assert proof.start == (small.start+1)*scale-1
            assert query.shortest(proof.marks)[:2] == (proof.start, proof.stop)
            assert proof.choices[h:] == small.choices
        else:
            assert proof is None
            assert query.shortest([(1 << j)-1 for j in range(h+2)]) is None
            length = None
        print(n, 'letters,', sum(map(len, edges)), 'edges, shortest miss', length)


def stress():
    rng = Random(20261230)
    for _ in range(500):
        n = rng.randrange(1, 21)
        k = rng.randrange(1, n+1)
        w = list(range(k))+[rng.randrange(k) for _ in range(n-k)]
        rng.shuffle(w)
        w = tuple(w)
        h = rng.randrange(1, 42)
        edges = padded(w, h)
        for row in edges:
            rng.shuffle(row)
        p = shortest_cdawg(graph(w, lengths=True)[0])
        q = shortest_cdawg(edges)
        assert bool(p) == bool(q)
        if p:
            assert (p.stop-p.start-1)*(1 << h)+1 == q.stop-q.start
            assert q.choices[h:] == p.choices
            assert MarkIndex(edges).shortest(q.marks)[:2] == (q.start, q.stop)
    print('500 seeded padding comparisons passed')


if __name__ == '__main__':
    compare()
    demo(60)
    stress()
