"""Literal checks for the one-vector index on separate CDAWGs."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.check import literal
from ExactLength.prescribed import Prescribed
from ExactLength.selected import Selected
from ExactLength.separate_check import local
from ExactLength.separate import _Slice
from Transversals.basis_check import words
from Transversals.compact_demo import padded


def check(docs, rng, exhaustive=True):
    names = sorted(set().union(*map(set, docs)))
    code = {a: i for i, a in enumerate(names)}
    docs = [tuple(code[a] for a in w) for w in docs]
    tables = []
    for doc in docs:
        table = {((a,), True) for a in range(len(names)+2) if a not in doc}
        for (_, mode), values in literal(doc).items():
            table.update((v, mode) for v in values)
        tables.append(table)
    inputs = [[local(doc, rev, rng) for rev in (0, 1)] for doc in docs]
    trials = slices = 0
    d = len(docs)
    for p in (range(1, d+1) if exhaustive else [rng.randint(1, d)]):
        answers = set.intersection(*tables[:p]).difference(*tables[p:])
        expected = defaultdict(list)
        for word, mode in answers:
            expected[mode, None].append(word)
            expected[mode, len(word)].append(word)
        dirs = product((0, 1), repeat=d) if exhaustive else [[rng.randrange(2) for _ in docs]]
        for choices in dirs:
            trials += 1
            data = [row[i] for row, i in zip(inputs, choices)]
            idx = Prescribed(data, p, extra=2)
            if trials == 1 or not exhaustive:
                for lengths in (None, {2, 4, 6}, {3}):
                    ebf = Selected(data, p, lengths)
                    want = [w for w in expected.get((False, None), []) if
                            lengths is None or len(w) in lengths]
                    got = [(a,)+docs[0][i:j]+(b,) for a, i, j, b in ebf.report()]
                    assert sorted(got) == sorted(want) and ebf.count() == len(want)
                    assert ebf.count(3) == len(list(ebf.report(3))) == sum(len(w) == 3 for w in want)
            assert set(idx.counts) == set(expected), (docs, p, choices, idx.counts, expected)
            for (mode, n), want in expected.items():
                got = []
                for item in idx.report(n, absent=mode):
                    if len(item) == 1:
                        got.append(item)
                    else:
                        a, i, j, b = item
                        assert 0 <= i <= j <= len(docs[0])
                        got.append((a,)+docs[0][i:j]+(b,))
                assert sorted(got) == sorted(want), (docs, p, choices, mode, n, got, want)
                assert idx.count(n, absent=mode) == len(want)
            for mode in (False, True):
                assert not list(idx.report(-1, absent=mode))
                slices += sum(isinstance(t[2], _Slice) for batches in idx.table[mode].values()
                              for t in batches)
    return trials, slices


def main(extended):
    rng = Random(4001)
    pairs = triples = builds = slices = 0
    for n in range(8 if extended else 6):
        for w in words(n):
            for i in range(n+1):
                b, s = check((w[:i], w[i:]), rng)
                builds += b
                slices += s
                pairs += 1
                if n <= (6 if extended else 4):
                    for j in range(i, n+1):
                        b, s = check((w[:i], w[i:j], w[j:]), rng)
                        builds += b
                        slices += s
                        triples += 1
    print('pairs, triples, builds', pairs, triples, builds, flush=True)
    for _ in range(1800 if extended else 100):
        d = rng.randint(1, 8)
        docs = [tuple(rng.randrange(4) for _ in range(rng.randrange(22))) for _ in range(d)]
        _, s = check(docs, rng, False)
        slices += s
    for m in ((5, 8, 11) if extended else (5,)):
        def fan(selected):
            return tuple(a for j in selected for a in (m+j, *range(j)))
        w = fan(range(1, m+1))
        for docs in ((w, w, w[::-1]), (w, fan(range(1, m+1, 2)), fan(range(2, m+1, 2)))):
            _, s = check(docs, rng)
            slices += s
    print('batches using path queries', slices, flush=True)
    assert slices
    if extended:
        more = Random(23571)
        cases = batches = 0
        for k in range(75):
            m = more.randint(5, 12)

            def partial():
                return sum(((m+j, *range(more.randint(1, m))) for j in range(m)
                            if more.random() < 0.83), ())

            full = sum(((m+j, *range(j+1)) for j in range(m)), ())
            docs = [full, partial(), partial(), full[::-1] if k % 2 else partial()]
            b, s = check(docs, more)
            cases += b
            batches += s
        print('four-way builds, batches', cases, batches, flush=True)
    h = 60
    f = padded((0, 1), h)
    g = padded((1, 0), h)
    alpha = list(range(h+2))
    pos = 137 if extended else 13
    inputs = [(g if i % 2 else f, alpha, i % 2) for i in range(pos)]
    idx = Prescribed(inputs+[(g, alpha, False)], pos)
    assert idx.count() == idx.count((1 << h)+1) == 1
    [(a, i, j, b)] = idx.report()
    assert a == h+1 and b == h and j-i == (1 << h)-1
    many = Selected(inputs+[(f, alpha, False)]*pos, 1, {2, 3, (1 << h)+1})
    assert not many.count()
    print('positive documents, depth, count', pos, h, idx.count())


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
