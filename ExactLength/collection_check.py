"""Oracle comparisons of all membership masks, lengths and modes."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.check import literal
from ExactLength.collection import CollectionIndex
from Transversals.basis_check import words
from Transversals.compact_demo import padded
from Transversals.rare_check import graph


def join(docs):
    alphabet = set().union(*map(set, docs))
    k = len(alphabet)
    assert alphabet == set(range(k))
    text = docs[0]
    for i, doc in enumerate(docs[1:]):
        text += (k+i,)+doc
    return text, k


def check(docs, rng, extra=0):
    text, k = join(docs)
    masks = defaultdict(int)
    for i, doc in enumerate(docs):
        for a in range(k+extra):
            if a not in doc:
                masks[True, (a,)] |= 1 << i
        for (_, mode), values in literal(doc).items():
            for value in values:
                masks[mode, value] |= 1 << i
    expected = defaultdict(list)
    for (mode, value), mask in masks.items():
        expected[mode, mask, len(value)].append(value)
        expected[mode, mask, None].append(value)
    for reverse in (False, True):
        edges, _ = graph(text[::-1] if reverse else text, lengths=True)
        for row in edges:
            rng.shuffle(row)
        idx = CollectionIndex(edges, documents=len(docs), reverse=reverse, extra=extra)
        assert idx.lengths == tuple(map(len, docs))
        assert set(idx.counts) == set(expected), (docs, reverse, idx.counts, expected)
        for (mode, mask, length), want in expected.items():
            items = idx.report(mask, length, absent=mode)
            got = [x if len(x) == 1 else (x[0],)+text[x[1]:x[2]]+(x[3],) for x in items]
            assert sorted(got) == sorted(want), (docs, mode, mask, length, got, want)
            assert idx.count(mask, length, absent=mode) == len(want)
        assert not list(idx.report(1, len(text)+4))
        assert not idx.count(1, len(text)+4)
        for target in range(1, 1 << len(docs)):
            query = CollectionIndex(edges, list(map(len, docs)), reverse=reverse,
                                    extra=extra, target=target)
            assert set(query.counts) == {key for key in expected if key[:2] == (True, target)}
            for _, _, n in query.counts:
                assert query.count(target, n) == len(expected[True, target, n])
                assert sorted(query.report(target, n)) == sorted(idx.report(target, n))


def large():
    # The joint text is a Zimin-padded pair with a single separator.
    for h in (8, 24, 60):
        scale = 1 << h
        n = 3*scale-1
        edges = padded((0, 1, 2, 1, 0), h)
        idx = CollectionIndex(edges, documents=2)
        assert idx.lengths == (n, n)
        # The distinguishing words have opposite endpoints and a
        # shared middle equal to one copy of the Zimin padding.
        assert idx.count(1, 2) == idx.count(2, 2) == 0
        for bit in (0, 1):
            m = 1 << bit
            witness = (h+1-bit, 0, scale-1, h+bit)
            assert list(idx.report(m)) == [witness]
            query = CollectionIndex(edges, [n, n], target=m)
            assert list(query.report(m, scale+1)) == [witness]
            assert query.count(m) == 1
        for mode, mask in product((False, True), (1, 2, 3)):
            assert idx.count(mask, absent=mode) == sum(
                1 for _ in idx.report(mask, absent=mode))
        print(h, n, sum(map(len, edges)), [idx.count(m) for m in (1, 2, 3)], flush=True)


def variable(rng, trials):
    # Compare one-target mode to literal MAW sets without building 3^d data.
    for _ in range(trials):
        size = rng.randrange(5, 14)
        docs = [tuple(rng.randrange(4) for _ in range(rng.randrange(3, 14))) for _ in range(size)]
        docs[0] += tuple(range(4))
        text, k = join(docs)
        masks = defaultdict(int)
        for i, doc in enumerate(docs):
            for a in range(k):
                if a not in doc:
                    masks[(a,)] |= 1 << i
            for (_, absent), values in literal(doc).items():
                if absent:
                    for w in values:
                        masks[w] |= 1 << i
        reverse = bool(rng.randrange(2))
        edges, _ = graph(text[::-1] if reverse else text, lengths=True)
        for target in {1, (1 << size)-1, rng.choice(list(masks.values())), rng.randrange(1, 1 << size)}:
            idx = CollectionIndex(edges, documents=size, target=target, reverse=reverse)
            assert idx.lengths == tuple(map(len, docs))
            want = sorted(w for w, m in masks.items() if m == target)
            got = [x if len(x) == 1 else (x[0],)+text[x[1]:x[2]]+(x[3],) for x in idx.report(target)]
            assert sorted(got) == want and len(want) == idx.count(target)


def main(extended):
    rng = Random(2318)
    counts = [0]*3
    for n in range(10 if extended else 8):
        for w in words(n):
            check((w,), rng)
            counts[0] += 1
            if n <= (8 if extended else 5):
                for i in range(n+1):
                    check((w[:i], w[i:]), rng, 1)
                    counts[1] += 1
            if n <= (6 if extended else 4):
                for i in range(n+1):
                    for j in range(i, n+1):
                        check((w[:i], w[i:j], w[j:]), rng)
                        counts[2] += 1
    print('one, two, three documents', counts, flush=True)
    for _ in range(500 if extended else 50):
        size = rng.randrange(1, 5)
        docs = [tuple(rng.randrange(5) for _ in range(rng.randrange(11))) for _ in range(size)]
        recode = {a: i for i, a in enumerate(sorted(set().union(*map(set, docs))))}
        check(tuple(tuple(recode[a] for a in d) for d in docs), rng, 2)
    variable(rng, 500 if extended else 40)
    large()


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
