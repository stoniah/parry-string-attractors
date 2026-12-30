"""Cross-check the separate-graph index against direct factor sets."""
from collections import defaultdict
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.check import literal
from ExactLength.collection import CollectionIndex
from ExactLength.names import equal_names
from ExactLength.product_check import staircase
from ExactLength.separate import SeparateIndex, _Slice
from Transversals.basis_check import words
from Transversals.compact_demo import padded
from Transversals.rare_check import graph


def local(w, rev, rng):
    letters = sorted(set(w))
    rng.shuffle(letters)
    code = {a: i for i, a in enumerate(letters)}
    text = tuple(code[a] for a in (w[::-1] if rev else w))
    edges, _ = graph(text, lengths=True)
    # Choose another topological order where possible.
    for row in edges:
        rng.shuffle(row)
    degree = [0]*len(edges)
    for row in edges:
        for _, u, _ in row:
            degree[u] += 1
    ready = [0]
    order = []
    while ready:
        v = ready.pop(rng.randrange(len(ready)))
        order.append(v)
        for _, u, _ in edges[v]:
            degree[u] -= 1
            if not degree[u]:
                ready.append(u)
    ids = {x: j for j, x in enumerate(order)}
    return [[(a, ids[t], size) for a, t, size in edges[x]] for x in order], letters, rev


def check(docs, rng, all_orientations=True, extra=1):
    alphabet = sorted(set().union(*map(set, docs)))
    recode = {a: i for i, a in enumerate(alphabet)}
    docs = [tuple(recode[a] for a in w) for w in docs]
    masks = defaultdict(int)
    for i, doc in enumerate(docs):
        for a in range(len(alphabet)+extra):
            if a not in doc:
                masks[True, (a,)] |= 1 << i
        for (_, mode), values in literal(doc).items():
            for value in values:
                masks[mode, value] |= 1 << i
    expected = defaultdict(list)
    for (mode, value), mask in masks.items():
        expected[mode, mask, len(value)].append(value)
        expected[mode, mask, None].append(value)
    directions = list(product((False, True), repeat=len(docs)))
    if not all_orientations:
        directions = [rng.choice(directions)]
    inputs = [[local(doc, rev, rng) for rev in (False, True)] for doc in docs]
    slices = 0
    for direction in directions:
        idx = SeparateIndex([row[rev] for row, rev in zip(inputs, direction)], extra=extra)
        assert set(idx.counts) == set(expected), (docs, direction, idx.counts, expected)
        for (mode, mask, n), want in expected.items():
            got = []
            for item in idx.report(mask, n, absent=mode):
                if len(item) == 1:
                    got.append(item)
                else:
                    a, d, i, j, b = item
                    assert 0 <= i <= j <= len(docs[d])
                    got.append((a,)+docs[d][i:j]+(b,))
            assert sorted(got) == sorted(want), (docs, direction, mode, mask, n, got, want)
            assert idx.count(mask, n, absent=mode) == len(want)
        assert not idx.count(1, -1) and not list(idx.report(1, -1))
        slices += sum(isinstance(entry[2], _Slice) for group in idx.table.values()
                      for batches in group.values() for entry in batches)
    return len(directions), slices


def large():
    for h in (8, 24, 60):
        scale = 1 << h
        f = padded((0, 1), h)
        g = padded((1, 0), h)
        joined = CollectionIndex(padded((0, 1, 2, 1, 0), h), documents=2)
        letters = list(range(h+2))
        for rev in (False, True):
            idx = SeparateIndex([(f, letters, False), (f if rev else g, letters, rev)])
            assert idx.counts == joined.counts
            for bit in (0, 1):
                m = 1 << bit
                assert idx.count(m) == 1 and idx.count(m, scale+1) == 1
                [(a, d, i, j, b)] = idx.report(m)
                assert a == h+1-bit and b == h+bit
                assert j-i == scale-1 and i % scale == 0 and j < 3*scale
            for mode in (False, True):
                for m in (1, 2, 3):
                    assert idx.count(m, absent=mode) == sum(
                        1 for _ in idx.report(m, absent=mode))
        print('depth, length, edges, common MAWs', h, 3*scale-1,
              sum(len(r) for r in f+g), idx.count(3), flush=True)


def names(rng, trials):
    for _ in range(trials):
        rules, expansions = [], []
        for i in range(16):
            row = [rng.randrange(-i, 5) for _ in range(rng.randrange(1, 5))]
            rules.append(row)
            expansions.append(sum((expansions[~a] if a < 0 else (a,) for a in row), ()))
        # Every output also has a flat representation.
        ids = equal_names(rules+[list(w) for w in expansions], list(range(32)))
        assert ids[:16] == ids[16:]
        assert len(set(zip(ids, expansions))) == len(set(expansions)) == len(set(ids))
    # A giant run should take a single block phase.
    rules = [[0], [1]]+[[~i, ~i] for i in range(100)]
    a, b, c = equal_names(rules, [100, 101, 100])
    assert a == c and a != b


def order(docs, rng):
    # Check the two local sort orders used by the faster LCE-based variant.
    from ExactLength.collection import _prefix_tree
    from Transversals.compact import _Index
    from Transversals.containment import _recover
    for doc in docs:
        for rev in (False, True):
            edges, alphabet, _ = local(doc, rev, rng)
            g = _Index(edges)
            child = _prefix_tree(g)[2]
            if rev:
                child = [[] for _ in child]
                link = _recover(g)
                for v in range(1, len(child)):
                    child[link[v]].append((v, g.initial[v]))
            stack, values = [0], []
            while stack:
                v = stack.pop()
                if v:
                    start = g.n-g.depth[v]-g.tail[v]-1
                    end = start+g.depth[v]
                    val = doc[len(doc)-end:len(doc)-start] if rev else doc[start:end]
                    values.append(val)
                assert len(set(b for _, b in child[v])) == len(child[v])
                stack.extend(c for c, b in sorted(child[v], key=lambda p: -alphabet[p[1]]))
            assert values == sorted(set(values))


def main(extended):
    order((w for n in range(9 if extended else 6) for w in words(n)), Random(130))
    rng = Random(50112)
    names(rng, 500 if extended else 35)
    pairs = triples = builds = slices = 0
    for n in range(9 if extended else 6):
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
    print('pairs, triples, orientations', pairs, triples, builds, flush=True)
    for _ in range(800 if extended else 60):
        d = rng.randrange(1, 6)
        docs = [tuple(rng.randrange(4) for _ in range(rng.randrange(17))) for _ in range(d)]
        _, s = check(docs, rng, False, 2)
        slices += s
    for m in range(2, 7 if extended else 4):
        a, b, _, _ = staircase(m)
        _, s = check([a, b], rng)
        slices += s
    for m in range(3, 10 if extended else 6):
        w = tuple(t for j in range(m) for t in (m+j, *range(j+1)))
        _, s = check([w, w, w[::-1]], rng)
        slices += s
    # Force overlapping but unequal center subsets and continuation changes.
    for m in ((5, 8, 11) if extended else (5,)):
        docs = [tuple(a for j in range(1, m+1) if j % 3 != i
                      for a in (m+j, *range(j), (j+i) % m)) for i in range(3)]
        _, s = check(docs, rng)
        slices += s
    assert slices
    print('packets using path queries', slices, flush=True)
    large()


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
