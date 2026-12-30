"""Independent EBF masks, direct trie minimization and compressed OV checks."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.check import literal
from ExactLength.collection import CollectionIndex
from ExactLength.ebf_ov import compressed, instance, joined
from ExactLength.prescribed import Prescribed
from ExactLength.selected import Selected
from Transversals.rare_check import graph


def expand(blocks):
    return tuple(a for x, n in blocks for a in (x, *range(n)))


def signature(edges):
    # Compare deterministic DAGs up to numbering, including merge choices.
    ids = {0: 0}
    order = [0]
    rows = []
    for x in order:
        row = []
        for a, u, t in sorted(edges[x]):
            if u not in ids:
                ids[u] = len(ids)
                order.append(u)
            row.append((a, ids[u], t))
        rows.append(row)
    assert len(rows) == len(edges)
    return rows


def verify(blocks, width):
    inputs = compressed(blocks, width)
    edges, alphabet, _ = inputs
    inv = {a: i for i, a in enumerate(alphabet)}
    w = tuple(inv[a] for a in expand(blocks))
    baseline, _ = graph(w, lengths=True)
    assert signature(edges) == signature(baseline), blocks
    return inputs


def ebfs(w):
    return {t for (_, absent), vals in literal(w).items() if not absent for t in vals}


def check(a, b, d, graphs):
    m = len(a)
    width, docs = instance(a, b, d)
    texts = list(map(expand, docs))
    target = ebfs(texts[0]).difference(*(ebfs(w) for w in texts[1:]))
    want = {(width+i, *range(j+2)) for i in range(m) for j in range(m) if not a[i] & b[j]}
    assert target == want, (a, b, target, want)
    if not graphs:
        return
    local = [verify(doc, width) for doc in docs]
    blocks = joined(docs)
    edges, alphabet, _ = verify(blocks, width)
    assert alphabet == list(range(len(alphabet)))
    both = [(Prescribed(local, 1), (), texts[0]),
            (CollectionIndex(edges, documents=len(docs)), (1,), expand(blocks))]
    for idx, args, w in both:
        for n in [None]+list(range(2, m+4)):
            expected = {v for v in want if n is None or len(v) == n}
            got = [(x,)+w[i:j]+(y,) for x, i, j, y in idx.report(*args, n, absent=False)]
            assert set(got) == expected and len(got) == idx.count(*args, n, absent=False) == len(expected)


def selection():
    rng = Random(601)
    for m in (1, 3, 5, 11, 23, 55):
        for d in (0, 1, 3, 7, 10):
            a, b = [[rng.randrange(1 << d) for _ in range(m)] for _ in range(2)]
            width, blocks = instance(a, b, d)
            inputs = [compressed(doc, width) for doc in blocks]
            index = Prescribed(inputs, 1)
            for subset in (None, set(range(3, m+3, 2)), {m+2}):
                ref = Selected(inputs, 1, subset)
                want = {(width+i, j+1, j+1) for i in range(m) for j in range(m)
                        if (subset is None or j+3 in subset) and not a[i] & b[j]}
                assert ref.count() == len(want)
                assert {(u, j-i, v) for u, i, j, v in ref.report()} == want
                assert {(u, j-i, v) for u, i, j, v in index.report(absent=False)
                        if subset is None or j-i+2 in subset} == want


def main(extended):
    selection()
    rng = Random(1073)
    samples = 1000 if extended else 80
    for _ in range(samples):
        width = rng.randint(1, 8)
        sizes = [width]+[rng.randint(0, width) for _ in range(rng.randrange(9))]
        blocks = [(width+i, sizes[i]) for i in [0]+
                  [rng.randrange(len(sizes)) for _ in range(rng.randrange(18))]]
        verify(blocks, width)
    trials = tries = 0
    for m, dim in ([(1, 2), (2, 2), (3, 1), (3, 2)] if extended else [(1, 2), (2, 1), (3, 1)]):
        for v in product(range(1 << dim), repeat=2*m):
            graphs = m*dim < 6 or trials % 40 == 0
            check(v[:m], v[m:], dim, graphs)
            trials += 1
            tries += int(graphs)
    print('block trials, vector pairs, both compressed indexes', samples, trials, tries, flush=True)
    m = 10000 if extended else 250
    d = m.bit_length()
    a, b = [1]*m, [1]*m
    a[-1], b[0] = 2, 3
    width, docs = instance(a, b, d)
    blocks = joined(docs)
    edges, _, _ = compressed(blocks, width)
    length = sum(1+n for _, n in blocks)+2
    print('rows, bits, blocks, padded length, joint edges', m, d, len(blocks), length,
          sum(map(len, edges)))
    # Row m-1 meets only the first column. Use the actual target
    # index at a smaller size so the exponential factor stays small.
    m = 80 if extended else 16
    a, b = [1]*(m-1)+[2], [3]+[1]*(m-1)
    width, docs = instance(a, b, 5)
    idx = Prescribed([compressed(doc, width) for doc in docs], 1)
    assert idx.count(absent=False) == m-1
    assert all(idx.count(j+3, absent=False) == int(j > 0) for j in range(m))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
