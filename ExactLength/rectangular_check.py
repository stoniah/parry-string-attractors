"""Integrated tests for the tagged, possibly padded OV batches."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.collection import CollectionIndex
from ExactLength.ebf_ov import compressed, joined
from ExactLength.ebf_ov_check import expand
from ExactLength.prescribed import Prescribed
from ExactLength.rectangular import batch
from ExactLength.selected import Selected


def check(a, b, d, pad):
    w, docs, tags = batch(a, b, d, padding=pad)
    m = w-1
    want = {(w+i, *tag, *range(j+2))
            for t, tag in enumerate(tags) for i in range(m)
            for j, x in enumerate(b) if not x & a[(m*t+i) % len(a)]}
    local = [compressed(doc, w) for doc in docs]
    blocks = joined(docs)
    edges, alphabet, _ = compressed(blocks, w)
    assert alphabet == list(range(len(alphabet)))
    if pad:
        assert len(edges) >= len(a)*(d+1)
        assert len(local[-1][0]) >= len(a)*(d+1)
    first = expand(docs[0])
    sizes = [len(tags[0])+j+3 for j in range(m)]
    both = [(Prescribed(local, 1), (), first),
            (CollectionIndex(edges, documents=len(docs)), (1,), expand(blocks))]
    for idx, args, text in both:
        for n in [None, 2, *sizes, sizes[-1]+1]:
            expected = {x for x in want if n is None or len(x) == n}
            got = [(x,)+text[i:j]+(y,) for x, i, j, y in idx.report(*args, n, absent=False)]
            assert set(got) == expected
            assert len(got) == len(expected) == idx.count(*args, n, absent=False)
    subset = set(sizes[::2])
    s = Selected(local, 1, subset)
    got = [(x,)+first[i:j]+(y,) for x, i, j, y in s.report()]
    assert len(got) == s.count() == len(set(got))
    assert set(got) == {x for x in want if len(x) in subset}


def main(extended):
    rng = Random(551273)
    total = 0
    for a in product(range(2), repeat=3):
        for b in product(range(2), repeat=2):
            for pad in (False, True):
                check(a, b, 1, pad)
                total += 1
    for i in range(160 if extended else 8):
        d = rng.randrange(5)
        m = rng.randrange(2, 6)
        a = [rng.randrange(1 << d) for _ in range(rng.randrange(1, 21))]
        b = [rng.randrange(1 << d) for _ in range(m)]
        check(a, b, d, i % 2 == 0)
        total += 1
    print('tagged batches, each with three indexes', total)
    if extended:
        for n, m in ((256, 2), (512, 8), (2048, 128)):
            d = n.bit_length()
            a = [rng.randrange(1 << d) for _ in range(n)]
            b = [rng.randrange(1 << d) for _ in range(m)]
            w, docs, tags = batch(a, b, d)
            blocks = joined(docs)
            edges, alphabet, _ = compressed(blocks, w)
            assert len(edges) >= n*(d+1)
            print('n m d digits alphabet blocks length edges', n, m, d, len(tags[0]),
                  len(alphabet), len(blocks), 2+sum(1+k for _, k in blocks),
                  sum(map(len, edges)))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
