"""Literal local tables and membership intersections vs the explicit index."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.check import literal
from ExactLength.explicit import ExplicitIndex, _contexts
from ExactLength.stars import _plan
from Transversals.basis_check import words


def contexts(docs, sigma):
    want = {}
    for d, w in enumerate(docs):
        values = {}
        for i in range(len(w)+1):
            for j in range(i, len(w)+1):
                values.setdefault(w[i:j], set()).add(
                    (w[i-1] if i else -1, w[j] if j < len(w) else -1))
        for x, pairs in values.items():
            left, right = map(set, zip(*pairs))
            if not x or min(len(left), len(right)) >= 2:
                want[d, x] = (left-{-1}, right-{-1}, {(a, b) for a, b in pairs if min(a, b) >= 0})
    seen = set()
    for rows in _contexts(docs, sigma):
        center = None
        for row in rows:
            x = docs[row.doc][row.start:row.start+row.length]
            if center is None:
                assert x not in seen
                seen.add(x)
                center = x
            assert x == center
            got = (row.left, row.right, row.pairs)
            assert all(len(set(g)) == len(g) for g in got)
            assert tuple(map(set, got)) == want.pop((row.doc, x))
    assert not want


def check(docs, choose=None, extra=0, audit=True):
    alphabet = sorted(set().union(*map(set, docs)))
    ranks = {a: i for i, a in enumerate(alphabet)}
    docs = [tuple(ranks[a] for a in w) for w in docs]
    if audit:
        contexts(docs, len(alphabet))
    masks = {}
    for i, w in enumerate(docs):
        for a in range(len(alphabet)+extra):
            if a not in w:
                masks.setdefault((True, (a,)), set()).add(i)
        for (_, mode), values in literal(w).items():
            for value in values:
                masks.setdefault((mode, value), set()).add(i)
    total = split = 0
    if choose is None:
        choose = [[i for i in range(len(docs)) if m >> i & 1] for m in range(1, 1 << len(docs))]
    for pos in choose:
        required = set(pos)
        for mode in (False, True):
            want = sorted(value for (flag, value), s in masks.items() if flag == mode and s == required)
            idx = ExplicitIndex(docs, pos, extra=extra, absent=mode)
            split += idx.split
            total += 1
            w = docs[idx.pivot]
            assert idx.pivot in required and len(w) == min(len(docs[i]) for i in pos)
            desc = list(idx.report())
            got = [x if len(x) == 1 else (x[0],)+w[x[1]:x[2]]+(x[3],) for x in desc]
            assert sorted(got) == want, (docs, pos, mode, got, want)
            assert len(got) == idx.count()
            for n in range(-1, len(w)+4):
                ref = [d for d, value in zip(desc, got) if len(value) == n]
                assert idx.count(n) == len(ref) and list(idx.report(n)) == ref
    return total, split


def main(extended):
    rng = Random(19230)
    cases = builds = splits = 0
    for n in range(8 if extended else 6):
        for w in words(n):
            for i in range(n+1):
                for j in range(i, n+1):
                    b, s = check([w[:i], w[i:j], w[j:]], extra=2)
                    cases += 1
                    builds += b
                    splits += s
    print('exhaustive collections', cases, 'targets with modes', builds, flush=True)
    for _ in range(700 if extended else 65):
        sigma = rng.randrange(2, 10)
        d = rng.randrange(1, 11)
        docs = [tuple(rng.randrange(sigma) for _ in range(rng.randrange(16))) for _ in range(d)]
        _, s = check(docs, [[0], list(range(d)), rng.sample(range(d), rng.randrange(1, d+1))])
        splits += s
    # Make the intersection large enough for the split route. Repeated
    # separator *letters* also exercise nonempty centers and exceptions.
    for _ in range(250 if extended else 25):
        n = rng.randrange(6, 13)
        docs = []
        for i in range(rng.randrange(2, 7)):
            base = rng.sample(range(n), n if not i else rng.randrange(n//2, n+1))
            docs.append(tuple(b for a in base for b in (n, a))+(n,))
        _, s = check(docs, [[0]], extra=1)
        splits += s
    assert splits
    print('split centers', splits)
    for l, r, q in product(range(1, 8), range(1, 8), range(11)):
        cost, j, h, k = _plan(l, r, q)
        assert 4*j+h+k == q
        assert cost == (l*2**k+r*2**h)*3**j
        assert cost <= min(l*2**(q-i)+r*2**i for i in range(q+1))
    # len(range(...)) has a signed-size limit, but the count need not.
    from itertools import islice
    idx = ExplicitIndex([()]*512, range(512), extra=512**7)
    assert idx.count() == idx.count(1) == 512**7
    assert list(islice(idx.report(1), 2)) == [(0,), (1,)]
    # Very long targets without building a document bit vector.
    d = 10000 if extended else 300
    a = (0, 1, 2, 0, 2, 0, 1)
    b = (2, 0, 1, 1, 1)
    check([a]*d+[b]*2, [list(range(d))], audit=False)
    check([a]*2+[b]*d, [[0, 1]], audit=False)
    n = 2048 if extended else 250
    idx = ExplicitIndex([range(n)]*3, [0, 1, 2])
    assert idx.count() == idx.count(2) == n*n-n+1 and not idx.count(1)
    assert len(idx.table[2]) == 2*n-2
    print('long targets', d+2, 'distinct-letter MAWs', idx.total, 'intervals', len(idx.table[2]))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
