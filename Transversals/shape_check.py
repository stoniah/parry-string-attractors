from collections import Counter
from math import comb
from argparse import ArgumentParser
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.shapes import shapes, counts
from Transversals.shape_counts import shape_counts


def expansion(rows):
    """Expand into a multiset of sets of variables. Names are node IDs."""
    vals = [Counter({0: 1})]
    for i, row in enumerate(rows):
        if len(row) == 1:
            val = Counter({m | (1 << i): c for m, c in vals[row[0]+1].items()})
        else:
            val = vals[row[0]+1] + vals[row[1]+1]
        vals.append(val)
    return vals[-1]


def profile(rows, q):
    p = expansion(rows)
    if any(m.bit_count() >= 3 for m in p):
        return None
    edges = [m for m in p if m.bit_count() == 2]
    if not edges:
        assert sum(len(row)==1 for row in rows) == q
        assert all(c <= 2 for c in p.values())
        r = sum(c == 2 for c in p.values())
        assert len(p) == q+(r == 0) and p[0] == (r == 0)
        return 'L', r
    shared = edges[0]
    for m in edges:
        shared &= m
    if not shared or sum(len(row)==1 for row in rows) != q+1:
        return None
    assert len(p) == q and p[0] == 0 and all(c == 1 for c in p.values())
    covered = 0
    for m in edges:
        covered |= m
    assert all(not m & covered for m in p if m.bit_count() == 1)
    return 'S', len(edges)


def verify(q):
    seen = Counter()
    histogram = Counter()
    for rows in shapes(2*q):
        t = sum(len(r) == 1 for r in rows)
        histogram[t] += 1
        if t in (q, q+1):
            seen[profile(rows, q)] += 1
    seen.pop(None, None)
    pred = Counter({('L',0):q+1, ('S',1):q})
    for r in range(1, q+1):
        pred['L',r] = comb(q,r)+comb(q-r+2,2)
        if r >= 2:
            pred['S',r] = comb(q,r)+q-r+1
    print(q, sorted(histogram.items()), sorted(seen.items()),flush=True)
    assert seen == pred
    for u in (-1, 0, 1, 2):
        assert sum(c*u**t for t, c in histogram.items()) == shape_counts(2*q, u)[-1]


def odd(q):
    observed = Counter()
    for rows in shapes(2*q+1):
        t = sum(len(r) == 1 for r in rows)
        if t < q+1:
            continue
        p = expansion(rows)
        if sum(m.bit_count()*c for m, c in p.items()) != t or 0 in p:
            continue
        degrees = tuple(sorted(m.bit_count() for m in p))
        if sum(degrees) == t and len(p) >= q:
            observed[degrees] += 1
    target = Counter({(1,)*(q+1): 1, (1,)*(q-1)+(3,): q,
                      (1,)*(q-2)+(2, 2): comb(q, 2)})
    # With one fewer multiplier there can also be one double and q-1 singles.
    observed.pop((1,)*(q-1)+(2,), None)
    print('odd', q, observed, flush=True)
    assert observed == target


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    extended = parser.parse_args().extended
    assert counts(0, 3) == {0: 1}
    assert counts(0, -1) == {}
    assert shape_counts(8) == [1, 2, 7, 35, 232, 1938, 19691, 236994, 3310255]
    for q in range(2, 4 if extended else 3):
        odd(q)
    for q in range(2, 5 if extended else 4):
        verify(q)
