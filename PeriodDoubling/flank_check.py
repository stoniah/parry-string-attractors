"""Finite proofs for flanks.md. The optional extended run also tests by direct
enumeration. Requires Python 3.11+ with assertions enabled.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from factors import SEEDS, factors, signatures
from flanks import Step, cuts, family_count, initial, minimum_count, top_tests
from triple_counts import (START, accepts, columns, count, directly, encode,
                           quarter, reduced_basis, refine, top_cells, word)
from triples import triple_count

# Six times the coefficients of h*k, h, (-2)^k, k, 1, (-1)^k,
# 2^floor(k/2) for even k, 2^floor(k/2) for odd k.
CORE = ((36, 132, -4, 6, -5, -27, 180, 120),
        (42, 120, 2, 12, -2, 54, 132, 396),
        (72, 240, -8, 12, -10, 54, 156, 468),
        (96, 384, 0, 12, -81, -57, 432, 288))
GAIN = ((6, 12), (4, 14), (6, 16), (10, 16))


def core_count(row, k):
    if k == 0:
        return (46, 69, 84, 113)[row]
    a, b, c, d, e, f, u, v = CORE[row]
    n = (a*k+b)*2**k + c*(-2)**k + d*k+e + f*(-1)**k + (v if k % 2 else u)*2**(k//2)
    assert n % 6 == 0
    return n//6


def core_proof():
    # Normalize every level >= 8 by the index of its residue cell.
    change = dict(zip(cuts(8, 0, 0), cuts(16, 0, 0), strict=True))
    start = [initial(i, 8, 0, 0) for i in range(4)]
    seen = set().union(*start)
    queue = list(seen)
    edges = {}
    step = Step(8, 0, 0)
    while queue:
        s = queue.pop()
        source = tuple((l, r, ctx, change[t]) for l, r, ctx, t in s)
        edges[s] = Counter(step.transitions(source))
        for z in edges[s]:
            if z not in seen:
                seen.add(z)
                queue.append(z)
    tail = [Step(d, 0, 0) for d in (4, 2, 1)]

    @cache
    def terminal(i, s):
        if i == 3:
            return 1
        return sum(terminal(i+1, z) for z in tail[i].transitions(s))

    cols = [{s: terminal(0, s) for s in edges}]
    # P(X) = (X^2-2)(X-2)^2(X-1)^2(X+1)(X+2)
    coeff = [-2, 0, 1]
    for root in (2, 2, 1, 1, -1, -2):
        coeff = [u-root*v for u, v in zip([0]+coeff, coeff+[0])]
    for _ in range(8):
        cols.append({s: sum(n*cols[-1][z] for z, n in row.items())
                     for s, row in edges.items()})
    for s in edges:
        assert sum(a*col[s] for a, col in zip(coeff, cols, strict=True)) == 0
    assert len(edges) == 2156
    for i, a in enumerate(start):
        for k, col in enumerate(cols, 3):
            assert sum(n*col[s] for s, n in a.items()) == core_count(i, k)
        for k in range(3):
            assert family_count(i, k, 0, 0) == core_count(i, k)
        print('Core', i+1, [core_count(i, k) for k in range(11)])
    print('Annihilator checked on', len(edges), 'reachable states')


def top_passes(row, h, x, y, marks):
    pos, masks = top_tests(row, h, x, y)
    hit = sum(1 << (bisect_right(pos, START[row]*h+m)-1) for m in marks)
    return all(hit & test for test in masks)


def gain_proof():
    for row, (a, b) in enumerate(GAIN):
        s = SEEDS[row]
        assert s[0] == s[b] != s[a]
        assert s == s[::-1]
        for h in (2, 4):
            t = (0, a*h, b*h-2)
            v = word(row, h)
            l, r = 2*h-2, len(v)-(2*h-2)
            assert t not in set(directly(v[l:r]))
            assert tuple(m+1 for m in t) in set(directly(v[l-1:r]))
        # h=8 represents all h>=8. Cut comparisons are unchanged.
        t = (0, 8*a, 8*b-2)
        assert not top_passes(row, 8, 0, 0, t)
        assert top_passes(row, 8, 1, 0, t)


# Column labels for the five-variable recurrence in triples.md.
def leading_cells():
    rows = reduced_basis(columns())
    is_y = {s for s, row in rows.items() if row[-1]}
    assert len(is_y) == 8
    for s in is_y:
        assert all(t in (1, 3) for t, u in s)
        nxt = [z for z in product(*(refine(*c) for c in s))
               if accepts(z, 4) and tuple(sorted(z)) in is_y]
        assert len(nxt) == 2
        for j in range(3):
            assert {z[j][0] for z in nxt} == {1, 3}
    groups = []
    for i, s in enumerate(SEEDS):
        triples = [tuple(x-4*START[i] for x in t) for t in top_cells(i)
                   if tuple(sorted(map(encode, t))) in is_y]
        low = ({1}, {0}, {2}, {1, 5})[i]
        high = ({0}, {1}, {3}, {0, 4})[i]
        cells = {}
        for t in triples:
            gap = t[0]//4
            if gap not in low | high:
                continue
            assert t[2] < 4*(len(s)-2)
            if gap == 0 and gap in low:
                assert i == 1 and t[2]//4 == 13 and t[0] % 4 == t[2] % 4
            delta = int(gap in high)
            mirror = tuple(4*(len(s)-1)-a for a in reversed(t))
            assert t not in cells and mirror not in cells
            cells[t] = (0, delta)
            cells[mirror] = (1, delta)
        assert set(cells) == set(triples)
        bins = Counter((side, delta, (t[2] if side == 0 else t[0]) % 4)
                       for t, (side, delta) in cells.items())
        assert len(bins) == 8 and set(bins.values()) == {1 if i == 0 else 2}
        groups.append(cells)
    return groups


def required(h, x, y, side, delta, marks):
    if side == 0:
        return x >= delta*h+h-1-marks[2] % h
    return y >= delta*h+marks[0] % h-1


def threshold_proof(groups):
    # Compress each open half-grid into seven integer slots. The only
    # interior values whose order matters are three residues and two cuts.
    h = 16
    cases = 0
    for i, cells in enumerate(groups):
        for x, y in product(range(2*h-1), repeat=2):
            pos, masks = top_tests(i, h, x, y)
            buckets = {}
            for j, v in enumerate(pos):
                m = v-h*START[i]
                buckets.setdefault(quarter(m, h), []).append((m, 1 << j))
            for t, (side, delta) in cells.items():
                for choices in product(*(buckets[c] for c in t)):
                    marks, bits = zip(*choices)
                    support = sum(bits)
                    ok = all(g & support for g in masks)
                    assert ok == required(h, x, y, side, delta, marks), (i, x, y, t, marks)
                    cases += 1
    print('Leading-cell threshold checks', cases)


def regression(groups, extended):
    cases = 0
    for k in range(4 if extended else 2):
        h = 1 << k
        for row, seed in enumerate(SEEDS):
            w = word(row, h)
            full = list(directly(w))
            assert all(2*h-2 <= t[0] and t[2] < len(w)-(2*h-2) for t in full)
            leading = []
            if k >= 2:
                for t in full:
                    marks = tuple(p-(2*h-2) for p in t)
                    key = tuple(quarter(m, h) for m in marks)
                    if key in groups[row]:
                        leading.append((marks, *groups[row][key]))
            for x, y in product(range(2*h-1), repeat=2):
                size = (len(seed)-1)*h+1+x+y
                lo = 2*h-2-x
                v = w[lo:lo+size]
                start = START[row]*h-x
                actual = set(directly(v))
                value = minimum_count(start, size)
                assert value == len(actual), (row, k, x, y)
                assert core_count(row, k) <= value <= count(row, k)
                assert (value == core_count(row, k)) == (x == y == 0)
                for marks, side, delta in leading:
                    hits = tuple(m+x for m in marks) in actual
                    assert hits == required(h, x, y, side, delta, marks)
                if k <= 2:
                    sig, full_mask = signatures(v, 0, 0)
                    assert sum(a | b | c == full_mask for a, b, c in combinations(sig, 3)) == value
                cases += 1
    print('Full triple sets tested on', cases, 'distinct exceptional words')
    if extended:
        rng = Random(31)
        for i in range(4):
            for k in (4, 5, 6):
                h = 1 << k
                w = word(i, h)
                for x, y in [(1, h-2), (h, 2*h-3), (rng.randrange(2*h-1), rng.randrange(2*h-1))]:
                    v = w[2*h-2-x:len(w)-(2*h-2-y)]
                    assert triple_count(v)[0] == family_count(i, k, x, y)
        print('36 additional counts through scale 64')
        for n in range(1, 33):
            for w, start in factors(n).items():
                sig, full_mask = signatures(w, 0, 0)
                for r in range(1, 4):
                    hits = sum(union(t) == full_mask for t in combinations(sig, r))
                    if hits:
                        assert hits == minimum_count(start, n)
                        break
                else:
                    raise AssertionError(w)
        print('Every factor through length 32 checked by signatures')


def union(t):
    out = 0
    for mask in t:
        out |= mask
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    args = parser.parse_args()
    core_proof()
    gain_proof()
    groups = leading_cells()
    threshold_proof(groups)
    regression(groups, args.extended)
