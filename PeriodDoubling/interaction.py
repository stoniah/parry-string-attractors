"""Finite proofs for interaction.md. Run from the repository root with
python3 -B PeriodDoubling/interaction.py [--extended]. No external packages.

Rows in this script are numbered 1 to 4 as in the paper. Positions are
relative to the first letter of the core, which has coordinate zero.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import combinations, product

from factors import SEEDS, signatures
from flank_check import core_count
from flanks import Step, cuts, family_count, initial, top_tests
from triple_counts import START, count, directly, quarter, top_cells, word


def end(row, h):
    return h*(len(SEEDS[row-1])-1)


def exceptional(row, h, t):
    """The two families that can have genuine dependence on both ends."""
    a, b, last = t
    c = end(row, h)-last
    if row == 2 and b in (4*h, 8*h, 12*h):
        return ((a <= h and c <= h and (a, c) != (h, h))
                or (a == 0 and c < 2*h) or (c == 0 and a < 2*h))
    return (row == 4 and b == 12*h and 2*h < a < 4*h-1 and 2*h < c < 4*h-1)


def rule(row, h, t, x, y, top_only=False):
    """Test membership for an exceptional triple valid on the longest word."""
    a, _, last = t
    c = end(row, h)-last
    if row == 4:
        return x >= 4*h-1-a or y >= 4*h-1-c
    assert row == 2
    # At the coarsest grid alone the distance h has an extra option.
    left = a > 0 and x >= 2*h-1-a and (y >= a-1 or (top_only and a == h))
    right = c > 0 and y >= 2*h-1-c and (x >= c-1 or (top_only and c == h))
    return left or right


def top_signatures(row, h, x, y):
    """At each core position store the top tests hit by that mark."""
    pos, masks = top_tests(row-1, h, x, y)
    table = [sum(1 << j for j, mask in enumerate(masks) if mask >> i & 1)
             for i in range(len(pos))]
    start = START[row-1]*h
    return ([table[bisect_right(pos, start+i)-1] for i in range(end(row, h)+1)],
            (1 << len(masks))-1)


def passes(features, t):
    s, full = features
    a, b, z = t
    return s[a] | s[b] | s[z] == full


def candidates(row, h):
    """Expand all and only the top triples of the maximal extension."""
    offset = 4*START[row-1]
    groups = {}
    for p in range(end(row, h)+1):
        groups.setdefault(offset+quarter(p, h), []).append(p)
    for t in top_cells(row-1):
        yield from product(*(groups[key] for key in t))


def finite_proof(row):
    # Seven interior values per half suffice to realize all weak orders.
    h = 16
    m, n = 2*h-2, end(row, h)
    boundary = {(x, y): top_signatures(row, h, x, y)
                for x, y in product(range(m+1), repeat=2) if x in (0, m) or y in (0, m)}
    special = []
    sizes = Counter()
    for t in candidates(row, h):
        assert passes(boundary[m, m], t)
        if exceptional(row, h, t):
            special.append(t)
            continue
        left = t[0] <= h//2
        right = n-t[2] <= h//2
        # A near mark on one side leaves a full grid spacing on the other.
        # This excludes even hits on oppositely padded boundary triples.
        assert not left or n-t[2] >= h
        assert not right or t[0] >= h
        x_only = all(passes(boundary[x, 0], t) == passes(boundary[x, m], t)
                     for x in range(m+1))
        y_only = all(passes(boundary[0, y], t) == passes(boundary[m, y], t)
                     for y in range(m+1))
        assert x_only or y_only
        assert not left or x_only
        assert not right or y_only
        sizes['regular'] += 1
    if special:
        for x, y in product(range(m+1), repeat=2):
            f = boundary.get((x, y)) or top_signatures(row, h, x, y)
            for t in special:
                assert passes(f, t) == rule(row, h, t, x, y, True), (row, t, x, y)
    if row == 2:
        # All six baseline contributions on every interior diagonal point.
        pool = set(special)
        for a in range(1, 2*h):
            for b in (4*h, 8*h, 12*h):
                assert (a, b, n) in pool and (0, b, n-a) in pool
        for c in range(1, h+1):
            assert (1, 4*h, n-c) in pool
        # The middle positions have identical membership in top candidates.
        for a, b, z in special:
            for j in (4*h, 8*h, 12*h):
                assert (a, j, z) in pool
    print('Row', row, 'regular', sizes['regular'], 'exceptional', len(special))


def corner(row, k):
    """Signed correction at the maximum allowed value of both flanks."""
    if k == 0 or row in (1, 3):
        return 0
    h, g, sign = 2**k, 2**(k//2), (-1)**k
    if row == 2:
        return (3*k+12-sign)*h-11-(6 if k % 2 == 0 else 18)*g
    assert row == 4
    value = -(12*k+12+4*sign)*h-5-3*sign+(36 if k % 2 == 0 else 24)*g
    assert value % 6 == 0
    return value//6


def corner_proof():
    # capping the left distance at four is unaffected by maximal padding.
    change = dict(zip(cuts(8, 14, 0), cuts(16, 30, 0), strict=True))
    start = [initial(i, 8, 14, 0) for i in range(4)]
    seen = set().union(*start)
    queue = list(seen)
    edges = {}
    step = Step(8, 30, 0)
    while queue:
        s = queue.pop()
        source = tuple((l, r, ctx, change[t]) for l, r, ctx, t in s)
        edges[s] = Counter(step.transitions(source))
        for z in edges[s]:
            if z not in seen:
                seen.add(z)
                queue.append(z)
    tail = [Step(d, 14, 0) for d in (4, 2, 1)]

    @cache
    def terminal(i, s):
        if i == 3:
            return 1
        return sum(terminal(i+1, z) for z in tail[i].transitions(s))

    cols = [{s: terminal(0, s) for s in edges}]
    # (X^2-2)(X-2)^3(X-1)^2(X+1)(X+2)
    coeff = [-2, 0, 1]
    for root in (2, 2, 2, 1, 1, -1, -2):
        coeff = [u-root*v for u, v in zip([0]+coeff, coeff+[0])]
    for _ in range(9):
        cols.append({s: sum(n*cols[-1][z] for z, n in choices.items())
                     for s, choices in edges.items()})
    for s in edges:
        assert sum(a*col[s] for a, col in zip(coeff, cols, strict=True)) == 0
    assert len(edges) == 5327
    for i, initial_vector in enumerate(start):
        half = [family_count(i, k, 2**(k+1)-2, 0) for k in range(3)]
        half += [sum(n*col[s] for s, n in initial_vector.items()) for col in cols]
        for k, one_end in enumerate(half):
            assert count(i, k)+core_count(i, k)-2*one_end == corner(i+1, k)
    print('Corner recurrence verified on', len(edges), 'states')


def joint_count(row, k):
    """Number of profiles depending on both coordinates."""
    if k == 0 or row in (1, 3):
        return 0
    if row == 2:
        return 2**k*(3*k+12-(-1)**k)-17
    return -corner(row, k)


def edge_digits(k, c):
    """Row 2, the special triples at distance 1 on the left."""
    if k == 1:
        return c in (1, 2)
    if not 1 <= c < 2**k:
        return False
    if k % 2:
        return c % 4 != 3 and all(not (c >> i) & 1 for i in range(3, k, 2))
    return all(not (c >> i) & 1 for i in range(0, k, 2))


def joint(row, h, t):
    if h == 1 or not exceptional(row, h, t):
        return False
    if row == 4:
        return True
    a, _, last = t
    c = 16*h-last
    # A single threshold at either extreme of the diagonal uses one end.
    return (a > 0 and c > 0) or 1 < a+c < 2*h-1


def check_longest(row, h, longest):
    k = h.bit_length()-1
    assert sum(joint(row, h, t) for t in longest) == joint_count(row, k)
    if row == 2 and k:
        for c in range(1, h+1):
            assert ((1, 4*h, 16*h-c) in longest) == edge_digits(k, c)
        for a in range(1, 2*h):
            for b in (4*h, 8*h, 12*h):
                assert (a, b, 16*h) in longest and (0, b, 16*h-a) in longest


def direct_grid(row, h, check_signatures):
    """No dyadic projection. Compute each actual set via substring supports."""
    m, n = 2*h-2, end(row, h)
    w = word(row-1, h)
    grid = {}
    for x, y in product(range(m+1), repeat=2):
        v = w[m-x:m+n+1+y]
        found = {(i-x, j-x, k-x) for i, j, k in directly(v)}
        if check_signatures:
            sig, full = signatures(v, 0, 0)
            assert found == {(i-x, j-x, k-x) for i, j, k in combinations(range(len(v)), 3)
                             if sig[i] | sig[j] | sig[k] == full}
        if x:
            assert grid[x-1, y] <= found
        if y:
            assert grid[x, y-1] <= found
        grid[x, y] = found

    longest = grid[m, m]
    check_longest(row, h, longest)
    for t in longest:
        if exceptional(row, h, t):
            for (x, y), values in grid.items():
                assert (t in values) == rule(row, h, t, x, y), (row, h, t, x, y)
        else:
            assert (all((t in grid[x, 0]) == (t in grid[x, m]) for x in range(m+1))
                    or all((t in grid[0, y]) == (t in grid[m, y]) for y in range(m+1)))
    two_sided = sum(any((t in grid[x, 0]) != (t in grid[x, m]) for x in range(m+1))
                    and any((t in grid[0, y]) != (t in grid[m, y]) for y in range(m+1))
                    for t in longest)
    assert two_sided == joint_count(row, h.bit_length()-1)
    counts = {key: len(t) for key, t in grid.items()}
    for (x, y), z in counts.items():
        correction = z + counts[0, 0] - counts[x, 0] - counts[0, y]
        if x == y == m:
            assert correction == corner(row, h.bit_length()-1)
        if row == 2:
            if x and y and x+y >= m:
                assert correction > 0
            else:
                assert correction == 0
        if row == 4:
            assert correction <= 0
        if not x or not y:
            continue
        atom = z + counts[x-1, y-1] - counts[x-1, y] - counts[x, y-1]
        if row == 2:
            if x+y < m:
                assert atom == 0
            elif x+y == m:
                assert atom >= 6 and atom % 3 == 0
            else:
                assert atom in (0, -3)
        elif row == 4:
            assert atom == -int((4*h-1-x, 12*h, 20*h+1+y) in longest)
        else:
            assert atom == correction == 0
    return len(grid)


def regression(extended):
    cases = sum(direct_grid(row, h, h <= 4) for row in range(1, 5)
                for h in ((1, 2, 4, 8) if extended else (1, 2)))
    print('Whole-word set and mixed difference checks on', cases, 'distinct factors')
    if extended:
        for row in range(1, 5):
            for h in (16, 32):
                m = 2*h-2
                longest = {(a-m, b-m, c-m) for a, b, c in directly(word(row-1, h))}
                check_longest(row, h, longest)
            for k in (4, 5, 9):
                h = 2**k
                m = 2*h-2
                for x, y in ((1, m-1), (h-1, h-1), (m, m), (h, h//2)):
                    value = family_count(row-1, k, x, y)+core_count(row-1, k)
                    value -= family_count(row-1, k, x, 0) + family_count(row-1, k, 0, y)
                    if row == 2:
                        assert (value > 0 if x+y >= m else value == 0)
                    elif row == 4:
                        assert value <= 0
                    else:
                        assert value == 0
                    if x == y == m:
                        assert value == corner(row, k)
        print('48 further comparisons with the arbitrary-flank algorithm')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    args = parser.parse_args()
    for row in range(1, 5):
        finite_proof(row)
    corner_proof()
    regression(args.extended)
