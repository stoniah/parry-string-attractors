"""Shortest three-mark factors after one or more unit differences.

See delayed.md. Inputs are in outermost-first order. The bounds on p in
tests do not restrict the formula. The checks use zero-based indices.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Parry.factors import substitute, marks
from Parry.shortest import encode, witnesses, attracts
from PeriodDoubling.factors import attracting_pairs


def tight(v, u):
    """Shortest child of v, with outer parameters (u, u-1)."""
    text = '1'+substitute(v, u, u-1)
    return text[int(v[0] == '0'):len(text)-int(v[-1] == '0')]


def classify(outer, p, q, P, Q):
    """Return shortest length, number of words, and inner template code."""
    if not outer or not (p >= q+2 and q >= 1 and P > Q >= 1):
        raise ValueError('supply the nonempty list of unit levels and two more pairs')
    A = B = 1
    for u in outer:
        if u < 2:
            raise ValueError('outer entry u denotes (u, u-1) with u >= 2')
        A, B = u*A+B, (u-1)*A+B
    if p >= 2*q+2:
        n, interior, copies, code = p+2*q+4, 2, 2, '01'
    elif 2 in (P, Q):
        n, interior, copies, code = 2*p+2*q+5, 3, 1, '1001'
    else:
        n, interior, copies, code = 2*p+3*q+6, 4, 1, '010'
    return A*n-(A-B)*(interior+1), copies, code


def examples(outer, p, q, P, Q):
    length, copies, code = classify(outer, p, q, P, Q)
    x = q+1 if code == '010' else 0
    y = 0 if code == '1001' else q+1
    word = encode(p, q, code, x, y)
    for u in reversed(outer):
        word = tight(word, u)
    result = {word, word[::-1]}
    assert len(result) == copies and len(word) == length
    return result


def supports(w, side):
    """Support unions in the four trims, with one optional neighbor."""
    for a, b in product((0, 1), repeat=2):
        hit = {}
        for i in range(a, len(w)-b):
            lo = i-int('L' in side and a and w[i-1] != w[i])
            for j in range(i, len(w)-b):
                hi = j+int('R' in side and b and w[j+1] != w[j])
                u = w[i:j+1]
                hit[u] = hit.get(u, 0) | ((2 << hi)-(1 << lo))
        yield from set(hit.values())


def valid(masks, positions):
    mark = sum(1 << i for i in positions)
    return all(r & mark for r in masks)


def has_pair(v):
    """Test whether any tight unit image has a two-position attractor.
    Precondition: v contains both letters and avoids 11.
    """
    for side in (('L', 'R') if v[0] == v[-1] else ('LR',)):
        masks = sorted(set(supports(v, side)), key=int.bit_count)
        for i, x in enumerate(v):
            if x == '0':
                options = (1 << len(v))-1
                for mask in masks:
                    if not (mask >> i) & 1:
                        options &= mask
                if options:
                    return True
    return False


def image_tests(limit):
    count = 0
    negatives = 0
    for n in range(2, limit+1):
        for v in map(''.join, product('01', repeat=n)):
            if '11' in v or '1' not in v:
                continue
            predicted = has_pair(v)
            negatives += int(not predicted)
            for u in (2, 3):
                assert bool(attracting_pairs(tight(v, u), 0, 0)) == predicted, (v, u)
            count += 1
    print('Tight image tests', count, 'parents with', negatives, 'negative', flush=True)


def inner(limit):
    """Verify the indicated orientations of the short nonconstant cases."""
    total = 0
    for p in range(3, limit+1):
        for q in range(1, p-1):
            bound = p+2*q+4 if p >= 2*q+2 else 2*p+3*q+6
            for code in ('01', '101', '001', '0001', '010', '0101', '0010'):
                for a, b in product(range(p+1), repeat=2):
                    w = encode(p, q, code, a, b)
                    if len(w) > bound:
                        continue
                    if code == '01' and a < q and b > q and p >= 2*q+2:
                        assert (a, b) == (0, q+1)
                        continue
                    if code == '010' and min(a, b) > q:
                        assert a == b == q+1
                        continue
                    pair = witnesses(p, q, code, a, b)
                    side = 'R' if code == '010' and b > q else 'L'
                    assert pair and valid(supports(w, side), [i-1 for i in pair]), (w, side, pair)
                    total += 1
    print('Inner certificates', total, flush=True)


def lift_tests(limit):
    """Enumerate all allowed R pairs and every choice of outer flanks."""
    words = lifts = 0
    for n in range(2, limit+1):
        for v in map(''.join, product('01', repeat=n)):
            if '11' in v or '01' not in v:
                continue
            masks = set(supports(v, 'R'))
            ps = [(i, j) for i in range(n) for j in range(i+1, n)
                  if valid(masks, (i, j))]
            for u in (2, 3):
                if not attracting_pairs(v, 0, 0):
                    assert not attracting_pairs(tight(v, u), 0, 0)
                for a, b in product(range(u+1), repeat=2):
                    if (a == u and v[0] == '1') or (b == u and v[-1] == '1'):
                        continue
                    C = v[int(a == u):n-int(b == u)]
                    if set(C) != {'0', '1'}:
                        continue
                    w = encode(u, u-1, C, a, b)
                    nodes = [i for i, x in enumerate(w) if x == '1']
                    needed = set(supports(w, 'R'))
                    for pair in ps:
                        pos = []
                        for i in pair:
                            j = i-int(a == u)
                            assert j >= 0
                            pos.append(nodes[j]+int(v[i] == '0'))
                        assert valid(needed, pos), (v, w, pair, pos)
                        lifts += 1
                    words += 1
    print('Child words and lifted pairs', words, lifts, flush=True)


def tail_windows(seq, cap):
    """Full language of length cap for seq followed by constant (2,1)."""
    x, y = '0', '1'
    depth = 0
    while min(len(x), len(y)) < cap:
        p, q = seq[depth] if depth < len(seq) else (2, 1)
        x, y = x*p+y, x*q+y
        depth += 1
    text = x+x+y+x
    return {text[i:i+cap] for i in range(len(text)-cap+1)}


def direct(big):
    runs = [([2], 4, 1, 4, 3), ([2], 3, 1, 2, 1), ([2], 3, 1, 3, 1)]
    if big:
        runs += [([2], 5, 1, 5, 1), ([2], 6, 2, 4, 2), ([3], 4, 2, 4, 2),
                 ([2, 2], 4, 1, 2, 1), ([2, 2], 3, 1, 3, 1),
                 ([3, 2], 4, 1, 4, 3), ([2, 3], 4, 1, 4, 3)]
    total = 0
    for outer, p, q, P, Q in runs:
        expected = examples(outer, p, q, P, Q)
        cap = len(next(iter(expected)))
        seq = [(u, u-1) for u in outer] + [(p, q), (P, Q)]
        words = tail_windows(seq, cap)
        for n in range(cap, 2, -1):
            bad = {w for w in words if not attracting_pairs(w, 0, 0)}
            assert bad == (expected if n == cap else set()), (seq, n, bad, expected)
            for w in bad:
                assert len(marks(w)) == 3 and attracts(w, marks(w))
            total += len(words)
            words = {w[:-1] for w in words}
        print('Direct', seq, cap, len(expected), flush=True)
    print('Parameter and factor cases', total, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    direct(big)
    image_tests(15 if big else 7)
    inner(10 if big else 5)
    lift_tests(8 if big else 5)
