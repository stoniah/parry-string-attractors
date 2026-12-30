"""Closed counts on iterated T expansions. See tight.md."""
from argparse import ArgumentParser
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Parry.delayed import supports, tight, valid
from PeriodDoubling.factors import attracting_pairs


def initial(v):
    pairs = attracting_pairs(v, 0, 0)
    out = []
    for side in ('', 'L', 'R', 'LR'):
        masks = set(supports(v, side))
        out.append(sum(valid(masks, (i-1, j-1)) for i, j in pairs))
    return tuple(out)


def count(v, levels):
    """Expand from the inside out. The first entry acts first."""
    if not levels or min(levels) < 2 or set(v) != {'0', '1'} or '11' in v:
        raise ValueError('require positive depth, u >= 2, both letters and no 11')
    U, K = prod(levels), 2**len(levels)
    if v.count('1') == 1 and '1' in (v[0], v[-1]):
        if len(v) == 2:
            return (U//levels[0]) * ((K//2)*(levels[0]-1)+1)
        return (len(v)-2)*(K//2)*(U+1)
    c, l, r, b = initial(v)
    L = U if v[0] == '0' else K
    R = U if v[-1] == '0' else K
    both = int(v[0] != v[-1])
    return U*K*c+L*(l-c)+R*(r-c)+both*(b-l-r+c)


def certificates(w, sides):
    masks = set(supports(w, sides))
    return {(i, j) for i, x in enumerate(w) for j, y in enumerate(w)
            if x == '0' and y == '1' and valid(masks, (i, j))}


def transfer(v, u):
    """Check actual mark locations in all four trims as well as ordinary pairs."""
    w = tight(v, u)
    parent = {s: certificates(v, s) for s in ('', 'L', 'R', 'LR')}
    starts = []
    pos = int(v[0])
    for letter in v:
        starts.append(pos)
        pos += u+1-int(letter)
    for sides in (None, '', 'L', 'R', 'LR'):
        out = set()
        for t, following in product(range(1, u+1), (False, True)):
            left = following if v[0] == '0' else t == u
            right = not following if v[-1] == '0' else t == 1
            keep = 'LR' if sides is None else sides
            key = 'L'*(left and 'L' in keep)+'R'*(right and 'R' in keep)
            for i, j in parent[key]:
                out.add((starts[i]+t-1, starts[j]-1+u*following))
        if sides is None:
            actual = {(i-1, j-1) if w[i-1] == '0' else (j-1, i-1)
                      for i, j in attracting_pairs(w, 0, 0)}
        else:
            actual = certificates(w, sides)
        assert out == actual, (v, u, sides, out ^ actual)


def checks(limit):
    total = transfers = 0
    for n in range(2, limit+1):
        for v in map(''.join, product('01', repeat=n)):
            if '1' not in v or '11' in v:
                continue
            if v.count('1') > 1 or v[0] == v[-1] == '0':
                for u in (2, 3):
                    transfer(v, u)
                    transfers += 5
            for levels in ((2,), (3,), (2, 2), (3, 2), (2, 3)):
                w = v
                for u in levels:
                    w = tight(w, u)
                expected = len(attracting_pairs(w, 0, 0))
                assert count(v, levels) == expected, (v, levels, expected)
                total += 1
    print('Iterated count checks', total)
    print('Pair transfer tests', transfers)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    checks(11 if parser.parse_args().extended else 5)
