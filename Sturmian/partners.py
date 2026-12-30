"""Linear-time grouping of all minimum pairs of a nonunary Sturmian factor.

The API uses one-based positions. See partners.md for the proof.
"""
from collections import defaultdict

from .pairs import describe, edge, groups


def _terminal(params, left, right):
    a, b, g, m = params
    step = g+1
    n = a+1+(m-1)*step+b

    def inside(i, segment):
        lo, hi, count = segment
        return lo <= i <= hi+(count-1)*step and (i-lo) % step <= hi-lo

    table = []
    for tag in range(4):
        # Only the tested position contributes, so we can enable both letters.
        l = 3*int(bool(tag & 1)) if left else -1
        r = 3*int(bool(tag & 2)) if right else -1
        tests = list(groups(*params, l, r))
        if table:
            assert len(tests) == width
        width = len(tests)
        table.append([sum(1 << j for j, test in enumerate(tests)
                          if any(inside(i, s) for s in test))
                      for i in range(n)])
    return table, (1 << width)-1


def _signatures(word):
    levels, terminal = describe(word)
    stack = []
    left = right = False
    for a, b, d in levels:
        projection = [None]*len(word)
        parent = []
        start = 0
        for i in range(len(word)+1):
            if i < len(word) and word[i] == '0':
                continue
            if i-start == d+1:
                for j in range(start, i):
                    projection[j] = (len(parent), 1, j-start+1)
                parent.append('1')
            if i < len(word):
                projection[i] = (len(parent), 0, 1)
                parent.append('0')
            start = i+1
        stack.append((left, right, a, b, d, projection))
        left, right = left or a < d, right or b < d
        word = ''.join(parent)

    table, full = _terminal(terminal, left, right)
    for left, right, a, b, d, projection in reversed(stack):
        child = [[None]*len(projection) for _ in range(4)]
        for tag in range(4):
            l = 3*int(bool(tag & 1)) if left else -1
            r = 3*int(bool(tag & 2)) if right else -1
            for i, record in enumerate(projection):
                if record is None:
                    continue
                pos, letter, t = record
                x = edge(a, d, l, d+2-t)
                y = edge(b, d, r, t)
                new = int(x > 0 and x & (1 << letter) != 0)
                new += 2*int(y > 0 and y & (1 << letter) != 0)
                child[tag][i] = table[new][pos]
        table = child
    return table[0], full


def rectangles(w):
    """Return disjoint products of zero and one positions. Union = all pairs.

    The input promise is a binary Sturmian factor containing both letters.
    Each returned row collects exactly the zeros with that partner set.
    """
    if set(w) != {'0', '1'}:
        raise ValueError('expected both letters')
    oriented = w.translate(str.maketrans('01', '10')) if '11' in w else w
    masks, full = _signatures(oriented)
    zeros, ones = defaultdict(list), defaultdict(list)
    for i, (letter, mask) in enumerate(zip(w, masks), 1):
        if mask is not None:
            (zeros if letter == '0' else ones)[mask].append(i)
    rows = defaultdict(list)
    for z, positions in zeros.items():
        neighbors = tuple(o for o in ones if z | o == full)
        if neighbors:
            rows[neighbors].extend(positions)
    return [(xs, [y for o in neighbors for y in ones[o]])
            for neighbors, xs in rows.items()]


def enumerate_pairs(w):
    """Linear preparation, then constant delay per attracting pair."""
    for zeros, ones in rectangles(w):
        for x in zeros:
            for y in ones:
                yield x, y
