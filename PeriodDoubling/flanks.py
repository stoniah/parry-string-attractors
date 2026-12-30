"""Count all smallest attractors of D[start..start+length-1]. See flanks.md.

Python 3.11+, standard library only. Positions in D are one-based.
Family indices in the Python functions run from 0 to 3.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import product

from factors import SEEDS, bit, minimum, reduced, smallest_pairs
from triple_counts import START, count
from triples import third_choices


def pads(d, x, y):
    """Only the first padding of each distinct parent window is needed,
    together with the half-grid threshold for singleton tests.
    """
    return product(sorted({0, d//2, (x+1) % d}), sorted({0, d//2, (y+1) % d}))


def cuts(d, x, y):
    """Half-open cells in [0,d). Include the right endpoint as sentinel."""
    return sorted({0, 1, d//2, d//2+1, (-x-1) % d, (y+2) % d, d})


def top_tests(row, h, x, y):
    """Return cell representatives and support masks at spacing h >= 2."""
    p = START[row]
    w = SEEDS[row]
    z = p+len(w)-1
    parent = '0'+w+'0'
    starts = cuts(h, x, y)[:-1]
    pos = [q*h+r for q in range(p, z) for r in starts] + [z*h]
    tests = {}
    for a, b in pads(h, x, y):
        lo = p+(a-x+h-1)//h
        hi = z+(y-b)//h
        for i in range(lo, hi+1):
            for j in range(i, hi+1):
                v = parent[i-p+1:j-p+2]
                if '0' not in v or (v == '0' and h >= 4 and max(a, b) < h//2):
                    continue
                left = bisect_left(pos, h*i-a)
                right = bisect_right(pos, h*j+b)
                key = v, a, b
                tests[key] = tests.get(key, 0) | ((1 << right) - (1 << left))
    masks = []
    for r in sorted(set(tests.values()), key=int.bit_count):
        if not any(t & r == t for t in masks):
            masks.append(r)
    return pos, masks


def initial(row, h, x, y):
    """Count surviving top triples, grouped by the types of their cells."""
    p = START[row]
    z = p+len(SEEDS[row])-1
    pos, masks = top_tests(row, h, x, y)
    marks = []
    for m in pos:
        q, r = divmod(m, h)
        ctx = tuple(bit(i) for i in range(q-2, q+4))
        marks.append((min(q-p, 4), min(z-q, 4), ctx, r))
    out = Counter()
    for i, j, choices in third_choices(pos, masks):
        while choices:
            low = choices & -choices
            k = low.bit_length()-1
            out[tuple(sorted((marks[i], marks[j], marks[k])))] += 1
            choices -= low
    return out


class Step:
    """One refinement from spacing 2d to d, including all tests at d."""

    def __init__(self, d, x, y):
        self.d, self.x, self.y = d, x, y
        new = cuts(d, x, y)
        old = cuts(2*d, x, y)
        self.sub = {}
        for r, stop in zip(old, old[1:]):
            offset = (r//d)*d
            assert r-offset in new and stop-offset in new
            self.sub[r] = [a for a in new[:-1] if r <= a+offset < stop]
        self.tests = [(size, a, b) for a, b in pads(d, x, y) for size in (1, 3)
                      if size == 3 or d == 2 or (d >= 4 and max(a, b) >= d//2)]
        self.full = (1 << len(self.tests))-1
        self.scores = {}
        self.children = {}

    def score(self, mark):
        if mark in self.scores:
            return self.scores[mark]
        left, right, ctx, r = mark
        d = self.d
        value = 0
        for k, (size, a, b) in enumerate(self.tests):
            for i in range(1-size, 2):
                j = i+size-1
                if (d*i-a <= r <= d*j+b and d*(left+i)+self.x >= a
                        and d*(right-j)+self.y >= b and not any(ctx[i+2:j+3])):
                    value |= 1 << k
                    break
        self.scores[mark] = value
        return value

    def refine(self, mark):
        if mark in self.children:
            return self.children[mark]
        left, right, ctx, r = mark
        e = r//self.d
        # The new quotient is 2q+e. Its six-letter context is local.
        seq = tuple(0 if i % 2 else 1-ctx[2+i//2] for i in range(e-2, e+4))
        options = [(min(4, 2*left+e), min(4, 2*right-e), seq, u) for u in self.sub[r]]
        out = [(z, self.score(z)) for z in options]
        self.children[mark] = out
        return out

    def transitions(self, state):
        a, b, c = state
        first, second, third = self.refine(a), self.refine(b), self.refine(c)
        for i, s in first:
            for j, t in second:
                for k, u in third:
                    if s | t | u == self.full:
                        yield tuple(sorted((i, j, k)))

    def advance(self, counts):
        nxt = Counter()
        for state, n in counts.items():
            for z in self.transitions(state):
                nxt[z] += n
        return nxt


def family_count(row, k, x, y):
    if k < 0 or row not in range(4):
        raise ValueError('require k >= 0 and row in 0..3')
    d = 1 << k
    if not (0 <= x <= 2*d-2 and 0 <= y <= 2*d-2):
        raise ValueError('flank length outside the family')
    if k == 0:
        return count(row, 0)
    v = initial(row, d, x, y)
    while d > 1:
        d //= 2
        v = Step(d, x, y).advance(v)
    return sum(v.values())


def minimum_count(start, length):
    """Number of distinct minimum-cardinality string attractors."""
    size = minimum(start, length)
    if size == 1:
        return length
    if size == 2:
        return len(smallest_pairs(start, length))
    w, a, b, h, first = reduced(start, length)
    for i, j in product(range(a+1), range(b+1)):
        seed = w[i:len(w)-j]
        if seed in SEEDS:
            x = h*(first+i)-start
            y = length-1-(len(seed)-1)*h-x
            return family_count(SEEDS.index(seed), h.bit_length()-1, x, y)
    raise AssertionError('missing exceptional seed')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('length', type=int)
    args = parser.parse_args()
    print('Minimum size', minimum(args.start, args.length))
    print('Number of smallest sets', minimum_count(args.start, args.length))
