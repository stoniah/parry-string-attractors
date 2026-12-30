"""All two-position string attractors on finite Sturmian factors.

See README.md. Python 3.11+, standard library. The output pair lists the
zero mark first, then the one mark. Positions are one-based in the input.
"""
from itertools import product

# -1 means no deletion. 0 requires an ordinary hit after deletion.
# Bits 1 and 2 allow an adjacent mark on 0 and 1 respectively.
NONE = -1


def edge(a, d, state, distance):
    """Parent trim type at one end. Distance is one at the near zero."""
    if a == d+1:
        return NONE if state < 0 else int(bool(state & 2))
    if state < 0:
        return NONE if a == d else 2*int(distance <= a+1)
    return int(bool(state & 2) and a == d) + 2*int(distance <= a+(state & 1))


def choices(a, b, d, left, right):
    """Return offset intervals (half-open), each with one parent state."""
    lo = a+1 if left < 0 else a+(left & 1)
    hi = b+1 if right < 0 else b+(right & 1)
    cuts = sorted({1, d+2, *[x for x in (d+2-lo, hi+1) if 1 < x < d+2]})
    for start, stop in zip(cuts, cuts[1:]):
        yield start, stop, (edge(a, d, left, d+2-start), edge(b, d, right, start))


def groups(a, b, r, m, left, right):
    """Tests at a periodic leaf. Each test is a union of progressions
    (start, end, copies) with inclusive endpoints and step r+1.
    """
    step = r+1
    n = a+1+(m-1)*step+b

    def add(mask, start, end, copies, before, after):
        # before and after encode the labels of the two neighboring
        # positions as bits, or 0 if outside the original word.
        l = start-int(bool(before & L))
        h = end+int(bool(after & R))
        mask.append((l, h, copies))

    for dropL, dropR in product(range(1+(left >= 0)), range(1+(right >= 0))):
        L, R = (left if dropL else 0), (right if dropR else 0)
        f = int(dropL and not a)
        g = m-1-int(dropR and not b)
        if f > g:
            if dropL+dropR < n:
                mask = []
                add(mask, dropL, n-1-dropR, 1, 2 if not a else 1, 2 if not b else 1)
                yield tuple(mask)
            continue
        x = r if f else a-dropL
        y = r if g != m-1 else b-dropR
        longest = max(x, y, r if f < g else 0)
        if longest:
            mask = []
            if x == longest:
                add(mask, dropL, dropL+x-1, 1, 2 if not a else 1, 2)
            if f < g and r == longest:
                add(mask, a+f*step+1, a+f*step+r, g-f, 2, 2)
            if y == longest:
                add(mask, n-dropR-y, n-dropR-1, 1, 2, 2 if not b else 1)
            yield tuple(mask)

        # The same available padding lengths hold throughout each group.
        spans = [(f, 1, x, y if f == g else r)]
        if g > f:
            spans.append((g, 1, r, y))
        if g > f+1:
            spans.append((f+1, g-f-1, r, r))
        for l, h in product(sorted({0, x+1, r+1}), sorted({0, y+1, r+1})):
            mask = []
            for i, size, availL, availR in spans:
                if availL < l or availR < h:
                    continue
                pos = a+i*step
                before = 1 if l < (r if i else a) else 2 if i else 0
                after = 1 if h < (r if i < m-1 else b) else 2 if i < m-1 else 0
                add(mask, pos-l, pos+h, size, before, after)
            if mask:
                yield tuple(mask)


def leaf(a, b, r, m, left, right):
    """Disjoint Cartesian products of cells for the marked zero and one."""
    step = r+1
    n = a+1+(m-1)*step+b
    tests = tuple(sorted(set(groups(a, b, r, m, left, right))))
    nodes = (a, a, m)
    qs, rs = {0, (n+step-1)//step}, {0, step}

    def split(t):
        q, s = divmod(t, step)
        qs.add(q)
        rs.add(s)
        if s:
            qs.add(q+1)

    split(n)
    for mask in (*tests, (nodes,)):
        for i, j, count in mask:
            split(i)
            split(j+(count-1)*step+1)

    def contains(z, segment):
        i, j, count = segment
        return i <= z <= j+(count-1)*step and (z-i) % step <= j-i

    bins = ([], [])
    qs, rs = sorted(qs), sorted(rs)
    for (q, q1), (s, s1) in product(zip(qs, qs[1:]), zip(rs, rs[1:])):
        z = q*step+s
        if z >= n:
            continue
        signature = sum(1 << k for k, mask in enumerate(tests)
                        if any(contains(z, seg) for seg in mask))
        bins[int(contains(z, nodes))].append((signature, (q, q1, s, s1)))
    full = (1 << len(tests))-1
    for x, u in bins[0]:
        for y, v in bins[1]:
            if x | y == full:
                yield u, v


def size(cell):
    q, q1, s, s1 = cell
    return (q1-q)*(s1-s)


def position(cell, index, step):
    q, _, s, s1 = cell
    i, j = divmod(index, s1-s)
    return (q+i)*step+s+j


def describe(w):
    """Extract the list of reductions and the final leaf in linear time.
    The input promise is a nonunary factor of a Sturmian word without 11.
    """
    levels = []
    while True:
        a, *gaps, b = map(len, w.split('1'))
        m = 1+len(gaps)
        if not gaps or min(gaps) == max(gaps):
            return levels, (a, b, gaps[0] if gaps else 1, m)
        d = min(gaps)
        if d < 1 or max(a, b, max(gaps)) > d+1:
            raise ValueError('not a legal Sturmian decomposition')
        levels.append((a, b, d))
        w = '1'*(a > d)+'0'+''.join(('1' if x > d else '')+'0' for x in gaps)+'1'*(b > d)


class Index:
    """Count or select any pair without expanding a tree of choices."""

    def __init__(self, levels, terminal, flip=False):
        self.levels = levels
        self.terminal = terminal
        self.flip = flip
        self.layers = []
        states = {(NONE, NONE)}
        for a, b, d in levels:
            graph = {s: tuple(choices(a, b, d, *s)) for s in states}
            self.layers.append(graph)
            states = {t for edges in graph.values() for _, _, t in edges}
        self.cells = {s: tuple(leaf(*terminal, *s)) for s in states}
        self.counts = [{s: sum(size(u)*size(v) for u, v in cs) for s, cs in self.cells.items()}]
        for graph in reversed(self.layers):
            nxt = self.counts[-1]
            self.counts.append({s: sum((j-i)*nxt[t] for i, j, t in edges)
                                for s, edges in graph.items()})
        self.counts.reverse()
        self.count = self.counts[0][NONE, NONE]

    @classmethod
    def from_word(cls, w):
        if set(w) != {'0', '1'}:
            raise ValueError('expected both binary letters')
        flip = '11' in w
        if flip:
            w = w.translate(str.maketrans('01', '10'))
        return cls(*describe(w), flip=flip)

    def select(self, index):
        """Zero-based choice number. Position order is (zero, one)."""
        if not 0 <= index < self.count:
            raise IndexError(index)
        state = (NONE, NONE)
        path = []
        for k, graph in enumerate(self.layers):
            for i, j, child in graph[state]:
                weight = self.counts[k+1][child]
                if index < (j-i)*weight:
                    offset, index = divmod(index, weight)
                    path.append(i+offset)
                    state = child
                    break
                index -= (j-i)*weight
        a, b, r, m = self.terminal

        def prefix(pos):
            ones = min(m, (pos+r-a)//(r+1)) if pos > a else 0
            return pos-ones, ones

        for u, v in self.cells[state]:
            if index < size(u)*size(v):
                first, second = divmod(index, size(v))
                zero = prefix(position(u, first, r+1))
                one = prefix(position(v, second, r+1))
                break
            index -= size(u)*size(v)

        # Each coordinate stores (number of zeros, number of ones) before
        # a mark. The parent zero maps to the child one, and conversely.
        for (a, _, d), t in zip(reversed(self.levels), reversed(path)):
            cut = max(0, d-a)
            z, o = zero
            j, k = one
            zero = (d*j+k-cut+t-1, j)
            one = (d*z+o-cut+d, z)
        answer = sum(zero)+1, sum(one)+1
        return answer[::-1] if self.flip else answer


def standard(directive, start=0, stop=None):
    """Build on [start, stop) of sigma_d1 ... sigma_dk(0), with
    sigma_d(0) = 0^d 1 and sigma_d(1) = 0. No word expansion.
    The input interval must contain both letters. d_i >= 1.
    """
    levels = []
    sizes = [(1, 0, 0)]
    for d in reversed(directive):
        if d < 1:
            raise ValueError('positive entries required')
        n, ones, last = sizes[-1]
        sizes.append((n+d*(n-ones), n-ones, 1-last))

    def rank(k):
        if k == n:
            return ones
        if k == n-1:
            return ones-last
        return (k+1)*ones//n

    def select(j):
        # Position of the j-th one, with occurrence numbers starting at 1.
        return j*n//ones-1 if j < ones else n-2+last

    if stop is None:
        stop = sizes[-1][0]
    if not 0 <= start < stop <= sizes[-1][0]:
        raise ValueError('invalid half-open interval')
    for d in directive:
        n, ones, last = sizes.pop()
        first, end = rank(start)+1, rank(stop)
        m = end-first+1
        if not m or stop-start == m:
            raise ValueError('use a single mark on unary words')
        i, j = select(first), select(end)
        a, b = i-start, stop-j-1
        if m == 1:
            return Index(levels, (a, b, 1, m))
        extra = j-i-(m-1)*(d+1)
        if extra in (0, m-1):
            return Index(levels, (a, b, d+int(extra > 0), m))
        assert 0 < extra < m-1
        levels.append((a, b, d))
        start = i-d*first-int(a > d)
        stop = j-d*end+1+int(b > d)
    raise ValueError('use a single mark on unary words')


def fibonacci(start, stop):
    """Index the nonunary interval [start, stop) in 0100101001001..."""
    prev, length, k = 1, 1, 0
    while length < stop:
        prev, length, k = length, length+prev, k+1
    return standard([1]*k, start, stop)
