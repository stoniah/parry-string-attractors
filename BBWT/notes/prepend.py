"""Read letters right to left. Emit indels for the exact BBWT after each letter.

All text positions are negative, relative to a fixed right endpoint zero.
The public edit positions are ordinary zero-based output indices.
See suffix-paths.md. Python dictionaries are used for interning and lookup.
"""
from functools import cmp_to_key
from heapq import merge

from cycle_rank import Index, first


class ReverseText:
    def __init__(self):
        self.data = []

    def __getitem__(self, i):
        assert i < 0
        return self.data[-1-i]


class OnlineKeys(Index):
    """Reuse only the comparison routines from the static interval index."""
    def __init__(self):
        self.text = ReverseText()
        self.n = 0  # fixed right endpoint
        self.names = []
        self.levels = []
        self.blocks = {}
        self.skey = cmp_to_key(self._ordinary)

    def _ordinary(self, i, j):
        if i == j:
            return 0
        return -1 if self.less((i, 0), (j, 0)) else 1

    def extend(self, c):
        self.text.data.append(c)
        i = -len(self.text.data)
        p = 1
        for k in range((-i).bit_length()):
            if k == len(self.levels):
                self.levels.append([])
                self.names.append({})
            prev = self.levels[k-1]
            pair = c if not k else (prev[-1], prev[-1-p//2])
            names = self.names[k]
            self.levels[k].append(names.setdefault(pair, len(names)))
            p *= 2
        p = 1
        while p <= -i:
            if i % p == 0:
                if p == 1:
                    self.blocks[i, p] = [i]
                else:
                    s = p//2
                    self.blocks[i, p] = list(merge(self.blocks[i, s],
                                                   self.blocks[i+s, s], key=self.skey))
            p *= 2
        return i

    def lce(self, i, j, limit):
        h = 0
        for k in range(limit.bit_length()-1, -1, -1):
            t = self.levels[k]
            if h+(1 << k) <= limit and t[-(1 << k)-i-h] == t[-(1 << k)-j-h]:
                h += 1 << k
        return h

    def _pieces(self, x, y):
        while x < y:
            p = min(x & -x, 1 << ((y-x).bit_length()-1))
            yield x, p
            x += p

    def _count(self, x, p, q, depth=None):
        rows = self.blocks[x, p]
        m = depth if depth else -x+1
        a = first(p, lambda j: self._suffix(rows[j], q, m) >= 0)
        if depth is None:
            return a
        return first(p, lambda j: self._suffix(rows[j], q, m) > 0)-a

    def _starts(self, left, right, q, h):
        def extreme(x, p, last):
            while p > 1:
                p //= 2
                if bool(self._count(x+p*last, p, q, h)) == last:
                    x += p
            return x

        hits = []
        for x, p in self._pieces(left, right):
            m = self._count(x, p, q, h)
            if m:
                hits.append((x, p, m))
        if hits:
            return (sum(m for _, _, m in hits), extreme(*hits[0][:2], False),
                    extreme(*hits[-1][:2], True))
        return 0, None, None

    def count(self, factor, q, inclusive=False, span=None):
        """Count rotations below (or at) q with source starts in span."""
        l, r = factor
        x, y = span or factor
        total = sum(self._count(i, p, q) for i, p in self._pieces(x, y))
        for k in range((r-l).bit_length()):
            h = 1 << k
            m, a, b = self._starts(max(x, r-2*h+1), min(y, r-h+1), q, h)
            if not m:
                continue
            step = (b-a)//(m-1) if m > 1 else 0

            def below(test):
                v = test(a)
                if v == test(b):
                    return m if v else 0
                t = first(m, lambda j: test(a+j*step) != v)
                return t if v else m-t

            total -= below(lambda i: self._suffix(i, q, -i+1) < 0)
            total += below(lambda i: self.compare((i, l, r), q) < int(inclusive))
        return total

    def between(self, factor, low, high, span=None):
        a, b = span or factor
        if self.count(factor, low, True, (a, b)) == self.count(factor, high, False, (a, b)):
            return
        if b-a == 1:
            yield (a, *factor)
        else:
            mid = (a+b)//2
            yield from self.between(factor, low, high, (a, mid))
            yield from self.between(factor, low, high, (mid, b))


# AVL tree of explicitly stored rotations. Index ties by descriptor.
def height(t):
    return t[3] if t else 0


def size(t):
    return t[4] if t else 0


def node(q, a, b):
    return q, a, b, 1+max(height(a), height(b)), 1+size(a)+size(b)


def balance(q, a, b):
    if height(a) > height(b)+1:
        u, x, y = a[:3]
        if height(x) >= height(y):
            return node(u, x, node(q, y, b))
        return node(y[0], node(u, x, y[1]), node(q, y[2], b))
    if height(b) > height(a)+1:
        u, x, y = b[:3]
        if height(y) >= height(x):
            return node(u, node(q, a, x), y)
        return node(x[0], node(q, a, x[1]), node(u, x[2], y))
    return node(q, a, b)


def toggle(t, row, compare):
    if not t:
        return node(row, None, None)
    q, a, b = t[:3]
    if q == row:
        if not a or not b:
            return a or b
        u = b
        while u[1]:
            u = u[1]
        return balance(u[0], a, toggle(b, u[0], compare))
    if (compare(row, q), row) < (0, q):
        return balance(q, toggle(a, row, compare), b)
    return balance(q, a, toggle(b, row, compare))


def rank(t, row, compare):
    ans = 0
    while t:
        if compare(t[0], row) < 0:
            ans += 1+size(t[1])
            t = t[2]
        else:
            t = t[1]
    return ans


def report(t, low, high, compare):
    if t:
        q, a, b = t[:3]
        left, right = compare(low, q) < 0, compare(q, high) < 0
        if left:
            yield from report(a, low, high, compare)
        if left and right:
            yield q
        if right:
            yield from report(b, low, high, compare)


def letters(f):
    a, b = f
    return ((x, a, b) for x in range(a, b))


class Prepend:
    def __init__(self):
        self.keys = OnlineKeys()
        self.stack = []
        self.small_age = set()
        self.tree = None
        self.reports = 0

    def _toggle(self, f):
        for row in letters(f):
            self.tree = toggle(self.tree, row, self.keys.compare)

    def _report(self, low, high):
        yield from report(self.tree, low, high, self.keys.compare)
        for f in self.small_age:
            yield from self.keys.between(f, low, high)

    def _positions(self, marked, extra, other):
        """Rank marked rows in helpers + extra cycle + sorted other rows."""
        keys = self.keys
        out = []
        prev = None
        for row in sorted(marked, key=cmp_to_key(keys.compare)):
            if prev is None or keys.compare(prev, row):
                t = rank(self.tree, row, keys.compare)
                t += sum(keys.count(f, row) for f in self.small_age)
                if extra:
                    t += keys.count(extra, row)
                t += first(len(other), lambda j: keys.compare(other[j], row) >= 0)
            i, l, r = row
            out.append((t, keys.text[i-1 if i != l else r-1]))
            prev = row
            t += 1
        return out

    def push(self, c):
        """Return (deletions in decreasing order, insertions in increasing order).

        Each operation gives a position and the affected character.
        """
        keys = self.keys
        i = keys.extend(c)
        parent = (i, i+1)
        popped = []
        while self.stack and keys.less(parent, self.stack[-1]):
            f = self.stack.pop()
            popped.append(f)
            parent = (i, f[1])
            if f in self.small_age:
                self.small_age.remove(f)
            else:
                self._toggle(f)
        old = []
        heavy = None
        light = []
        if popped:
            heavy = a, k = max(popped, key=lambda ab: ab[1]-ab[0])
            light = sorted((row for f in popped if f != heavy for row in letters(f)),
                           key=cmp_to_key(keys.compare))
            width = 1 << (((-i).bit_length()-1)//3)
            discard = {a} | set(range(max(a, k-width+1), k))
            if k-a > width:
                low, high = (k-width, *parent), (k-width, *heavy)
                for j, b, e in self._report(low, high):
                    self.reports += 1
                    # Match backwards from the shifted helper endpoint.
                    end = j+width
                    d = first(k-a+1, lambda t: t > k-a or keys._raw(
                        k-t, t, (b+(end-b-t) % (e-b), b, e)) != 0)-1
                    assert width <= d <= k-a
                    discard.add(k-d)
            old = light+[(x, a, k) for x in discard]
        new = [(x, *parent) for x, _, _ in old]+[(i, *parent)]
        deletions = self._positions(old, heavy, light)[::-1]
        insertions = self._positions(new, parent, [])
        self.stack.append(parent)
        self.small_age.add(parent)
        for f in list(self.small_age):
            if f[0]-i+1 >= f[1]-f[0]:
                self.small_age.remove(f)
                self._toggle(f)
        return deletions, insertions
