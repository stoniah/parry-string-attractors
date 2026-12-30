"""Finite suffix selection for arbitrary intervals in cut-index.md.

This reference uses a rebuild backend for ordinary SA and IPM. Views expire
on substitution. Suffix array positions are absolute. BBWT views use relative positions.
"""
from functools import cmp_to_key
from math import isqrt

from cut_index import CutIndex, Rebuild, Records, first
from cycle_rank import Index


def trim(ap, keep):
    """Restrict a progression to a monotone predicate in either direction."""
    if not ap:
        return ap
    if keep(ap[0]):
        return ap[:first(len(ap), lambda j: not keep(ap[j]))]
    return ap[first(len(ap), lambda j: keep(ap[j])):]


class LocalArrays:
    def __init__(self, text):
        self.s = Rebuild(text)
        self.arrays = {}
        h = 1
        while h <= len(text):
            for x in range(0, len(text)-h+1, h):
                self.arrays[x, x+h] = Rebuild(text[x:x+h])
            h *= 2

    def substitute(self, i, c):
        self.s.substitute(i, c)
        h = 1
        while h <= self.s.n:
            a = i//h*h
            if a+h <= self.s.n:
                self.arrays[a, a+h].substitute(i-a, c)
            h *= 2

    def view(self, l, r):
        if not 0 <= l < r <= self.s.n:
            raise IndexError((l, r))
        blocks = []
        while l < r:
            h = 1
            while l % (2*h) == 0 and l+2*h <= r:
                h *= 2
            blocks.append((l, l+h, self.arrays[l, l+h].sa))
            l += h
        return FragmentSA(self.s, blocks, r)


class FragmentSA:
    def __init__(self, s, blocks, r):
        self.s, self.blocks, self.r = s, blocks, r

    def _cut(self, x):
        """Strict interval rank of finite x, plus groups local <= x <= full."""
        s, r = self.s, self.r
        z, e = x
        count, groups = 0, []
        for a, b, sa in self.blocks:
            count += first(b-a, lambda j: s.less(x, (a+sa[j], b)))
            cap = min(b-a, e-z)
            h = 1
            while h <= cap:
                m, i, step = s.ipm(z, h, b-min(2*h-1, cap), b-h+1)
                if m:
                    step = step or 1
                    ap = range(i, i+m*step, step)
                    ap = trim(ap, lambda k: not s.less(x, (k, b)))
                    ap = trim(ap, lambda k: not s.less((k, r), x))
                    if ap:
                        count -= len(ap)
                        if s.less((ap[-1], r), (ap[0], r)):
                            ap = ap[::-1]
                        groups.append(ap)
                h *= 2
        return count, groups

    def rank(self, i):
        return self._cut((i, self.r))[0]

    def __getitem__(self, j):
        if not 0 <= j < self.r-self.blocks[0][0]:
            raise IndexError(j)
        s, r = self.s, self.r
        best = None
        for a, b, sa in self.blocks:
            t = first(b-a, lambda k: self._cut((a+sa[k], b))[0] > j)
            if t:
                x = (a+sa[t-1], b)
                if best is None or s.less(best, x):
                    best = x
        start, groups = self._cut(best)

        def after(i):
            return start+sum(first(len(g), lambda k: not s.less((g[k], r), (i, r)))
                             for g in groups) > j

        candidates = []
        for g in groups:
            t = first(len(g), lambda k: after(g[k]))
            if t:
                candidates.append(g[t-1])
        return max(candidates, key=cmp_to_key(lambda i, k: int(s.less((k, r), (i, r)))
                                              - int(s.less((i, r), (k, r)))))


class Letters:
    def __init__(self, full, l):
        self.full, self.l = full, l

    def __getitem__(self, j):
        return self.full.text[self.l+j]


class Keys(Index):
    """Translate fragment coordinates. Cache SA entries for the life of a view."""
    def __init__(self, arrays, l, r):
        self.full = arrays.s
        self.l, self.n = l, r-l
        self.array = arrays.view(l, r)
        self.text = Letters(self.full, l)
        self.sa = self
        self.memo = {}

    def __getitem__(self, j):
        if j not in self.memo:
            self.memo[j] = self.array[j]-self.l
        return self.memo[j]

    def lce(self, i, j, limit):
        return self.full.lce(i+self.l, j+self.l, limit)

    def ipm(self, z, h, start, stop):
        m, x, step = self.full.ipm(z+self.l, h, start+self.l, stop+self.l)
        return m, x-self.l, step


class RangeRecords(Records):
    def __init__(self, s, tree):
        self.s, self.tree, self.n = s, tree, s.n

    def cover(self, size):
        a = self.tree.base+self.s.l
        b = a+size
        right = []
        while a < b:
            if a % 2:
                yield a
                a += 1
            if b % 2:
                b -= 1
                right.append(b)
            a //= 2
            b //= 2
        yield from reversed(right)

    def starts(self, t):
        return (i-self.s.l for i in self.tree.candidates[t])

    def winner(self, x):
        win = x
        for t in self.cover(x+1):
            for i in self.starts(t):
                if self.smaller(i, win):
                    win = i
        return win

    def first_below(self, z, inclusive):
        def hits(t):
            return any((i == z and inclusive) or self.smaller(i, z) for i in self.starts(t))
        for t in self.cover(self.n):
            if hits(t):
                while t < self.tree.base:
                    t *= 2
                    if not hits(t):
                        t += 1
                return t-self.tree.base-self.s.l
        return self.n


class Fragment(CutIndex):
    def __init__(self, arrays, tree, l, r):
        self.s = Keys(arrays, l, r)
        self.n = r-l
        self.tree = RangeRecords(self.s, tree)
        self.d = isqrt(self.n-1)+1

    def substitute(self, i, c):
        raise TypeError("apply edits to the parent index and open a fresh view")


class Substrings(LocalArrays):
    """Open views only until the next substitution. View coordinates start at 0."""
    def __init__(self, text):
        super().__init__(text)
        self.tree = Records(self.s)

    def substitute(self, i, c):
        if not 0 <= i < self.s.n:
            raise IndexError(i)
        super().substitute(i, c)
        self.tree.update(i)

    def fragment(self, l, r):
        return Fragment(self, self.tree, l, r)
