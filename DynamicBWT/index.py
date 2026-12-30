"""Executable version of the two event lists and the discrete slope tree.

The Python model rebuilds the ordinary suffix oracle, uses flat lists and
scans for marked nodes. The worst-case algorithm in README.md substitutes
published dynamic suffix arrays and balanced search trees for these parts.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice


class Curve:
    """H(k) = sum of weight[w] * min(k,w) for w in the node's interval."""
    def __init__(self, lo, hi, scale):
        self.lo, self.hi, self.scale = lo, hi, scale
        self.mass = self.moment = self.bridge = 0
        if lo != hi:
            mid = (lo+hi)//2
            self.left = Curve(lo, mid, scale)
            self.right = Curve(mid+1, hi, scale)

    def support(self, z):
        """Return max(scale * H(k) - z*k) and a maximizing k."""
        if self.lo == self.hi:
            return self.scale*self.moment-z*self.lo, self.lo
        if z >= self.bridge:
            return self.left.support(z-self.scale*self.right.mass)
        val, k = self.right.support(z)
        return val+self.scale*self.left.moment, k

    def add(self, w, sign):
        assert self.lo <= w <= self.hi
        self.mass += sign
        self.moment += sign*w
        if self.lo == self.hi:
            return
        left, right, q = self.left, self.right, self.scale
        (left if w <= left.hi else right).add(w, sign)
        # Compare upper envelopes at integer slopes. Find an enclosing
        # interval by doubling, so this also works for arbitrary weights.
        def prefers_left(z):
            return left.support(z-q*right.mass)[0] >= right.support(z)[0]+q*left.moment

        lo, hi = -1, 1
        while prefers_left(lo):
            lo *= 2
        while not prefers_left(hi):
            hi *= 2
        while hi-lo > 1:
            mid = (hi+lo)//2
            if prefers_left(mid):
                hi = mid
            else:
                lo = mid
        self.bridge = hi

    def value(self, k):
        if k <= self.lo:
            return k*self.mass
        if k >= self.hi:
            return self.moment
        return self.left.value(k)+self.right.value(k)

    def distinct(self, k):
        return 1-k+self.value(k)

    def maximum(self):
        """Optimize over the extended profile. The Index handles empty text."""
        q = self.scale
        lo, hi = 0, (self.hi+1)*q
        while hi-lo > 1:
            z = (hi+lo)//2
            if q+self.support(z+q)[0] >= 0:
                lo = z
            else:
                hi = z
        k = self.support(lo+q)[1]
        return Fraction(self.distinct(k), k), k


class Suffixes:
    """Slow exact oracle, using a unique least sentinel."""
    def __init__(self, text):
        if any(c <= '$' for c in text):
            raise ValueError("use characters greater than '$'")
        self.word = text+'$'
        self.sa = sorted(range(len(self.word)), key=lambda i: self.word[i:])
        self.isa = {i: r for r, i in enumerate(self.sa)}

    def label(self, r):
        return self.word[self.sa[r]-1]

    def depth(self, a, b):
        i, j = self.sa[a], self.sa[b]
        assert i != j
        d = 0
        while self.word[i+d] == self.word[j+d]:
            d += 1
        return d

    def interval(self, r, d):
        """Bucket of the length-d prefix at a reported deep boundary."""
        lo, hi = 0, r
        while lo < hi:
            m = (lo+hi)//2
            if self.depth(m, r) >= d:
                hi = m
            else:
                lo = m+1
        a, lo, hi = lo, r+1, len(self.word)
        while lo < hi:
            m = (lo+hi)//2
            if self.depth(r, m) < d:
                hi = m
            else:
                lo = m+1
        return a, lo


@dataclass(eq=False)
class Row:
    label: str
    boundary: int = -1
    gap: int = -1


class Index:
    def __init__(self, text, capacity=None):
        self.limit = max(1, len(text)) if capacity is None else capacity
        assert self.limit >= max(1, len(text))
        self.curve = Curve(1, self.limit, 2*self.limit**2)
        self.s = Suffixes(text)
        self.rows = [Row(self.s.label(r)) for r in range(len(text)+1)]
        self.runs = 1
        self.dirty = set(self.rows)
        self._refresh()

    @property
    def output(self):
        return ''.join(t.label for t in self.rows)

    def distinct(self, k):
        """Number of distinct length-k factors of the text without its sentinel."""
        if k <= 0:
            raise ValueError('expected a positive length')
        return self.curve.distinct(k) if k < len(self.rows) else 0

    def _touch(self, i):
        if i >= len(self.rows):
            return
        row = self.rows[i]
        if row not in self.dirty:
            if row.boundary >= 0:
                self.curve.add(row.boundary+1, -1)
                self.runs -= 1
            if row.gap >= 0:
                self.curve.add(row.gap+1, 1)
            row.boundary = row.gap = -1
            self.dirty.add(row)

    def _neighbors(self, i, letter):
        self._touch(i)
        for t in range(i, len(self.rows)):
            if self.rows[t].label == letter:
                self._touch(t)
                break

    def _refresh(self):
        last = {}
        for r, row in enumerate(self.rows):
            c = row.label
            if row in self.dirty and r and self.rows[r-1].label != c:
                row.boundary = self.s.depth(r-1, r)
                self.curve.add(row.boundary+1, 1)
                self.runs += 1
                if c in last:
                    row.gap = self.s.depth(last[c], r)
                    self.curve.add(row.gap+1, -1)
            last[c] = r
        self.dirty.clear()
        if len(self.rows) == 1:  # Only the sentinel, no positive length.
            self.delta, self.witness = Fraction(0), None
        else:
            self.delta, self.witness = self.curve.maximum()

    def exceptions(self, d):
        """Enumerate nonmodal rows without scanning across long constant stretches."""
        deep = [r for r, row in enumerate(self.rows) if row.boundary >= d]
        j = 0
        while j < len(deep):
            a, b = self.s.interval(deep[j], d)
            cuts = [a]
            while j < len(deep) and deep[j] < b:
                cuts.append(deep[j])
                j += 1
            cuts.append(b)
            weights = Counter()
            for l, r in zip(cuts, cuts[1:]):
                weights[self.rows[l].label] += r-l
            mode = max(weights, key=weights.get)
            for l, r in zip(cuts, cuts[1:]):
                if self.rows[l].label != mode:
                    yield from range(l, r)

    def _plan(self, k):
        depth = 1
        while True:
            # In a sequence tree, reject once the traversal exceeds 2*k*depth
            # deep transitions. Flat lists here still scan all row fields.
            if sum(row.boundary >= depth for row in self.rows) > 2*k*depth:
                depth *= 2
                continue
            sample = list(islice(self.exceptions(depth), k*depth+1))
            if len(sample) <= k*depth:
                return depth, set(sample)
            depth *= 2

    def edit(self, pieces, depth=None):
        """Concatenate disjoint old intervals (l,r) and literal strings.

        Return deletions by decreasing old slot, then insertions by increasing
        new slot. Tuples include the letter. Intervals are zero-based, half-open.
        """
        word = self.s.word[:-1]
        parts, common = [], []
        size = fresh = 0
        for item in pieces:
            if isinstance(item, str):
                part = item
                fresh += len(part)
            else:
                l, r = item
                if not 0 <= l < r <= len(word):
                    raise ValueError(item)
                part = word[l:r]
                common.append((l, r, size))
            parts.append(part)
            size += len(part)
        if size > self.limit:
            raise ValueError('capacity exceeded')
        new = Suffixes(''.join(parts))
        ordered = sorted(common)
        k = 1+fresh+len(common)+len(word)-sum(r-l for l, r, _ in common)
        if depth is None:
            depth, remove = self._plan(k)
        else:
            assert depth >= 1
            remove = set(self.exceptions(depth))
        put = set()
        last = 0
        for l, r, pos in ordered:
            if l < last:
                raise ValueError('overlapping sources')
            remove.update(self.s.isa[i] for i in range(last, l))
            remove.add(self.s.isa[l])
            remove.update(self.s.isa[i] for i in range(max(l, r-depth+1), r))
            last = r
        remove.update(self.s.isa[i] for i in range(last, len(word)+1))
        last = 0
        for l, r, pos in common:
            put.update(range(last, pos))
            last = pos+r-l
        put.update(range(last, size+1))
        # Transport the common deleted starts. New material is already in put.
        j = 0
        for i in sorted(self.s.sa[r] for r in remove):
            while j < len(ordered) and ordered[j][1] <= i:
                j += 1
            if j < len(ordered):
                l, r, pos = ordered[j]
                if l <= i:
                    put.add(pos+i-l)
        deletions = []
        for r in sorted(remove, reverse=True):
            c = self.rows[r].label
            self._touch(r)
            self._neighbors(r+1, c)
            self.dirty.discard(self.rows.pop(r))
            deletions.append((r, c))
        self.s = new
        insertions = []
        for r in sorted(new.isa[i] for i in put):
            c = new.label(r)
            self._neighbors(r, c)
            row = Row(c)
            self.rows.insert(r, row)
            self.dirty.add(row)
            insertions.append((r, c))
        self._refresh()
        return deletions, insertions
