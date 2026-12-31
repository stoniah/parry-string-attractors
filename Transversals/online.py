"""Shortest transversal failure at each prefix. See online.md.

Exact comparison by interned dyadic blocks. This version uses more
space than the linear-space ordered-prefix alternative in the proof.
"""
from bisect import bisect_right
from heapq import heappop, heappush


class _Blocks:
    def __init__(self):
        self.rows = []
        self.names = {}

    def add(self, y):
        row = [y]
        self.rows.append(row)
        k = 0
        while 1 << (k+1) <= len(self.rows):
            left = self.rows[-1-(1 << k)][k]
            pair = (k, left, row[-1])
            row.append(self.names.setdefault(pair, len(self.names)))
            k += 1

    def common(self, i, j, limit):
        """Longest common suffix before positions i,j, capped at limit."""
        got = 0
        for k in reversed(range(limit.bit_length())):
            step = 1 << k
            if got+step <= limit and self.rows[i-1-got][k] == self.rows[j-1-got][k]:
                got += step
        return got


class _Group:
    """Occurrences as an initial slice of the y list and additional ends."""
    def __init__(self, initial=0):
        self.initial = initial
        self.extra = []

    def size(self):
        return self.initial+len(self.extra)

    def at(self, positions, i):
        if i < self.initial:
            return positions[i]
        return self.extra[i-self.initial]


class _Epoch:
    """One fixed common context, with the old vertices initially isolated."""
    def __init__(self, length, old):
        self.length = length
        self.groups = {}
        self.chains = old
        self.tail = old-1
        self.closed_min = (1, 0) if old > 1 else None
        self.first_length = 1 if old > 1 else None
        self.longer = None

    def extend(self, row, step):
        """Return (minimum size, a shortest chain, first longer chain) or None."""
        j = len(row)-1
        if not step:
            length = j-self.tail
            if self.first_length is None:
                self.first_length = length
            if self.closed_min is None or length < self.closed_min[0]:
                self.closed_min = length, self.tail
            self.chains += 1
            self.tail = j
        if self.first_length is None:
            return None
        length = j+1-self.tail
        if self.longer is None and length > self.first_length:
            self.longer = self.tail
        c, short = min(self.closed_min, (length, self.tail))
        first = 0 if self.first_length > c else self.longer
        if first is not None:
            return c, short, first
        return None


class PrefixFailures:
    """Append one hashable symbol at a time. Positions are zero based."""
    def __init__(self):
        self._text = []
        self._ids = {}
        self._pos = []
        self._epochs = []
        self._waiting = []
        self._blocks = _Blocks()
        self._heap = []
        self._serial = 0

    def _push(self, length, start, x, y, group, version, short):
        self._serial += 1
        heappush(self._heap, (length, start, self._serial, x, y,
                              self._epochs[y], group, version, short))

    def _record(self, x, y, group):
        count = group.size()
        epoch = self._epochs[y]
        if count == len(self._pos[x]):
            self._waiting[x].append((y, epoch, group))
        else:
            length = epoch.length+2
            start = group.at(self._pos[y], 0)+1-length
            self._push(length, start, x, y, group, count, None)

    def append(self, symbol):
        """Return (leftmost start, exclusive stop, frequency) or None."""
        y = self._ids.setdefault(symbol, len(self._ids))
        if y == len(self._pos):
            self._pos.append([])
            self._epochs.append(None)
            self._waiting.append([])
        i = len(self._text)
        self._text.append(y)
        self._blocks.add(y)
        pos = self._pos[y]
        pos.append(i)
        for z, epoch, group in self._waiting[y]:
            if epoch is self._epochs[z]:
                self._record(y, z, group)
        self._waiting[y] = []
        if len(pos) == 1:
            self._epochs[y] = _Epoch(i, 1)
            return self.shortest()
        epoch = self._epochs[y]
        r = self._blocks.common(pos[0], i, epoch.length)
        if r < epoch.length:
            epoch = self._epochs[y] = _Epoch(r, len(pos)-1)
            x = self._text[pos[0]-1-r]
            epoch.groups[x] = group = _Group(len(pos)-1)
            self._record(x, y, group)
        x = self._text[i-1-r]
        if x != y:
            group = epoch.groups.setdefault(x, _Group())
            group.extra.append(i)
            self._record(x, y, group)
        diag = epoch.extend(pos, x == y)
        if diag is not None:
            c, short, first = diag
            self._push(c*(r+1)+1, pos[first], y, y, None, len(pos), (c, short))
        return self.shortest()

    def shortest(self):
        """All stale records are popped during append."""
        while self._heap:
            size, start, _, x, y, epoch, group, version, short = self._heap[0]
            if epoch is self._epochs[y]:
                if x == y and len(self._pos[y]) == version:
                    return start, start+size, version-short[0]*epoch.chains
                if x != y and group.size() == version:
                    return start, start+size, version
            heappop(self._heap)
        return None

    def marks(self):
        """Missing transversal in order of first appearance, or None."""
        if not self._heap:
            return None
        size, _, _, x, y, _, group, count, short = self._heap[0]
        ends = self._pos[y]
        if x == y:
            q = ends[short[1]]
        else:
            # First y outside the group. The old prefix may have joined it.
            q = ends[0] if group.at(ends, 0) != ends[0] else ends[group.initial]
        result = [p[max(0, bisect_right(p, q)-1)] for p in self._pos]
        if x != y:
            p = self._pos[x]
            lo, hi = 0, count
            while lo < hi:
                mid = (lo+hi)//2
                if p[mid]+size-1 == group.at(ends, mid):
                    lo = mid+1
                else:
                    hi = mid
            result[x] = p[lo]
        return tuple(result)
