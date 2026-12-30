"""Run counts on output ranges of three substring transforms.

See output-runs.md. All indices are zero-based, intervals are half-open,
and the fresh sentinel is returned as None. In sentinel mode the input must exclude None.
"""
from bisect import bisect_left, bisect_right

from cycle_rank import first
from optimal import item, join, size as length
from substring_runs import Catalog, Slice, ceil_sqrt, delta, unique


class Insertions:
    """Prefix costs of inserting letters into gaps of a common word."""
    def __init__(self, n, edges, color):
        self.edges = edges
        self.gaps = [g for g, _ in edges]
        self.places = [g+j for j, g in enumerate(self.gaps)]
        self.full, self.tail = [0], [0]
        prev = None
        for g, x in edges:
            if g != prev:
                left = color(g-1) if g else None
                right = color(g) if g < n else None
                start = self.full[-1]
                extra = int(g == 0 or left != x)
                lost = int(g < n and (g == 0 or left != right))
            else:
                extra += int(last != x)
            self.tail.append(extra)
            self.full.append(start+extra+int(g < n and x != right)-lost)
            prev, last = g, x


class RunView:
    """Expose the actual transform through a corrected base sequence."""
    def __init__(self, base_prefix, base_access, n, before, after):
        self.base_prefix = base_prefix
        self.n = n+len(after)
        gaps = [g for g, _ in before]

        def survivor(k):
            return base_access(k+bisect_right(gaps, k))

        self.survivor = survivor
        self.old = Insertions(n, before, survivor)
        self.new = Insertions(n, after, survivor)

    def access(self, k):
        if not 0 <= k < self.n:
            raise IndexError(k)
        j = bisect_left(self.new.places, k)
        if j < len(self.new.places) and self.new.places[j] == k:
            return self.new.edges[j][1]
        return self.survivor(k-j)

    def prefix(self, k):
        """Number of linear runs in the first k output slots."""
        if not 0 <= k <= self.n:
            raise IndexError(k)
        j = bisect_left(self.new.places, k)
        s = k-j
        a = bisect_left(self.old.gaps, s)
        b = bisect_left(self.new.gaps, s)
        return (self.base_prefix(s+a)-self.old.full[a]+self.new.full[b]
                + (self.new.tail[j] if j > b else 0))

    def count(self, l=0, r=None):
        """Runs after clipping the output to [l,r). Empty intervals are valid."""
        if r is None:
            r = self.n
        if not 0 <= l <= r <= self.n:
            raise IndexError((l, r))
        return 0 if l == r else 1+self.prefix(r)-self.prefix(l+1)

    def run(self, j):
        """The j-th maximal run as (start, end, letter)."""
        if j < 0:
            raise IndexError(j)
        l = first(self.n, lambda p: self.prefix(p+1) > j)
        if l == self.n:
            raise IndexError(j)
        r = first(self.n, lambda p: self.prefix(p+1) > j+1)
        return l, r, self.access(l)


def membership(catalog):
    lifetime = [None]*len(catalog.keys)
    for j, b, e, i in catalog.records():
        lifetime[j] = b, e, i
    return lifetime


def row_table(keys, eligible, by_source, step):
    """Sweep source thresholds backwards with constant-time deletions."""
    n = len(keys)
    nxt, prev = [n]*(n+1), [n]*(n+1)
    runs, count = 0, 0
    for j in range(n):
        if eligible[j]:
            i = prev[n]
            nxt[i], prev[j], prev[n] = j, i, j
            runs += int(i == n or keys[i][1] != keys[j][1])
            count += 1
    row = [None]*(n//step+1)
    for k in range(n, -1, -1):
        if count and k % step == 0:
            row[k//step] = (count, keys[nxt[n]], keys[prev[n]], runs, False)
        if k == 0:
            break
        j = by_source[k-1][1]
        if eligible[j]:
            a, b = prev[j], nxt[j]
            runs -= int(a == n or keys[a][1] != keys[j][1])
            runs -= int(b != n and keys[j][1] != keys[b][1])
            runs += int(b != n and (a == n or keys[a][1] != keys[b][1]))
            count -= 1
            prev[b], nxt[a] = a, b
    assert count == runs == 0
    return row


class Grid:
    """Local grids on canonical intervals of the ordered catalog."""
    def __init__(self, keys, records, lo, hi):
        self.lo, self.hi = lo, hi
        n = hi-lo
        if n <= 12:
            self.left = None
            self.small = [(keys[p], records[p]) for p in range(lo, hi)]
            return
        mid = (lo+hi)//2
        self.left = Grid(keys, records, lo, mid)
        self.right = Grid(keys, records, mid, hi)
        self.step = step = ceil_sqrt(n)
        local = records[lo:hi]
        events = self.events = sorted((t, p) for p, (a, b, _) in enumerate(local)
                                      for t in (a, b))
        sources = self.sources = sorted((i, p) for p, (_, _, i) in enumerate(local))
        self.ordinals = [[0, 0, 0] for _ in range(n)]
        for k, (t, p) in enumerate(events):
            self.ordinals[p][int(t == local[p][1])] = k
        for k, (_, p) in enumerate(sources):
            self.ordinals[p][2] = k
        labels = keys[lo:hi]
        self.table = []
        for t in range(0, 2*n+1, step):
            eligible = [a < t <= b for a, b, _ in self.ordinals]
            self.table.append(row_table(labels, eligible, sources, step))

    def _time(self, l):
        return bisect_right(self.events, (l, self.hi-self.lo))

    def _runs(self, s, u, expected):
        sample = self.table[s//self.step][u//self.step]
        assert length(sample) == expected
        return sample[3] if sample else 0

    def _resolve(self, keys, view, l, r):
        """Correct a complete node in the order of the actual slice."""
        offset, end = view.lower(self.lo), view.lower(self.hi)
        if offset == end:
            return None
        edits = []
        # Prefix lengths may split simultaneous events in a sampled state.
        t = self._time(l)
        y = bisect_left(self.sources, (r, 0))
        s, u = t-t % self.step, y-y % self.step
        touched = [p for _, p in self.events[s:t]]+[p for _, p in self.sources[u:y]]
        for p in unique(touched):
            a, b, i = self.ordinals[p]
            old = a < s <= b and i < u
            new = a < t <= b and i < y
            if old != new:
                edits.append((self.lo+p, new))
        old, new = [], []
        for p, added in edits:
            gap = view.lower(p)-offset-len(new)
            (new if added else old).append((gap, keys[p][1]))
        gaps = [g for g, _ in new]

        def color(i):
            return keys[view.select(offset+i+bisect_right(gaps, i))][1]

        n = end-offset-len(new)
        value = self._runs(s, u, n+len(old))
        runs = value-delta(n, old, color)+delta(n, new, color)
        return end-offset, keys[view.select(offset)], keys[view.select(end-1)], runs, False

    def _prefix(self, stop, keys, view, l, r, memo):
        if self.lo >= stop:
            return None
        if not self.left:
            out = None
            for key, (a, b, i) in self.small[:stop-self.lo]:
                if a <= l < b and i < r:
                    out = join(out, item(key))
            return out
        if self.hi <= stop:
            if memo.value is False:
                memo.value = self._resolve(keys, view, l, r)
            return memo.value
        if not memo.left:
            memo.left, memo.right = Memo(), Memo()
        return join(self.left._prefix(stop, keys, view, l, r, memo.left),
                    self.right._prefix(stop, keys, view, l, r, memo.right))

    def count(self, keys, view, l, r, k, memo=None):
        if k == 0:
            return 0
        out = self._prefix(view.select(k-1)+1, keys, view, l, r, memo or Memo())
        assert out[0] == k
        return out[3]


class Memo:
    """Lazy tree private to one view. None denotes a resolved empty summary."""
    __slots__ = ('value', 'left', 'right')

    def __init__(self):
        self.value = False
        self.left = self.right = None

def families(keys):
    """Only contexts which ever have two distinct emitting letters."""
    p = 0
    while p < len(keys):
        q, ends = p+1, [p]
        while q < len(keys) and keys[q][0] == keys[p][0]:
            if keys[q][1] != keys[q-1][1]:
                ends.append(q)
            q += 1
        if len(ends) > 1:
            yield ends+[q]
        p = q


class OutputBase(Catalog):
    def __init__(self, text, mode, depth=None, pivot=None):
        super().__init__(text, mode, depth, pivot)
        self.groups = list(families(self.keys))

    def _exceptions(self, view):
        for ends in self.groups:
            cuts = [view.lower(j) for j in ends]
            # Drop nonmodal positions in this slice, breaking ties arbitrarily.
            a, b = max(zip(cuts, cuts[1:]), key=lambda ab: ab[1]-ab[0])
            for group in (range(cuts[0], a), range(b, cuts[-1])):
                for k in group:
                    yield self.source[view.select(k)]

    def _finish(self, l, r, upper, view, prefix):
        def access(k):
            return self.keys[view.select(k)][1]
        args = self._edits(l, r, l, upper, view, self._exceptions(view))
        return RunView(prefix, access, *args)


class OutputWindow(OutputBase):
    def __init__(self, text, mode='bbwt', depth=None):
        super().__init__(text, mode, depth)
        self._build_slices()
        self.grid = Grid(self.keys, membership(self), 0, len(self.keys))

    def open(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        view = self._slice(l, r)
        memo = Memo()
        return self._finish(l, r, r, view,
                            lambda k: self.grid.count(self.keys, view, l, r, k, memo))


class OutputIndex:
    """Open arbitrary nonempty substrings with length-sensitive bounds."""
    def __init__(self, text, mode='bbwt'):
        n = self.n = len(text)
        self.levels = []
        for k in range((n-1).bit_length()+1 if n else 0):
            w = 1 << k
            self.levels.append([OutputWindow(text[i:i+2*w], mode) for i in range(0, n, w)])

    def open(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        k = (r-l-1).bit_length()
        start = (l >> k) << k
        return self.levels[k][l >> k].open(l-start, r-start)


def summary(t):
    return t[3] if t else None


def toggle(t, a, b, j, key):
    """Copy the search path and retain run summaries as a fourth field."""
    if b-a == 1:
        assert j == a
        return None if t else (1, None, None, item(key))
    x, y = t[1:3] if t else (None, None)
    m = (a+b)//2
    if j < m:
        x = toggle(x, a, m, j, key)
    else:
        y = toggle(y, m, b, j, key)
    val = join(summary(x), summary(y))
    return (val[0], x, y, val) if val else None


def take(t, k):
    if k <= 0 or t is None:
        return None
    if k >= t[0]:
        return t[3]
    x, y = t[1:3]
    n = x[0] if x else 0
    if k <= n:
        return take(x, k)
    return join(summary(x), take(y, k-n))


class PathWindow(OutputBase):
    """At left endpoint l store the slice with monotone right endpoint ends[l]."""
    def __init__(self, text, ends, mode='bbwt', depth=None):
        super().__init__(text, mode, depth)
        self.ends = tuple(ends)
        if len(self.ends) != self.n or any(
                not i < r <= self.n or (i and self.ends[i-1] > r)
                for i, r in enumerate(self.ends)):
            raise ValueError('need one valid nondecreasing right endpoint per start')
        events = [[] for _ in range(self.n+1)]
        for p, a, b, i in self.records():
            a = max(a, bisect_right(self.ends, i))
            if a < b:
                events[a].append(p)
                events[b].append(p)
        self.roots = []
        root = None
        for l, right in enumerate(self.ends):
            for p in events[l]:
                root = toggle(root, 0, len(self.keys), p, self.keys[p])
            assert root[0] == right-l
            self.roots.append(root)

    def open(self, l, r):
        if not 0 <= l < r <= self.n or r > self.ends[l]:
            raise IndexError((l, r))
        root = self.roots[l]
        view = Slice([root], len(self.keys))
        return self._finish(l, r, self.ends[l], view,
                            lambda k: take(root, k)[3] if k else 0)


class SlidingIndex:
    """Near-linear construction for a fixed maximum query width w.

    Any length at most w is accepted. Each trimmed position costs an
    extra logarithmic term. Widths within ceil(sqrt(w)) of w are cheapest.
    """
    def __init__(self, text, width, mode='bbwt'):
        self.n, self.width = len(text), width
        if not 1 <= width <= self.n:
            raise ValueError('width must be between one and the text length')
        self.windows = []
        for i in range(0, self.n, width):
            t = text[i:i+2*width]
            ends = [min(len(t), j+width) for j in range(len(t))]
            self.windows.append(PathWindow(t, ends, mode))

    def open(self, l, r):
        if not 0 <= l < r <= self.n or r-l > self.width:
            raise IndexError((l, r))
        j = l//self.width
        start = j*self.width
        return self.windows[j].open(l-start, r-start)
