"""Static substring run index with algebraic preprocessing. See algebra-grid.md."""
from bisect import bisect_right
from collections import Counter

from algebra_grid import table
from output_runs import Grid, OutputBase, OutputWindow, membership
from substring_runs import ceil_sqrt


class PivotGrid(Grid):
    """Only changes the schedule and construction of local grid counts."""

    def __init__(self, keys, records, lo, hi, pivot, colors, stats):
        self.lo, self.hi = lo, hi
        n = hi-lo
        if n <= 12:
            self.left = None
            self.small = [(keys[p], records[p]) for p in range(lo, hi)]
            return
        mid = (lo+hi)//2
        self.left = PivotGrid(keys, records, lo, mid, pivot, colors, stats)
        self.right = PivotGrid(keys, records, mid, hi, pivot, colors, stats)
        self.step = step = ceil_sqrt(n)
        local = records[lo:hi]
        # Never schedule artificial births at 0 or deaths at pivot.
        events = sorted((t, -i, -p) for p, (a, b, i) in enumerate(local)
                        for t in (a, b) if 0 < t < pivot)
        self.events = [(t, -p) for t, _, p in events]
        self.times = [t for t, _ in self.events]
        self.sources = sorted((i, p) for p, (_, _, i) in enumerate(local) if i >= pivot)
        h = len(self.events)
        self.ordinals = [[-1 if a == 0 else h, h, -1] for a, b, i in local]
        switch_rank = {}
        for j, (t, p) in enumerate(self.events):
            self.ordinals[p][int(t == local[p][1])] = j
            if local[p][2] >= pivot:
                assert p not in switch_rank
                switch_rank[p] = j
        last = h
        for j, (_, p) in enumerate(self.sources):
            self.ordinals[p][2] = j
            if p in switch_rank:
                assert switch_rank[p] < last
                last = switch_rank[p]
        side = 1 << (max(h, len(self.sources))//step).bit_length()
        items = [(a//step+1, b//step+1, c//step+1, colors[lo+p])
                 for p, (a, b, c) in enumerate(self.ordinals)]
        # Pad out-of-domain row indices with the last sampled state. A
        # padded column may include unsampled sources, still in source order.
        items = [(a, side if self.ordinals[p][1] == h else b, c, z)
                 for p, (a, b, c, z) in enumerate(items) if a < b]
        self.table = table(items, side, stats)
        stats['tables'] += 1
        stats['entries'] += side*side

    def _time(self, l):
        return bisect_right(self.times, l)

    def _runs(self, s, u, expected):
        value = self.table[s//self.step][u//self.step]
        assert int(expected > 0) <= value <= expected
        return value


class PivotWindow(OutputWindow):
    def __init__(self, text, mode, pivot, stats):
        OutputBase.__init__(self, text, mode, pivot=pivot)
        self._build_slices()
        colors = [0]*len(self.keys)
        prev = None
        rank = -1
        for i in sorted(range(len(colors)), key=lambda j: self.keys[j][1]):
            z = self.keys[i][1]
            if rank < 0 or prev != z:
                rank += 1
                prev = z
            colors[i] = rank
        self.grid = PivotGrid(self.keys, membership(self), 0, len(colors), pivot, colors, stats)

    def open(self, l, r):
        if not 0 <= l < self.pivot <= r <= self.n:
            raise IndexError((l, r))
        return super().open(l, r)


class AlgebraIndex:
    def __init__(self, text, mode='bbwt'):
        self.n = n = len(text)
        self.levels = []
        self.stats = Counter()
        for k in range(n.bit_length()):
            p = 1 << k
            self.levels.append([PivotWindow(text[i:i+3*p], mode, p, self.stats)
                                for i in range(0, n-p+1, p)])

    def open(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        k = (r-l).bit_length()-1
        start = (l >> k) << k
        return self.levels[k][l >> k].open(l-start, r-start)
