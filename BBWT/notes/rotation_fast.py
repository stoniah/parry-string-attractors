"""Direct two-stack BBWT rotation sweep. See rotation-fast.md.

Only the strict rank of a source row at a cut is needed. There are no
substring views, clipping operations, or output selection queries here.
"""
from bisect import bisect_right
from functools import cmp_to_key
from math import isqrt

from cycle_rank import Index, doubling, first
from optimal import transitions, partition_profile


class FastIndex(Index):
    def __init__(self, text):
        super().__init__(text)
        self.logs = [i.bit_length()-1 for i in range(self.n+1)]
        # For each prefix of a merged list, how many items came from the left?
        self.left = [None]*self.size
        for p in range(1, self.size):
            a = self.lists[2*p]
            pref = [0]
            j = 0
            for x in self.lists[p]:
                if j < len(a) and x == a[j]:
                    j += 1
                pref.append(j)
            self.left[p] = pref

    def _rectangle(self, x, y, lo, hi):
        # The root is sorted by text position, so x and y are already offsets.
        if x >= y or lo >= hi:
            return 0, self.n, -1
        stack = [(1, 0, self.size, x, y)]
        count, left, right = 0, self.n, -1
        while stack:
            p, l, r, a, b = stack.pop()
            if a >= b or r <= lo or hi <= l:
                continue
            if lo <= l and r <= hi:
                count += b-a
                left = min(left, self.lists[p][a])
                right = max(right, self.lists[p][b-1])
                continue
            u, v = self.left[p][a], self.left[p][b]
            mid = (l+r)//2
            stack.append((2*p, l, mid, u, v))
            stack.append((2*p+1, mid, r, a-u, b-v))
        return count, left, right

    def _same_length(self, i, j, n):
        k = self.logs[n]
        layer = self.layers[k]
        d = n-(1 << k)
        a, b = (layer[i], layer[i+d]), (layer[j], layer[j+d])
        return (a > b)-(a < b)

    def _raw(self, i, n, row, shift=0):
        j, l, r = row
        period = r-l
        j = l+(j-l+shift) % period
        h = 0
        while h < min(period, n):
            length = min(period-h, n-h, r-j)
            c = self._same_length(i+h, j, length)
            if c:
                return c
            h += length
            j = l
        if n > period:
            return self._same_length(i+period, i, n-period)
        return 0


def records(n, initial, edits):
    active = [None]*n
    for l, r in initial:
        active[l] = (0, r)
    for t, (removed, added) in enumerate(edits, 1):
        for l, r in removed:
            b, end = active[l]
            assert r == end
            yield b, t, l, r
            active[l] = None
        for l, r in added:
            assert active[l] is None
            active[l] = (t, r)
    for l, record in enumerate(active):
        if record is not None:
            b, r = record
            yield b, n, l, r


class Times:
    """Count endpoints <= t in a prefix of the sorted row list.

    Binary wavelet matrix. Pack each short block into a single word,
    least significant digit first. A partial block may be read serially.
    """
    def __init__(self, n, values):
        self.width = w = n.bit_length()
        self.levels = []
        for j in reversed(range(w)):
            zero, one = [], []
            blocks = []
            for i, t in enumerate(values):
                d = i % w
                if d == 0:
                    blocks.append((len(one), 0))
                if (t >> j) & 1:
                    a, b = blocks[-1]
                    blocks[-1] = (a, b+(1 << d))
                    one.append(t)
                else:
                    zero.append(t)
            blocks.append((len(one), 0))
            self.levels.append((len(zero), blocks))
            values = zero+one

    def before(self, k, t):
        """Endpoints in values[0:k] strictly less than t, 0 <= t <= n."""
        def ones(i):
            q, r = divmod(i, self.width)
            a, b = blocks[q]
            for _ in range(r):
                a += b % 2
                b //= 2
            return a

        l, r, total = 0, k, 0
        for j, (z, blocks) in enumerate(self.levels):
            a, b = ones(l), ones(r)
            if (t >> (self.width-1-j)) & 1:
                total += (r-l)-(b-a)
                l, r = z+a, z+b
            else:
                l, r = l-a, r-b
        return total


class CutRanks:
    def __init__(self, idx, initial, edits):
        self.idx = idx
        n = idx.n
        self.deferred = [[] for _ in range(n)]
        self.owners = [[] for _ in range(n)]
        keep = []
        cost = 0
        for b, e, l, r in records(n, initial, edits):
            assert b < e and (e == l+1 or b == r)
            cost += min(e-b, r-l)
            if r-l <= e-b:
                for i in range(l, r):
                    self.owners[i].append((b, l, r))
                    keep.append(((i, l, r), b, e))
            else:
                for t in range(b, e):
                    self.deferred[t].append((l, r))
        self.cost = cost
        assert cost <= 2*n*((n+1).bit_length()-1)
        for owner in self.owners:
            owner.sort()
        order = cmp_to_key(idx.compare)
        keep.sort(key=lambda triple: order(triple[0]))
        self.rows = [row for row, _, _ in keep]
        self.birth = Times(n, [b for _, b, _ in keep])
        self.end = Times(n, [e for _, _, e in keep])

    def owner(self, t, i):
        for l, r in self.deferred[t]:
            if l <= i < r:
                return i, l, r
        a = self.owners[i]
        j = bisect_right(a, (t, self.idx.n, self.idx.n))-1
        assert j >= 0
        _, l, r = a[j]
        return i, l, r

    def rank(self, t, i):
        q = self.owner(t, i)
        k = first(len(self.rows), lambda j: self.idx.compare(self.rows[j], q) >= 0)
        ans = self.birth.before(k, t+1)-self.end.before(k, t+1)
        if self.deferred[t]:
            prepared = self.idx.prepare(q)
            ans += sum(self.idx.rank(interval, prepared) for interval in self.deferred[t])
        return ans


def profile(text, budget=None, depth=None):
    """Run counts in left-shift order. Optional parameters are for stress tests."""
    n = len(text)
    if not n:
        return []
    p = min(range(n), key=doubling(text+text)[-1].__getitem__)
    idx = FastIndex(text[p:]+text[:p])
    initial, edits = transitions(idx)
    ranks = CutRanks(idx, initial, edits)
    if depth is None:
        depth = min(n, isqrt(n*n.bit_length()**3-1)//16+1)
    if budget is None:
        budget = 4*max(1, n//depth)
    ans = partition_profile(idx, initial, edits, budget, depth, rank_at=ranks.rank)
    return ans[-p:]+ans[:-p]
