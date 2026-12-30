"""Exact-length minimal absent words and extended bispecial factors.

The builder is literal for independent inspection on small words. The
retained structures implement the path and range-minimum proof in README.md.
Letters must have ordinary equality and consistent hashes. None is reserved for the word boundary.
"""
from collections import defaultdict


class _Ranges:
    """Linear space RMQ, nearest smaller neighbors and stack-free reporting."""

    def __init__(self, values):
        self.keys = [(x, i) for i, x in enumerate(values)]
        n = len(values)
        self.left = [-1]*n
        self.right = [n]*n
        stack = []
        self.bits = []
        self.size = size = max(1, n.bit_length())
        mask = 0
        for i, key in enumerate(self.keys):
            if i % size == 0:
                mask = 0
            while stack and self.keys[stack[-1]] > key:
                j = stack.pop()
                self.right[j] = i
                if j//size == i//size:
                    mask ^= 1 << (j % size)
            if stack:
                self.left[i] = stack[-1]
            stack.append(i)
            mask |= 1 << (i % size)
            self.bits.append(mask)
        row = [min(self.keys[i:i+size]) for i in range(0, n, size)]
        self.rows = [row]
        step = 1
        while step*2 <= len(self.rows[0]):
            row = [min(x, y) for x, y in zip(row, row[step:])]
            self.rows.append(row)
            step *= 2

    def _local(self, lo, hi):
        bits = self.bits[hi-1] >> (lo % self.size)
        return self.keys[lo+(bits & -bits).bit_length()-1]

    def rmq(self, lo, hi):
        """Minimum key on the nonempty half-open interval."""
        b = self.size
        x, y = lo//b, (hi-1)//b
        if x == y:
            return self._local(lo, hi)
        ans = min(self._local(lo, (x+1)*b), self._local(y*b, hi))
        if x+1 < y:
            k = (y-x-1).bit_length()-1
            ans = min(ans, self.rows[k][x+1], self.rows[k][y-(1 << k)])
        return ans

    def _walk(self, lo, hi, limit):
        """One tick per visit, including pruned roots. None denotes no output."""
        if lo == hi:
            return
        prev, v = -1, self.rmq(lo, hi)[1]
        even = True
        while v != -1:
            l, r = max(lo-1, self.left[v]), min(hi, self.right[v])
            if l < lo:
                parent = r if r < hi else -1
            elif r == hi:
                parent = l
            else:
                parent = max(self.keys[l], self.keys[r])[1]
            nxt = parent
            passing = self.keys[v][0] <= limit
            if passing:
                if prev == parent:
                    if l+1 < v:
                        nxt = self.rmq(l+1, v)[1]
                if nxt == parent and (prev == parent or prev < v) and v+1 < r:
                    nxt = self.rmq(v+1, r)[1]
            # Alternate entry and exit. Consecutive visits change depth by one.
            emit = (prev == parent) if even else (nxt == parent)
            yield v if passing and emit else None
            even = not even
            prev, v = v, nxt

    def report(self, lo, hi, limit):
        """Unordered output with constant worst-case delay including termination."""
        for i in self._walk(lo, hi, limit):
            if i is not None:
                yield i


def _build(w):
    # Enumerate maximal-repeat centers with a boundary-aware context table.
    n = len(w)
    contexts = defaultdict(lambda: defaultdict(set))
    first = {}
    for i in range(n+1):
        for j in range(i, n+1):
            x = w[i:j]
            contexts[x][w[i-1] if i else None].add(w[j] if j < n else None)
            first.setdefault(x, i)
    centers = []
    for x, rows in contexts.items():
        right = set().union(*rows.values())
        if len(rows) >= 2 and len(right) >= 2:
            centers.append(x)
    centers.sort(key=len)
    idx = {x: i for i, x in enumerate(centers)}
    children = [[] for _ in centers]
    depth = [0]*len(centers)
    soft = [{} for _ in centers]
    data = []
    for v, x in enumerate(centers):
        if x:
            parent = next(idx[x[:i]] for i in reversed(range(len(x))) if x[:i] in idx)
            depth[v] = depth[parent]+1
            children[parent].append((v, x[len(centers[parent])]))
        rows = contexts[x]
        alphabet = tuple(set().union(*rows.values())-{None})
        ebf = len(alphabet) >= 2 and len(set(rows)-{None}) >= 2
        hard_yes, hard_no = [], []
        for a, obs in rows.items():
            if a is None:
                continue
            if len(obs) == 1 and None not in obs:
                soft[v][a] = next(iter(obs))
                continue
            start = 0
            for i, b in enumerate(alphabet):
                if b in obs:
                    hard_yes.append((a, b))
                    if start < i:
                        hard_no.append((a, start, i))
                    start = i+1
            if start < len(alphabet):
                hard_no.append((a, start, len(alphabet)))
        data.append((first[x], alphabet, ebf, hard_yes, hard_no))

    # The occurrences of a single soft row form disjoint downward paths.
    bottom = [[] for _ in centers]
    for v in reversed(range(len(centers))):
        for a, b in soft[v].items():
            below = [u for u, c in children[v] if (c is b or c == b) and a in soft[u]]
            assert len(below) <= 1
            if not below:
                bottom[v].append((a, b))
    top = {}
    for v, x in enumerate(centers):
        if x:
            parent = next(idx[x[:i]] for i in reversed(range(len(x))) if x[:i] in idx)
        for a in soft[v]:
            top[v, a] = top.get((parent, a), depth[v]) if x else 0
    records, bounds, keys = [], {}, []
    stack = [(0, False)] if centers else []
    while stack:
        v, done = stack.pop()
        if done:
            bounds[v] = bounds[v], len(records)
        else:
            bounds[v] = len(records)
            for a, b in bottom[v]:
                records.append(a)
                keys.append(top[v, a])
            stack.append((v, True))
            stack.extend((u, False) for u, _ in children[v])
    rmq = _Ranges(keys)
    buckets = defaultdict(list)
    for v, x in enumerate(centers):
        groups = []
        for u, b in children[v]:
            lo, hi = bounds[u]
            if lo < hi and rmq.rmq(lo, hi)[0] <= depth[v]:
                groups.append((lo, hi, depth[v], b))
        item = (*data[v], bottom[v], groups)
        _, alphabet, ebf, _, gaps = data[v]
        if gaps or (len(alphabet) >= 2 and (bottom[v] or groups)):
            buckets[len(x)+2, True].append(item)
        if ebf:
            buckets[len(x)+2, False].append(item)
    return dict(buckets), rmq, records


class LengthIndex:
    def __init__(self, word, reverse=False):
        w = tuple(word)
        if None in w:
            raise ValueError('None is reserved')
        self.n = len(w)
        self.reverse = reverse
        self.table, self.rmq, self.records = _build(w[::-1] if reverse else w)

    def _row(self, bottom, groups):
        yield from bottom
        for lo, hi, limit, b in groups:
            for i in self.rmq.report(lo, hi, limit):
                yield self.records[i], b

    def _emit(self, start, length, a, b):
        end = start+length-2
        if self.reverse:
            return b, self.n-end, self.n-start, a
        return a, start, end, b

    def report(self, length, *, absent=True):
        """Yield (a, i, j, b) encoding a + word[i:j] + b, for length >= 2."""
        if length < 2:
            raise ValueError('nontrivial lengths start at two')
        for start, alphabet, ebf, present, gaps, bottom, groups in self.table.get((length, absent), ()):
            if absent:
                for a, lo, hi in gaps:
                    for i in range(lo, hi):
                        yield self._emit(start, length, a, alphabet[i])
                if len(alphabet) >= 2:
                    for a, c in self._row(bottom, groups):
                        for b in alphabet:
                            if b is not c and not (b == c):
                                yield self._emit(start, length, a, b)
            elif ebf:
                for a, b in present:
                    yield self._emit(start, length, a, b)
                for a, b in self._row(bottom, groups):
                    yield self._emit(start, length, a, b)
