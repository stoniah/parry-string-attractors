"""Exact run counts for three BWT conventions of arbitrary substrings.

See substring-runs.md. All views are nonempty, with zero-based half-open
endpoints. The rank structure uses path copying, with null for an empty tree.
"""
from bisect import bisect_right
from functools import cmp_to_key
from math import isqrt

from cycle_rank import first
from optimal import Active, label
from rotation_index import TextIndex, cover, lifetimes


def finite_rank(idx, l, r, i):
    """Rank of T[i:r] among the nonempty suffixes of T[l:r]."""
    q = (i, r)
    cut = first(idx.n, lambda j: not idx.less((idx.sa[j], idx.n), q))
    ans = idx._rectangle(l, r, 0, cut)[0]
    # Only strictly shorter candidates can change sides on truncation.
    for k in range((r-i-1).bit_length()):
        h = 1 << k
        pivot = idx.layers[-1][i]-1

        def match(j):
            p = idx.sa[j]
            return p+h <= idx.n and idx.lce(p, i, h) == h

        lo = first(pivot+1, match)
        hi = pivot+first(idx.n-pivot, lambda j: not match(pivot+j))
        count, a, b = idx._rectangle(max(i+1, r-2*h+1), r-h+1, lo, hi)
        if not count:
            continue
        step = (b-a)//(count-1) if count > 1 else 0

        def below(test):
            start = test(a)
            if start == test(b):
                return count if start else 0
            t = first(count, lambda j: test(a+j*step) != start)
            return t if start else count-t

        ans -= below(lambda j: idx.layers[-1][j]-1 < cut)
        ans += below(lambda j: idx.less((j, r), q))
    return ans


def size(t):
    return t[0] if t else 0


def insert(t, a, b, j):
    if b-a == 1:
        assert not t and a == j
        return (1, None, None)
    x, y = t[1:] if t else (None, None)
    m = (a+b)//2
    if j < m:
        x = insert(x, a, m, j)
    else:
        y = insert(y, m, b, j)
    return (size(t)+1, x, y)


def descend(roots, side):
    return [t[side] for t in roots if t[side]]


class Slice:
    """Disjoint union of rank trees for one sampled rectangle."""
    def __init__(self, roots, width):
        self.roots = roots
        self.width = width

    def lower(self, j):
        """Number of active catalog positions strictly below j."""
        if j == self.width:
            return sum(size(t) for t in self.roots)
        return self.rank(j, check=False)

    def rank(self, j, check=True):
        roots, a, b, count = self.roots, 0, self.width, 0
        while b-a > 1:
            m = (a+b)//2
            if j < m:
                roots, b = descend(roots, 1), m
            else:
                count += sum(size(t[1]) for t in roots)
                roots, a = descend(roots, 2), m
        assert a == j and (not check or len(roots) == 1)
        return count

    def select(self, k):
        roots, a, b = self.roots, 0, self.width
        while b-a > 1:
            m = (a+b)//2
            left = sum(size(t[1]) for t in roots)
            if k < left:
                roots, b = descend(roots, 1), m
            else:
                k -= left
                roots, a = descend(roots, 2), m
        assert k == 0 and len(roots) == 1
        return a


def delta(length, edges, color):
    """Run increase on inserting (gap, letter) pairs into the residual word."""
    if not edges:
        return 0
    count, i = int(length == 0), 0
    while i < len(edges):
        g, x = edges[i]
        assert 0 <= g <= length
        left = color(g-1) if g else None
        right = color(g) if g < length else None
        count += int(g > 0 and left != x)-int(0 < g < length and left != right)
        i += 1
        while i < len(edges) and edges[i][0] == g:
            y = edges[i][1]
            count += int(x != y)
            x = y
            i += 1
        count += int(g < length and x != right)
    return count


def mark(sites, a, b, depth):
    sites.append(a)
    sites.extend(range(max(a, b-depth+1), b))


def unique(sites):
    prev = None
    for i in sorted(sites):
        if i != prev:
            yield i
            prev = i


def ceil_sqrt(n):
    return isqrt(n-1)+1 if n else 0


class Catalog:
    """Temporary row lifetimes shared by the whole-output and range indexes."""
    def __init__(self, text, mode='bbwt', depth=None, pivot=None):
        self.pivot = pivot
        if mode == 'sentinel' and any(x is None for x in text):
            raise ValueError('None denotes the fresh sentinel')
        n = self.n = len(text)
        self.depth = ceil_sqrt(n) if depth is None else depth
        if not n or self.depth < 1:
            raise ValueError('nonempty text and positive parameters required')
        self.parent = TextIndex(text)
        if mode not in ('bbwt', 'circular', 'sentinel'):
            raise ValueError(mode)
        self.mode = mode
        self.events = [[] for _ in range(n)]
        stored = [[] for _ in range(n)]
        if mode == 'bbwt':
            for a, b, l, r in lifetimes(self.parent.idx):
                if r-l <= b-a and not (pivot is not None and l < pivot < r):
                    self.events[a].extend(range(l, r))
                    if b < n:
                        self.events[b].extend(range(l, r))
                    for i in range(l, r):
                        stored[i].append((a, b, l, r))
        # A position is raw between lifetimes of its materialized owners.
        records = []
        for i, intervals in enumerate(stored):
            cur = 0
            for a, b, l, r in sorted(intervals):
                assert cur <= a < b <= i+1
                if cur < a:
                    records.append((cur, a, (i, 0, n)))
                records.append((a, b, (i, l, r)))
                cur = b
            if cur < i+1:
                records.append((cur, i+1, (i, 0, n)))

        # Global coordinates in (context, color, stable record id) order.
        idx = self.parent.idx

        def compare(p, q):
            x, y = records[p][2], records[q][2]
            c = idx.compare(x, y, self.depth)
            if c:
                return c
            a, b = label(text, x), label(text, y)
            return (a > b)-(a < b)

        self.keys, self.source = [], []
        self.slots = [[] for _ in range(n)]
        order = sorted(range(len(records)), key=cmp_to_key(compare))
        context, prev = -1, None
        for j, p in enumerate(order):
            a, _, row = records[p]
            if prev is None or idx.compare(prev, row, self.depth):
                context += 1
            prev = row
            self.source.append(row[0])
            self.slots[row[0]].append((a, j))
            self.keys.append((context, label(text, row)))

        for row_slots in self.slots:
            row_slots.sort()

    def records(self):
        """Yield (catalog coordinate, birth, death, source) in source order."""
        for i, entries in enumerate(self.slots):
            for k, (a, j) in enumerate(entries):
                b = entries[k+1][0] if k+1 < len(entries) else i+1
                yield j, a, b, i

    def _build_slices(self):
        # Distribute records in source order. Each node stores prefix roots.
        base = self.parent.base
        self.positions = [[] for _ in range(2*base)]
        self.versions = [[None] for _ in range(2*base)]
        for j, a, b, i in self.records():
            for p in cover(base, a, b):
                self.positions[p].append(i)
                roots = self.versions[p]
                roots.append(insert(roots[-1], 0, len(self.keys), j))

    def _slot(self, s, i):
        entries = self.slots[i]
        return entries[bisect_right(entries, (s, len(self.keys)))-1][1]

    def _slice(self, s, r):
        roots = []
        p = self.parent.base+s
        while p:
            k = bisect_right(self.positions[p], r-1)
            if k:
                roots.append(self.versions[p][k])
            p //= 2
        assert sum(size(t) for t in roots) == r-s
        return Slice(roots, len(self.keys))

    def _edits(self, l, r, s, upper, view, exceptions):
        """Make two lists of insertions into a common residual word."""
        sites = list(range(s, l))+list(range(r, upper))
        sites.extend(i for i in exceptions if l <= i < r)
        depth, idx = self.depth, self.parent.idx
        if self.mode == 'sentinel':
            mark(sites, l, r, depth)

            def actual(i):
                return 1+finite_rank(idx, l, r, i), None if i == l else idx.text[i-1]
        elif self.mode == 'circular':
            mark(sites, l, r, depth)

            def actual(i):
                row = (i, l, r)
                return idx.rank((l, r), idx.prepare(row)), label(idx.text, row)
        else:
            v = self.parent.fragment(l, r)
            for t in range(s+1, l+1):
                sites.extend(i for i in self.events[t] if l <= i < r)
            for a, b in self.parent.deferred[l]:
                if a < v.x:
                    mark(sites, a, b, depth)
            if self.pivot is not None:
                _, a, b = self.parent._owner(l, self.pivot-1)
                if a < self.pivot < b and a < v.x:
                    mark(sites, a, b, depth)
            for (a, b), m in v.tail:
                mark(sites, b-m*(b-a), b, depth)

            def actual(i):
                if i < v.x:
                    row = self.parent._owner(l, i)
                else:
                    for (a, b), m in v.tail:
                        if b-m*(b-a) <= i < b:
                            row = (i, b-m*(b-a), b)
                            break
                    else:
                        raise AssertionError('missing tail group')
                return v.row_rank(i), label(idx.text, row)

        old, new = [], []
        for i in unique(sites):
            j = self._slot(s, i)
            old.append((view.rank(j), self.keys[j][1]))
            if l <= i < r:
                new.append(actual(i))

        length = upper-s-len(old)
        assert length == r-l-len(new)
        if self.mode == 'sentinel':
            new.append((0, idx.text[r-1]))
        before = [(p-j, c) for j, (p, c) in enumerate(sorted(old))]
        after, prev = [], None
        for j, (p, c) in enumerate(sorted(new, key=lambda pair: pair[0])):
            # Give reinserted rows priority over survivors in the same tie.
            if p != prev:
                g = p-j
                prev = p
            else:
                assert after[-1][1] == c
            assert not after or g >= after[-1][0]
            after.append((g, c))
        return length, before, after


class Window(Catalog):
    """One full window, with a sparse grid of run counts and minority lists."""
    def __init__(self, text, mode='bbwt', step=None, depth=None):
        super().__init__(text, mode, depth)
        n = self.n
        self.step = step = ceil_sqrt(n) if step is None else step
        if step < 1:
            raise ValueError('positive step required')
        self._build_slices()
        self.cuts, weight = [0], 0
        for i in range(1, n):
            cost = 1+len(self.events[i])
            if weight+cost > step:
                self.cuts.append(i)
                weight = 0
            else:
                weight += cost

        self.ends = list(range(step, n, step))+[n]
        self.samples = [self._sample(s) for s in self.cuts]

    def _sample(self, s):
        active = Active(self.keys)
        slots = [self._slot(s, i) for i in range(s, self.n)]
        counts, pos = [], s
        for r in self.ends:
            while pos < r:
                active.toggle(slots[pos-s])
                pos += 1
            counts.append(active.t[1][3] if pos > s else 0)
        slots.sort()
        exceptions, j = [], 0
        while j < len(slots):
            k = j+1
            while k < len(slots) and self.keys[slots[k]][0] == self.keys[slots[j]][0]:
                k += 1
            middle = self.keys[slots[(j+k)//2]][1]
            exceptions.extend(self.source[p] for p in slots[j:k] if self.keys[p][1] != middle)
            j = k
        return counts, exceptions

    def count(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        cut = bisect_right(self.cuts, l)-1
        end = (r-1)//self.step
        s, upper = self.cuts[cut], self.ends[end]
        counts, exceptions = self.samples[cut]
        view = self._slice(s, upper)
        length, before, after = self._edits(l, r, s, upper, view, exceptions)
        gaps = [g for g, _ in before]

        def color(k):
            # Skip all deletions at or before residual gap k.
            return self.keys[view.select(k+bisect_right(gaps, k))][1]

        return counts[end]-delta(length, before, color)+delta(length, after, color)


class RunIndex:
    """Online queries with time depending on the substring length."""
    def __init__(self, text, mode='bbwt'):
        n = self.n = len(text)
        self.levels = []
        for k in range((n-1).bit_length()+1 if n else 0):
            w = 1 << k
            self.levels.append([Window(text[i:i+2*w], mode) for i in range(0, n, w)])

    def count(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        k = (r-l-1).bit_length()
        start = (l >> k) << k
        return self.levels[k][l >> k].count(l-start, r-start)


def batch(text, queries, mode='bbwt'):
    """Offline variant. Answers are returned in query order."""
    queries = list(queries)
    if not queries:
        return []
    step = max(1, len(text)//max(1, ceil_sqrt(min(len(text), len(queries)))))
    window = Window(text, mode, step)
    return [window.count(l, r) for l, r in queries]
