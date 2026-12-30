"""MAW/EBF membership from separate, independently oriented CDAWGs.

Only edge triples and the per-document alphabet maps are needed.
See separate.md for the projection, virtual trees and bounds.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from dataclasses import dataclass

from ExactLength.collection import _prefix_tree, _twice
from ExactLength.index import _Ranges
from ExactLength.names import center_names
from Transversals.compact import _Index
from Transversals.containment import _recover


@dataclass
class _Slice:
    letters: list
    ranges: _Ranges
    lo: int
    hi: int
    ceiling: int

    def __iter__(self):
        for i in self.ranges.report(self.lo, self.hi, self.ceiling):
            yield self.letters[i]


class _Side:
    def __init__(self, size):
        self.parents = [(size, None)]*size
        self.fixed = [defaultdict(int) for _ in range(size)]
        self.paths = []
        self.groups = [defaultdict(list) for _ in range(size)]

    def twice(self, x):
        masks = list(self.fixed[x].values())
        for m, items in self.groups[x].items():
            masks.extend([m]*min(2, sum(count for _, _, count in items)))
        return _twice(masks)


def _paths(g, links, alphabet, parent, level):
    """Single-continuation paths, including a possible terminal bottom."""
    bottom = [[] for _ in parent]
    for v in range(1, len(g.edges)):
        starts = {g.depth[u]+d: (u, b) for u, b, d in g.inc[v]}
        for u, b, d in g.inc[v]:
            a = g.initial[u] if u else b
            if a >= len(alphabet) or d == 1:
                continue
            floor = level[links[u]]+1 if u else 0
            end = g.minimum[u]+d
            if end == g.minimum[v]:
                x, c = parent[links[v]]
            else:
                x, c = starts[end-1]
            if level[x] >= floor:
                last = alphabet[c] if c < len(alphabet) else None
                bottom[x].append((alphabet[a], last, floor))
    return bottom


def _add_cell(cells, rev, x, a, b, bit):
    if b is not None:
        key = (b, a) if rev else (a, b)
        cells[x][key] |= bit


def _project(record, bit, ids, membership, sides, cells):
    """Project paths onto the forests of exact center membership."""
    g, links, alphabet, rev = record
    side, other = sides[rev], sides[1-rev]
    parent, level, children, _ = _prefix_tree(g)
    bottom = _paths(g, links, alphabet, parent, level)
    for v, x in enumerate(ids):
        if v:
            a = alphabet[g.initial[v]]
            y = ids[links[v]]
            side.fixed[y][a] |= bit
        for b, _, _ in g.edges[v]:
            if b < len(alphabet):
                other.fixed[x][alphabet[b]] |= bit
                if v:
                    _add_cell(cells, rev, y, a, alphabet[b], bit)

    active = defaultdict(list)
    path = []
    stack = [(0, False)]
    while stack:
        v, done = stack.pop()
        x = ids[v]
        own = active[membership[x]]
        if done:
            path.pop()
            own.pop()
            continue
        path.append(v)
        if own:
            z = own[-1]
            side.parents[x] = ids[path[z]], alphabet[parent[path[z+1]][1]]
        own.append(level[v])
        for a, last, floor in bottom[v]:
            for levels in active.values():
                if not levels or levels[-1] < floor:
                    continue
                hi = levels[-1]
                lo = levels[bisect_left(levels, floor)]
                b = last if hi == level[v] else alphabet[parent[path[hi+1]][1]]
                side.paths.append((a, ids[path[lo]], ids[path[hi]], b, bit))
        stack.append((v, True))
        stack.extend((child, False) for child, _ in children[v])


class _Tree:
    """Preorder intervals, Euler-tour LCAs and the first step to a descendant."""

    def __init__(self, parents):
        root = self.root = len(parents)
        self.child = [[] for _ in range(root+1)]
        for x, (p, _) in enumerate(parents):
            self.child[p].append(x)
        self.tin = [0]*(root+1)
        self.tout = [0]*(root+1)
        self.depth = [0]*(root+1)
        self.first = [0]*(root+1)
        self.order, self.euler = [], []
        stack = [(root, False)]
        while stack:
            x, done = stack.pop()
            if done:
                self.tout[x] = len(self.order)
                if x != root:
                    self.euler.append(parents[x][0])
                continue
            self.tin[x] = len(self.order)
            self.order.append(x)
            self.first[x] = len(self.euler)
            self.euler.append(x)
            stack.append((x, True))
            for y in reversed(self.child[x]):
                self.depth[y] = self.depth[x]+1
                stack.append((y, False))
        self.rmq = _Ranges([self.depth[x] for x in self.euler])
        self.child_start = [[self.tin[y] for y in row] for row in self.child]

    def step(self, p, x):
        return self.child[p][bisect_right(self.child_start[p], self.tin[x])-1]

    def virtual(self, mark):
        """Edges of the LCA-closed tree, in child-first order."""
        key = self.tin.__getitem__
        ordered = sorted(mark, key=key)
        for x, y in zip(ordered, ordered[1:]):
            pos = self.rmq.rmq(self.first[x], self.first[y]+1)[1]
            mark.add(self.euler[pos])
        stack = [self.root]
        for x in sorted(mark, key=key):
            while self.tout[stack[-1]] <= self.tin[x]:
                yield stack.pop(), stack[-1]
            stack.append(x)
        while len(stack) > 1:
            yield stack.pop(), stack[-1]


def _overlay(side, rev, cells):
    tree = _Tree(side.parents)
    marks = defaultdict(set)
    start, stop = defaultdict(list), defaultdict(int)
    for x, explicit in enumerate(side.fixed):
        for a in explicit:
            marks[a].add(x)
    for a, u, v, b, bit in side.paths:
        marks[a].update((u, v))
        start[a, v].append((b, bit))
        stop[a, u] |= bit

    segments = defaultdict(list)
    for a, mark in marks.items():
        pending = defaultdict(int)
        for x, p in tree.virtual(mark):
            m = pending[x]
            for b, bit in start[a, x]:
                assert not (m & bit)
                m |= bit
                _add_cell(cells, rev, x, a, b, bit)
            if m:
                assert not (side.fixed[x][a] & m)
                side.fixed[x][a] |= m
            assert stop[a, x] & m == stop[a, x]
            m &= ~stop[a, x]
            if not m:
                continue
            assert p != tree.root and not (pending[p] & m)
            pending[p] |= m
            top = tree.step(p, x)
            _add_cell(cells, rev, p, a, side.parents[top][1], m)
            if top != x:
                # The two endpoints are explicit. Only the open segment remains.
                segments[m].append((tree.tin[x], top, a))

    for m, records in segments.items():
        records.sort()
        anchors, keys, letters = [], [], []
        counts = [0]*tree.root
        for pos, top, a in records:
            counts[tree.order[pos]] += 1
            counts[top] -= 1
            anchors.append(pos)
            keys.append(tree.depth[top])
            letters.append(a)
        ranges = _Ranges(keys)
        for y in reversed(tree.order[1:]):
            x, b = side.parents[y]
            if counts[y]:
                assert x != tree.root and counts[y] > 0
                counts[x] += counts[y]
                lo = bisect_left(anchors, tree.tin[y])
                hi = bisect_left(anchors, tree.tout[y])
                query = _Slice(letters, ranges, lo, hi, tree.depth[x])
                side.groups[x][m].append((query, b, counts[y]))


class SeparateIndex:
    """Supply triples (edges, alphabet, reversed) in original document order.

    Each graph uses dense local symbols 0..k-1, then two boundary codes.
    alphabet maps the k local symbols into the common observed alphabet
    0..sigma-1. extra adds an interval of letters absent everywhere.
    """

    def __init__(self, inputs, *, extra=0):
        graphs = []
        for edges, alphabet, rev in inputs:
            g = _Index(edges)
            if len(alphabet)+2 != g.sigma or len(set(alphabet)) != len(alphabet):
                raise ValueError('invalid alphabet map')
            graphs.append((g, _recover(g), alphabet, int(rev)))
        if not graphs or extra < 0:
            raise ValueError('expected documents and nonnegative extra')
        all_ids = center_names(graphs)
        size = max(map(max, all_ids))+1
        membership = [0]*size
        coord = [None]*size
        for i, ((g, _, _, rev), ids) in enumerate(zip(graphs, all_ids)):
            for v, x in enumerate(ids):
                assert not (membership[x] & (1 << i))
                membership[x] |= 1 << i
                start = g.n-g.depth[v]-g.tail[v]-1 if v else 0
                if rev:
                    start = g.n-2-start-g.depth[v]
                coord[x] = (i, start, start+g.depth[v])

        sides = [_Side(size), _Side(size)]
        cells = [defaultdict(int) for _ in range(size)]
        for i, (record, ids) in enumerate(zip(graphs, all_ids)):
            _project(record, 1 << i, ids, membership, sides, cells)
        for rev, side in enumerate(sides):
            _overlay(side, rev, cells)

        self.table = defaultdict(dict)
        self.counts = defaultdict(int)

        def put(absent, mask, where, rev, rows, cols, lo, hi, count=1, skip=None):
            if not mask or lo >= hi:
                return
            number = count*(hi-lo-int(skip is not None))
            if not number:
                return
            length = where[2]-where[1]+2 if where else 1
            self.table[absent, mask].setdefault(length, []).append(
                (where, rev, rows, cols, lo, hi, skip))
            self.counts[absent, mask, length] += number
            self.counts[absent, mask, None] += number

        full = (1 << len(graphs))-1
        observed = sides[1].fixed[0].copy()
        # At the root each document's natural outgoing side is explicit.
        for a, m in sides[0].fixed[0].items():
            observed[a] |= m
        sigma = len(observed)
        if set(observed) != set(range(sigma)):
            raise ValueError('expected a dense common alphabet')
        for a, m in observed.items():
            put(True, full ^ m, None, False, (), (a,), 0, 1)
        if extra:
            put(True, full, None, False, (), range(sigma, sigma+extra), 0, extra)

        for x, where in enumerate(coord):
            eligible = sides[0].twice(x) & sides[1].twice(x)
            # Explicit rectangle, with separate missing intervals by mask.
            holes = defaultdict(list)
            for (a, b), f in sorted(cells[x].items()):
                m = sides[0].fixed[x][a] & sides[1].fixed[x][b]
                assert m & f == f
                holes[a].append(b)
                put(True, m & ~f, where, False, (a,), (b,), 0, 1)
                put(False, eligible & f, where, False, (a,), (b,), 0, 1)
            for rev, side in enumerate(sides):
                other = sides[1-rev]
                by_mask = defaultdict(list)
                if not rev:
                    for a, m in side.fixed[x].items():
                        by_mask[m].append(a)
                for m in set(by_mask) | set(side.groups[x]):
                    lists, rank = defaultdict(list), {}
                    for b, r in sorted(other.fixed[x].items()):
                        mask = m & r
                        if mask:
                            rank[b] = len(lists[mask])
                            lists[mask].append(b)
                    for a in by_mask[m]:
                        cut = defaultdict(list)
                        for b in holes[a]:
                            cut[m & other.fixed[x][b]].append(rank[b])
                        for mask, cols in lists.items():
                            lo = 0
                            for hi in cut[mask]+[len(cols)]:
                                put(True, mask, where, False, (a,), cols, lo, hi)
                                lo = hi+1
                    for query, c, count in side.groups[x][m]:
                        assert other.fixed[x][c] & m == m
                        put(False, eligible & m, where, rev, query, (c,), 0, 1, count)
                        for mask, cols in lists.items():
                            skip = c if m == mask else None
                            put(True, mask, where, rev, query, cols, 0, len(cols), count, skip)

    def count(self, mask, length=None, *, absent=True):
        return self.counts.get((absent, mask, length), 0)

    def report(self, mask, length=None, *, absent=True):
        """Yield (a,) or (a, doc, i, j, b) for a + docs[doc][i:j] + b."""
        groups = self.table.get((absent, mask), {})
        for n in groups if length is None else (length,):
            for where, rev, rows, cols, lo, hi, skip in groups.get(n, ()):
                if where is None:
                    for b in cols:
                        yield (b,)
                    continue
                d, i, j = where
                for a in rows:
                    for k in range(lo, hi):
                        b = cols[k]
                        if b != skip:
                            yield (b, d, i, j, a) if rev else (a, d, i, j, b)
