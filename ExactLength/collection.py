"""Exact MAW/EBF membership masks for a fixed number of documents.

Build directly from edges (initial, destination, length) of the padded
collection. See collection.md. No text or suffix-link input is required.
"""
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass

from ExactLength.index import _Ranges
from Transversals.compact import _Index
from Transversals.containment import _recover


@dataclass
class _Batch:
    # Rows are one explicit letter or a clipped Cartesian-tree query.
    left: object
    right: object
    lo: int
    hi: int
    skip: object = None


def _twice(masks):
    seen = repeated = 0
    for m in masks:
        repeated |= seen & m
        seen |= m
    return repeated


def _prefix_tree(g):
    sink = len(g.edges)-1
    parent = [None]*sink
    level = [0]*sink
    child = [[] for _ in range(sink)]
    for v in range(1, sink):
        u, b = next((u, b) for u, b, d in g.inc[v] if g.depth[u]+d == g.depth[v])
        parent[v] = u, b
        child[u].append((v, b))
        level[v] = level[u]+1
    order = []
    stack = [0]
    while stack:
        v = stack.pop()
        order.append(v)
        stack.extend(u for u, _ in child[v])
    return parent, level, child, order


class CollectionIndex:
    def __init__(self, edges, lengths, *, reverse=False, extra=0, target=None):
        """Lengths are in original order. Reverse the entire joined text if
        reverse=True. The real alphabet is dense before all separator codes.
        Optionally include extra letters absent from the entire collection.
        With a nonzero target, only MAWs with that mask are indexed.
        """
        g = _Index(edges)
        # One counting-sort pass makes all right-extension lists use
        # the same alphabet order, including the lists of branching rows.
        by_letter = [[] for _ in range(g.sigma)]
        for u, row in enumerate(edges):
            for a, v, size in row:
                by_letter[a].append((u, v, size))
        edges = [[] for _ in edges]
        for a, row in enumerate(by_letter):
            for u, v, size in row:
                edges[u].append((a, v, size))
        links = _recover(g)
        sink = len(edges)-1
        self.n = g.n-2
        self.reverse = reverse
        docs = len(lengths)
        self.full = (1 << docs)-1
        sigma = g.sigma-docs-1
        if target is not None and not 1 <= target <= self.full:
            raise ValueError('invalid MAW mask')
        boundaries = [0]
        for n in (reversed(lengths) if reverse else lengths):
            boundaries.append(boundaries[-1]+n+1)
        if not docs or sigma < 0 or boundaries[-1] != g.n-1 or extra < 0:
            raise ValueError('incompatible document lengths, alphabet or padding')

        def doc(position):
            i = bisect_right(boundaries, position)-1
            assert boundaries[i] < position < boundaries[i+1]
            return 1 << (docs-1-i if reverse else i)

        # A sink edge forces the remainder of the word. At an internal node
        # a boundary edge identifies a document by its preceding position.
        colors = [0]*sink
        rights = [{} for _ in range(sink)]
        for u in reversed(range(sink)):
            for b, v, size in edges[u]:
                if b < sigma:
                    m = colors[v] if v != sink else doc(g.n-size)
                    rights[u][b] = m
                    colors[u] |= m
                elif u:
                    assert v == sink
                    colors[u] |= doc(g.n-size-1)

        # Store only productive batches, keyed by problem, mask and length.
        self.table = defaultdict(dict)
        self.counts = defaultdict(int)

        def put(absent, mask, length, start, batch, number):
            if mask and number and (target is None or mask == target):
                self.table[absent, mask].setdefault(length, []).append((start, batch))
                self.counts[absent, mask, length] += number
                self.counts[absent, mask, None] += number

        for a, m in rights[0].items():
            put(True, self.full ^ m, 1, 0, _Batch(None, (a,), 0, 1), 1)
        if extra:
            put(True, self.full, 1, 0, _Batch(None, range(sigma, sigma+extra), 0, extra), extra)

        parent, level, children, order = _prefix_tree(g)
        hard = [[] for _ in range(sink)]
        for v in range(1, sink):
            hard[links[v]].append((g.initial[v], colors[v], rights[v]))

        # Paths of single real continuations. A stop at (q,b) excludes q
        # and all ancestors, leaving the child reached by b as path top.
        bottom = [[] for _ in range(sink)]
        stops = defaultdict(int)
        for v in range(1, sink+1):
            starts = {g.depth[u]+d: (u, b) for u, b, d in g.inc[v]}
            for u, b, d in g.inc[v]:
                a = g.initial[u] if u else b
                if a >= sigma or d == 1:
                    continue
                q = links[u] if u else None
                floor = 0 if q is None else level[q]+1
                end = g.minimum[u]+d
                if end == g.minimum[v]:
                    x, c = parent[links[v]]
                else:
                    x, c = starts[end-1]
                if level[x] < floor:
                    continue
                m = rights[u][b]
                if c >= sigma:
                    hard[x].append((a, m, {}))
                    if level[x] == floor:
                        continue
                    x, c = parent[x]
                bottom[x].append((m, a, c, floor))
                if q is not None:
                    stops[q, b, m] += 1

        # A preorder range for each subtree in each mask class.
        self.rows = {}
        soft = [defaultdict(list) for _ in range(sink)]
        for mask in (range(1, self.full+1) if target is None else [target]):
            lo = [0]*sink
            hi = [0]*sink
            letters, keys = [], []
            sizes = [0]*sink
            for x in order:
                lo[x] = len(letters)
                for m, a, c, floor in bottom[x]:
                    if m == mask:
                        letters.append(a)
                        keys.append(floor)
                        sizes[x] += 1
                        soft[x][m].append((a, c, 1))
                hi[x] = len(letters)
            if not letters:
                continue
            self.rows[mask] = (letters, _Ranges(keys))
            for x in reversed(order):
                for y, b in children[x]:
                    hi[x] = max(hi[x], hi[y])
                    crossing = sizes[y]-stops[x, b, mask]
                    if crossing:
                        assert crossing > 0
                        sizes[x] += crossing
                        query = (mask, lo[y], hi[y], level[x])
                        soft[x][mask].append((query, b, crossing))

        if target is not None:
            from ExactLength.target import build
            build(self, target, g, rights, hard, bottom, stops, order, children,
                  level, soft, put, _Batch)
            return

        # Build explicit ranges for all nonzero document masks.
        for x in range(sink):
            length = g.depth[x]+2
            start = g.n-g.depth[x]-g.tail[x]-1 if x else 0
            lefts = defaultdict(list)
            for a, m, entries in hard[x]:
                lefts[m].append((a, entries))
            left_masks = [m for _, m, _ in hard[x]]
            for m, packets in soft[x].items():
                left_masks.extend([m]*min(2, sum(count for _, _, count in packets)))
            both = _twice(left_masks) & _twice(rights[x].values())

            for m in set(lefts) | set(soft[x]):
                lists = defaultdict(list)
                rank = {}
                for b, r in rights[x].items():
                    mask = m & r
                    if mask:
                        rank[b] = len(lists[mask])
                        lists[mask].append(b)
                for a, entries in lefts[m]:
                    holes = defaultdict(list)
                    for b, present in entries.items():
                        mask = m & rights[x][b]
                        holes[mask].append(rank[b])
                        item = _Batch(a, (b,), 0, 1)
                        put(True, mask & ~present, length, start, item, 1)
                        put(False, both & present, length, start, item, 1)
                    for mask, row in lists.items():
                        begin = 0
                        for i in holes[mask]+[len(row)]:
                            if begin < i:
                                item = _Batch(a, row, begin, i)
                                put(True, mask, length, start, item, i-begin)
                            begin = i+1
                for query, c, count in soft[x][m]:
                    item = _Batch(query, (c,), 0, 1)
                    put(False, both & m, length, start, item, count)
                    for mask, row in lists.items():
                        valid = len(row)-int(m & rights[x][c] == mask)
                        if valid:
                            item = _Batch(query, row, 0, len(row), c)
                            put(True, mask, length, start, item, valid*count)

    def count(self, mask, length=None, *, absent=True):
        return self.counts.get((absent, mask, length), 0)

    def _letters(self, left):
        if isinstance(left, int):
            yield left
        else:
            mask, lo, hi, depth = left
            letters, rmq = self.rows[mask]
            for i in rmq.report(lo, hi, depth):
                yield letters[i]

    def report(self, mask, length=None, *, absent=True):
        """Yield singletons (a,) or (a, i, j, b) for a + joined[i:j] + b.
        The joined coordinates exclude the outer sentinels. Bit i denotes
        document i. None selects all lengths. Set absent=False for EBFs.
        """
        groups = self.table.get((absent, mask), {})
        lengths = groups if length is None else (length,)
        for n in lengths:
            for start, batch in groups.get(n, ()):
                if n == 1:
                    for b in batch.right:
                        yield (b,)
                    continue
                stop = start+n-2
                for a in self._letters(batch.left):
                    for i in range(batch.lo, batch.hi):
                        b = batch.right[i]
                        if b != batch.skip:
                            if self.reverse:
                                yield b, self.n-stop, self.n-start, a
                            else:
                                yield a, start, stop, b
