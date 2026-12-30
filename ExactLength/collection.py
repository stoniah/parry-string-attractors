"""Exact MAW/EBF membership masks with word-sized document masks.

Build directly from edges (initial, destination, length) of the padded
collection. See collection.md. No text or suffix-link input is required.
"""
from collections import defaultdict
from dataclasses import dataclass

from ExactLength.index import _Ranges
from Transversals.compact import _Index
from Transversals.containment import _recover


@dataclass
class _Slice:
    letters: list
    lo: int
    hi: int


@dataclass
class _Batch:
    # Rows are a letter, a list slice or a clipped Cartesian-tree query.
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


def _sink_documents(g, docs, sigma, reverse):
    """Scan sink blocks in text order. Each non-marker block is monochrome."""
    high = {g.depth[u]+t: (u, b, t) for u, b, t in g.inc[-1]}
    sizes = [0]*docs
    colors = {}
    cursor, doc = g.n, -1
    while cursor:
        u, b, t = high[cursor]
        width = g.depth[u]-g.minimum[u]+1
        if not u and b >= sigma:
            doc += 1
        else:
            assert 0 <= doc < docs
            index = docs-1-doc if reverse else doc
            colors[u, b] = 1 << index
            sizes[index] += width
        cursor -= width
    assert doc == docs
    return tuple(sizes), colors


class CollectionIndex:
    def __init__(self, edges, lengths=None, *, documents=None, reverse=False, extra=0, target=None):
        """Supply the document count or the lengths in original order.
        Lengths are recovered as self.lengths. Reverse the entire joined text if
        reverse=True. The real alphabet is dense before all separator codes.
        Optionally include extra letters absent from the entire collection.
        With a nonzero target, only MAWs with that mask are indexed.
        """
        if any(not u < v < len(edges) for u, row in enumerate(edges)
               for _, v, _ in row):
            raise ValueError("supply the padded graph in topological order")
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
        docs = len(lengths) if documents is None and lengths is not None else documents
        if not docs or docs < 1 or docs >= g.sigma or extra < 0:
            raise ValueError('incompatible document count, alphabet or padding')
        self.full = (1 << docs)-1
        sigma = g.sigma-docs-1
        if target is not None and not 1 <= target <= self.full:
            raise ValueError('invalid MAW mask')
        self.lengths, ending = _sink_documents(g, docs, sigma, reverse)
        if lengths is not None and tuple(lengths) != self.lengths:
            raise ValueError('document lengths disagree with the sink partition')

        colors = [0]*sink
        rights = [{} for _ in range(sink)]
        for u in reversed(range(sink)):
            for b, v, size in edges[u]:
                if b < sigma:
                    m = colors[v] if v != sink else ending[u, b]
                    rights[u][b] = m
                    colors[u] |= m
                elif u:
                    assert v == sink
                    colors[u] |= ending[u, b]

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

        # Append in preorder. Only masks of actual paths have lists.
        letters, keys = defaultdict(list), defaultdict(list)
        soft = [defaultdict(list) for _ in range(sink)]
        spans = [{} for _ in range(sink)]

        def extend(x, m, lo, hi, count):
            prior = spans[x].get(m)
            if prior is not None:
                l, r, n = prior
                lo, hi, count = min(lo, l), max(hi, r), count+n
            spans[x][m] = lo, hi, count

        for x in order:
            for m, a, c, floor in bottom[x]:
                if target is not None and m != target:
                    continue
                i = len(letters[m])
                letters[m].append(a)
                keys[m].append(floor)
                extend(x, m, i, i+1, 1)
                soft[x][m].append((a, c, 1))
        self.rows = {m: (row, _Ranges(keys[m])) for m, row in letters.items()}

        # A span need only enclose the passing bottoms within its subtree.
        # Threshold filtering at an ancestor can never revive a failed bottom.
        for x in reversed(order):
            for y, b in children[x]:
                for m, (lo, hi, size) in spans[y].items():
                    crossing = size-stops.get((x, b, m), 0)
                    assert crossing >= 0
                    if crossing:
                        extend(x, m, lo, hi, crossing)
                        query = (m, lo, hi, level[x])
                        soft[x][m].append((query, b, crossing))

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

            # Each mask at this center pays for one column scan.
            for m in set(lefts) | set(soft[x]):
                # Missing intervals run DOWN a column within the explicit rows.
                # A nonempty present cell is always treated separately.
                explicit = lefts.get(m, ())
                names = [a for a, _ in explicit]
                cursor = {}

                def gap(b, end):
                    begin = cursor.get(b, 0)
                    if begin < end:
                        left = _Slice(names, begin, end)
                        put(True, m & rights[x][b], length, start,
                            _Batch(left, (b,), 0, 1), end-begin)

                for i, (a, entries) in enumerate(explicit):
                    for b, present in entries.items():
                        gap(b, i)
                        cursor[b] = i+1
                        mask = m & rights[x][b]
                        item = _Batch(a, (b,), 0, 1)
                        put(True, mask & ~present, length, start, item, 1)
                        put(False, both & present, length, start, item, 1)

                whole = spans[x].get(m)
                full = []
                for b, r in rights[x].items():
                    gap(b, len(names))
                    if whole is None:
                        continue
                    mask = m & r
                    if mask == m:
                        full.append(b)
                    elif mask:
                        # b cannot be forced for a row of mask m.
                        lo, hi, size = whole
                        left = (m, lo, hi, level[x])
                        put(True, mask, length, start,
                            _Batch(left, (b,), 0, 1), size)
                for query, c, count in soft[x].get(m, ()):
                    item = _Batch(query, (c,), 0, 1)
                    put(False, both & m, length, start, item, count)
                    assert m & rights[x][c] == m
                    if len(full) > 1:
                        item = _Batch(query, full, 0, len(full), c)
                        put(True, m, length, start, item, (len(full)-1)*count)

    def count(self, mask, length=None, *, absent=True):
        return self.counts.get((absent, mask, length), 0)

    def _letters(self, left):
        if isinstance(left, int):
            yield left
        elif isinstance(left, _Slice):
            for i in range(left.lo, left.hi):
                yield left.letters[i]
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
