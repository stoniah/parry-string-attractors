"""Index one prescribed MAW and EBF membership vector on separate CDAWGs.

Positives are the first p documents. A tag packs a positive count above
the negative bits. Tags are added only for disjoint document sets.
See prescribed.md for the common tree, holes, and range queries.
"""
from collections import defaultdict
from bisect import bisect_left

from ExactLength.collection import _prefix_tree
from ExactLength.index import _Ranges
from ExactLength.names import center_names
from ExactLength.separate import _Tree, _Slice, _paths
from ExactLength.target import _subsets
from Transversals.compact import _Index
from Transversals.containment import _recover


class _Layer:
    def __init__(self, parents):
        self.parents = parents
        self.tree = _Tree(parents)
        self.fixed = [defaultdict(int) for _ in parents]
        self.paths = []


def _layers(record, ids, n):
    """Build both common trees from just one positive input."""
    g, links, alphabet, rev = record
    primary = _prefix_tree(g)[2]
    suffix = [[] for _ in ids]
    for v in range(1, len(ids)):
        suffix[links[v]].append((v, g.initial[v]))
    layers = []
    for children in (primary, suffix):
        parents = [(n, None)]*n
        stack = [(0, None, None)]
        while stack:
            v, last, step = stack.pop()
            if ids[v] is not None:
                if last is not None:
                    parents[ids[v]] = last, alphabet[step]
                last, step = ids[v], None
            for y, a in children[v]:
                stack.append((y, last, a if step is None else step))
        layers.append(_Layer(parents))
    return layers[::-1] if rev else layers


def _cell(cells, rev, x, a, b, tag):
    if b is not None:
        cells[x][(b, a) if rev else (a, b)] += tag


def _project(record, ids, tag, layers, cells, eligible):
    g, links, alphabet, rev = record
    side, other = layers[rev], layers[1-rev]
    parent, level, children, order = _prefix_tree(g)
    bottom = _paths(g, links, alphabet, parent, level)
    left = [0]*len(ids)
    right = [0]*len(ids)
    # First count all branching rows and collect their cells.
    for v, x in enumerate(ids):
        y = ids[links[v]] if v else None
        if v:
            left[links[v]] += 1
        if y is not None:
            a = alphabet[g.initial[v]]
            side.fixed[y][a] += tag
        for b, _, _ in g.edges[v]:
            if b >= len(alphabet):
                continue
            right[v] += 1
            if x is not None:
                other.fixed[x][alphabet[b]] += tag
            if y is not None:
                _cell(cells, rev, y, a, alphabet[b], tag)

    # Count local paths by differences. Project to surviving centers
    # and fill gaps between them in the common tree.
    delta = [0]*len(ids)
    path, active = [], []
    stack = [(0, False)]
    while stack:
        v, done = stack.pop()
        if done:
            path.pop()
            if ids[v] is not None:
                active.pop()
            continue
        path.append(v)
        if ids[v] is not None:
            active.append(level[v])
        for a, last, floor in bottom[v]:
            delta[v] += 1
            if floor:
                delta[path[floor-1]] -= 1
            if not active or active[-1] < floor:
                continue
            lo, hi = active[bisect_left(active, floor)], active[-1]
            b = last if hi == level[v] else alphabet[parent[path[hi+1]][1]]
            side.paths.append((a, ids[path[lo]], ids[path[hi]], b, tag))
        stack.append((v, True))
        stack.extend((y, False) for y, _ in children[v])
    for v in reversed(order):
        if v:
            delta[parent[v][0]] += delta[v]
        if ids[v] is not None and left[v]+delta[v] >= 2 and right[v] >= 2:
            eligible[ids[v]] += tag


def _overlay(side, rev, cells, threshold):
    """Explicit marks and open segments with every positive document."""
    tree = side.tree
    marks = defaultdict(set)
    start, stop = defaultdict(list), defaultdict(int)
    for x, row in enumerate(side.fixed):
        for a in row:
            marks[a].add(x)
    for a, u, v, b, tag in side.paths:
        marks[a].update((u, v))
        start[a, v].append((b, tag))
        stop[a, u] += tag

    segments = []
    for a, mark in marks.items():
        pending = defaultdict(int)
        for x, p in tree.virtual(mark):
            m = pending[x]
            for b, tag in start[a, x]:
                m += tag
                _cell(cells, rev, x, a, b, tag)
            if m:
                side.fixed[x][a] += m
            m -= stop[a, x]
            assert m >= 0
            if not m:
                continue
            assert p != tree.root
            pending[p] += m
            top = tree.step(p, x)
            _cell(cells, rev, p, a, side.parents[top][1], m)
            if top != x and m >= threshold:
                segments.append((tree.tin[x], tree.tin[top], a, m-threshold))
    return segments


def _ranges(side, segments, requests, high, low, emit):
    """All requests are unions of complete consecutive child subtrees.

    Sweep preorder boundaries once. Queries read the difference of two
    prefix sums for exactly one bucket. Clipping uses the inclusive top.
    """
    if not segments or not requests:
        return
    tree = side.tree
    n = len(tree.order)
    adds, stops, events = ([[] for _ in range(n+1)] for _ in range(3))
    for pos, top, a, m in segments:
        for v in _subsets(low & ~m):
            key = (m & high) | v
            adds[pos].append((key, a, tree.depth[tree.order[top]]))
            stops[top].append(key)
    for i, (key, lo, hi, *_) in enumerate(requests):
        events[lo].append((i, key, False))
        events[hi].append((i, key, True))
    letters, depths, sums = defaultdict(list), defaultdict(list), defaultdict(int)
    begin = [None]*len(requests)
    slices = []
    for j in range(n+1):
        for i, key, end in events[j]:
            if end:
                lo, count = begin[i]
                if sums[key] != count:
                    assert sums[key] > count
                    slices.append((i, lo, len(letters[key]), sums[key]-count))
            else:
                begin[i] = len(letters[key]), sums[key]
        for key, a, depth in adds[j]:
            letters[key].append(a)
            depths[key].append(depth)
            sums[key] += 1
        for key in stops[j]:
            sums[key] -= 1
    rmq = {k: _Ranges(v) for k, v in depths.items()}
    for i, lo, hi, count in slices:
        key, _, _, x, mode, cols, skip = requests[i]
        rows = _Slice(letters[key], rmq[key], lo, hi, tree.depth[x])
        emit(mode, x, rows, cols, 0, len(cols), count, skip)


class Prescribed:
    """The first positives inputs must qualify, every later one must fail.

    Each input is (edges, alphabet, reversed) as for SeparateIndex.
    The exponential parameter is the number of negative inputs alone.
    """
    def __init__(self, inputs, positives, *, extra=0):
        graphs = []
        observed = defaultdict(int)
        for edges, alphabet, rev in inputs:
            g = _Index(edges)
            if len(alphabet)+2 != g.sigma or len(set(alphabet)) != len(alphabet):
                raise ValueError('invalid alphabet map')
            graphs.append((g, _recover(g), alphabet, int(rev)))
        if not 1 <= positives <= len(graphs) or extra < 0:
            raise ValueError('expected positive documents and nonnegative extra')
        r = len(graphs)-positives
        unit = 1 << r
        threshold = unit*positives
        low = (1 << (r//2))-1
        high = (unit-1) ^ low

        def columns(m):
            for u in _subsets(high & ~m):
                yield u | (m & low)

        def rows(m):
            for v in _subsets(low & ~m):
                yield (m & high) | v

        names = center_names(graphs)
        freq = defaultdict(int)
        for row in names[:positives]:
            for x in row:
                freq[x] += 1
        common = [x for x in names[0] if freq[x] == positives]
        remap = {x: j for j, x in enumerate(common)}
        ids = [[remap.get(x) for x in row] for row in names]
        n = len(common)
        coord = []
        g, _, _, rev = graphs[0]
        for v, x in enumerate(ids[0]):
            if x is not None:
                start = g.n-g.depth[v]-g.tail[v]-1 if v else 0
                if rev:
                    start = g.n-2-start-g.depth[v]
                coord.append((start, start+g.depth[v]))

        layers = _layers(graphs[0], ids[0], n)
        cells = [defaultdict(int) for _ in common]
        eligible, live = [0]*n, [0]*n
        for i, (record, local) in enumerate(zip(graphs, ids)):
            tag = unit if i < positives else 1 << (i-positives)
            for a in record[2]:
                observed[a] += tag
            for x in local:
                if x is not None:
                    live[x] += tag
            _project(record, local, tag, layers, cells, eligible)
        segments = [_overlay(side, rev, cells, threshold) for rev, side in enumerate(layers)]
        self.counts = defaultdict(int)
        self.table = [{}, {}]

        def put(mode, x, row, cols, lo, hi, count=1, skip=None, rev=False):
            size = (hi-lo-int(skip is not None))*count
            if not size:
                return
            assert size > 0
            where = coord[x] if x is not None else None
            length = where[1]-where[0]+2 if where else 1
            self.table[mode].setdefault(length, []).append((where, rev, row, cols, lo, hi, skip))
            self.counts[mode, length] += size
            self.counts[mode, None] += size

        if set(observed) != set(range(len(observed))):
            raise ValueError('expected dense common codes')
        for a, tag in observed.items():
            if tag == unit-1:
                put(True, None, (), (a,), 0, 1)
        if extra and not r:
            put(True, None, (), range(len(observed), len(observed)+extra), 0, extra)

        for x in range(n):
            # Suppress any negative bits introduced by filling holes.
            keep = (live[x]-threshold) | -unit
            for side in layers:
                for a in side.fixed[x]:
                    side.fixed[x][a] &= keep
            for key, tag in cells[x].items():
                cells[x][key] = tag & keep

        for rev, side in enumerate(layers):
            requests = []
            other = layers[1-rev]
            tree = side.tree
            for x in range(n):
                by_key, rank = defaultdict(list), {}
                for b, tag in sorted(other.fixed[x].items()):
                    if tag >= threshold:
                        for k in columns(tag-threshold):
                            rank[k, b] = len(by_key[k])
                            by_key[k].append(b)
                if not rev:
                    cuts = defaultdict(list)
                    for (a, b), f in sorted(cells[x].items()):
                        if not f:
                            continue
                        if f >= threshold and eligible[x] >= threshold and not (f & eligible[x] & (unit-1)):
                            put(False, x, (a,), (b,), 0, 1)
                        l, q = side.fixed[x][a], other.fixed[x][b]
                        if min(l, q) < threshold:
                            continue
                        inter = l & q & (unit-1)
                        if not inter:
                            k = (l & high) | (q & low)
                            cuts[a, k].append(rank[k, b])
                        elif f == inter:
                            put(True, x, (a,), (b,), 0, 1)
                    for a, tag in side.fixed[x].items():
                        if tag < threshold:
                            continue
                        for k in rows(tag-threshold):
                            cols = by_key.get(k)
                            if cols:
                                first = 0
                                for last in cuts[a, k]+[len(cols)]:
                                    put(True, x, (a,), cols, first, last)
                                    first = last+1
                if not segments[rev]:
                    continue
                # A child with continuation c is exceptional only in
                # buckets containing c. Build those cuts in preorder.
                split = defaultdict(list)
                for y in tree.child[x]:
                    c = side.parents[y][1]
                    l, h = tree.tin[y], tree.tout[y]
                    if eligible[x] >= threshold:
                        for k in columns(eligible[x]-threshold):
                            requests.append((k, l, h, x, False, (c,), None))
                    tag = other.fixed[x].get(c, 0)
                    if tag >= threshold:
                        for k in columns(tag-threshold):
                            split[k].append((l, h, c))
                for k, cols in by_key.items():
                    first = tree.tin[x]+1
                    for l, h, c in split[k]:
                        if first < l:
                            requests.append((k, first, l, x, True, cols, None))
                        if len(cols) > 1:
                            requests.append((k, l, h, x, True, cols, c))
                        first = h
                    if first < tree.tout[x]:
                        requests.append((k, first, tree.tout[x], x, True, cols, None))

            def emit(*args):
                put(*args, rev=rev)
            _ranges(side, segments[rev], requests, high, low, emit)

    def count(self, length=None, *, absent=True):
        return self.counts.get((absent, length), 0)

    def report(self, length=None, *, absent=True):
        """One letter, or (a, i, j, b) with middle from document zero."""
        groups = self.table[absent]
        for n in groups if length is None else (length,):
            for where, rev, row, cols, lo, hi, skip in groups.get(n, ()):
                if where is None:
                    for b in cols:
                        yield (b,)
                    continue
                i, j = where
                for a in row:
                    for k in range(lo, hi):
                        b = cols[k]
                        if b != skip:
                            yield (b, i, j, a) if rev else (a, i, j, b)
