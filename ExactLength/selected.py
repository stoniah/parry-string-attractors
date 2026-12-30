"""Prescribed EBF membership for chosen lengths, with no mask-size limit."""
from collections import defaultdict

from ExactLength.collection import _prefix_tree
from ExactLength.names import center_names
from ExactLength.separate import _paths
from Transversals.compact import _Index
from Transversals.containment import _recover


def _local(record, ids, lengths):
    g, links, alphabet, rev = record
    parent, level, children, _ = _prefix_tree(g)
    bottom = _paths(g, links, alphabet, parent, level)
    chosen = [lengths is None or g.depth[v]+2 in lengths for v in range(len(ids))]
    left, right = [0]*len(ids), [0]*len(ids)
    present = [[] for _ in ids]
    for v in range(len(ids)):
        if v:
            left[links[v]] += 1
        for b, _, _ in g.edges[v]:
            if b < len(alphabet):
                right[v] += 1
                if v and chosen[links[v]]:
                    present[links[v]].append((alphabet[g.initial[v]], alphabet[b]))

    stack = [(0, False)]
    active, path = [], []
    while stack:
        v, done = stack.pop()
        if done:
            path.pop()
            if chosen[v]:
                active.pop()
            continue
        path.append(v)
        if chosen[v]:
            active.append(v)
        for a, last, floor in bottom[v]:
            for u in reversed(active):
                if level[u] < floor:
                    break
                left[u] += 1
                b = last if u == v else alphabet[parent[path[level[u]+1]][1]]
                if b is not None:
                    present[u].append((a, b))
        stack.append((v, True))
        stack.extend((y, False) for y, _ in children[v])

    for v, pairs in enumerate(present):
        if left[v] >= 2 and right[v] >= 2:
            start = g.n-g.depth[v]-g.tail[v]-1 if v else 0
            if rev:
                start = g.n-2-start-g.depth[v]
            for a, b in pairs:
                key = (b, ids[v], a) if rev else (a, ids[v], b)
                yield key, (start, start+g.depth[v])


class Selected:
    """Supply the first p documents as positives. None selects all lengths."""
    def __init__(self, inputs, positives, lengths=None):
        graphs = []
        for edges, alphabet, rev in inputs:
            g = _Index(edges)
            graphs.append((g, _recover(g), alphabet, int(rev)))
        if not 1 <= positives <= len(graphs):
            raise ValueError('expected positive documents')
        if lengths is not None:
            lengths = set(lengths)
        names = center_names(graphs)
        entries = {}
        for d, (record, ids) in enumerate(zip(graphs, names)):
            for key, coord in _local(record, ids, lengths):
                if d == 0:
                    entries[key] = [1, coord]
                elif d < positives:
                    if key in entries:
                        entries[key][0] += 1
                else:
                    entries.pop(key, None)
        self.by_length = defaultdict(list)
        self.total = 0
        for (a, _, b), (count, (i, j)) in entries.items():
            if count == positives:
                self.by_length[j-i+2].append((a, i, j, b))
                self.total += 1

    def count(self, length=None):
        return self.total if length is None else len(self.by_length.get(length, ()))

    def report(self, length=None):
        for n in self.by_length if length is None else (length,):
            yield from self.by_length.get(n, ())
