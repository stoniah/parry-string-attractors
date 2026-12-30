"""Occurrence counts and substring containment on edge representatives.

See containment.md for the graph conventions, suffix link recovery and
linear circuit. Edge IDs follow the flattened list of outgoing rows.
"""
from dataclasses import dataclass

from .compact import _Index


def _recover(g):
    """Suffix links by successor blocks and exact-depth ancestor queries."""
    size = len(g.edges)
    tree = [[] for _ in g.edges]
    after = [None]*size
    for v in reversed(range(1, size)):
        # Incoming intervals use lengths, from largest to smallest.
        starts = {g.depth[u]+length: u for u, _, length in g.inc[v]}
        tree[starts[g.depth[v]]].append(v)
        for u, _, length in g.inc[v]:
            if u and after[u] is None:
                after[u] = starts.get(g.minimum[u]+length-1, after[v])

    requests = [[] for _ in g.edges]
    for v in range(1, size-1):
        requests[after[v]].append(v)
    links = [None]*size
    active = {}
    stack = [(0, False)]
    while stack:
        u, leaving = stack.pop()
        if leaving:
            del active[g.depth[u]]
            continue
        active[g.depth[u]] = u
        for v in requests[u]:
            links[v] = active[g.minimum[v]-1]
        stack.append((u, True))
        stack.extend((v, False) for v in tree[u])
    return links


@dataclass(frozen=True)
class Factor:
    """Leftmost occurrence in unpadded coordinates and number of copies."""
    start: int
    stop: int
    copies: int


class OccurrenceIndex:
    """Linear-size circuit for the edge-word occurrence matrix.

    Input is the compact suffix automaton of the padded text. Supply rows
    of (letter, destination, length) in topological order. Optional links
    give the suffix link target node for each internal node. See compact.md.
    """

    def __init__(self, edges, links=None):
        g = self.graph = _Index(edges)
        self.links = links = _recover(g) if links is None else list(links)
        self.ids = []
        self.words = []
        for v, row in enumerate(edges):
            first = len(self.words)
            self.ids.append(range(first, first+len(row)))
            for _, t, size in row:
                start = g.n-g.minimum[v]-size-g.tail[t]-1
                self.words.append(Factor(start, start+g.minimum[v]+1, g.paths[t]))
        n = len(edges)
        m = self.m = len(self.words)

        # First m cells are edge weights. The next m are proper counts.
        # Gates after these hold the suffix sums, then three node arrays.
        suffix = 2*m
        mass, initial, whole = 3*m, 3*m+n, 3*m+2*n
        inputs = [[] for _ in range(3*m+3*n)]
        children = [[] for _ in edges]
        for v in range(1, n-1):
            q = links[v]
            children[q].append(v)
            inputs[whole+v] = [mass+v, whole+q]
            for i in self.ids[v]:
                inputs[m+i] = [initial+v, whole+q]

        # Batch matching outgoing initials against the suffix link parent.
        lookup = [None]*g.sigma
        for v, row in enumerate(edges):
            for i, (b, t, size) in zip(self.ids[v], row):
                lookup[b] = i
                inputs[suffix+i].append(i)
                if t != n-1:
                    inputs[mass+t].extend((mass+v, i))
                    if g.minimum[v]+size == g.minimum[t]:
                        inputs[initial+t] = [initial+v, i]
            for child in children[v]:
                for j, (b, _, _) in zip(self.ids[child], edges[child]):
                    parent = lookup[b]
                    inputs[suffix+j].append(suffix+parent)
                    inputs[m+j].append(suffix+parent)

        # Include the dependency for inversion. Forward evaluation ignores
        # these first m edges. The same schedule works in both directions.
        for i in range(m):
            inputs[i] = [m+i]
        outgoing = [[] for _ in inputs]
        degree = list(map(len, inputs))
        for t, args in enumerate(inputs):
            for s in args:
                outgoing[s].append(t)
        order = [t for t, d in enumerate(degree) if d == 0]
        for s in order:
            for t in outgoing[s]:
                degree[t] -= 1
                if degree[t] == 0:
                    order.append(t)
        assert len(order) == len(inputs)
        self.inputs = inputs
        self.order = order

    def apply(self, weights, *, inverse=False, transpose=False):
        """Apply A, its inverse, its transpose or its inverse transpose.

        A[i,j] counts occurrences of edge word j in edge word i.
        """
        m = self.m
        if len(weights) != m:
            raise ValueError('supply one weight per edge')
        cell = [0]*len(self.inputs)
        cell[:m] = weights
        if transpose:
            if not inverse:
                cell[m:2*m] = weights
            for t in reversed(self.order):
                if t >= m:
                    for s in self.inputs[t]:
                        cell[s] += cell[t]
                elif inverse:
                    cell[m+t] -= cell[t]
        else:
            for t in self.order:
                if t >= m:
                    cell[t] = sum(cell[s] for s in self.inputs[t])
                elif inverse:
                    cell[t] -= cell[m+t]
            if not inverse:
                return [cell[i]+cell[m+i] for i in range(m)]
        return cell[:m]

    def minimal(self, chosen):
        """IDs of the substring-minimal members of a given set of edge IDs."""
        w = [0]*self.m
        for i in chosen:
            if not 0 <= i < self.m:
                raise ValueError('invalid edge ID')
            w[i] = 1
        counts = self.apply(w)
        return [i for i in range(self.m) if w[i] and counts[i] == 1]

    def failures(self):
        """All minimal words missed by some transversal, once per distinct word."""
        flags, _ = self.graph.flags()
        wanted = [[] for _ in self.ids]
        for r in flags:
            wanted[r.prefix].append(r.b)
        lookup = [None]*self.graph.sigma
        chosen = []
        for v, row in enumerate(self.graph.edges):
            for i, (b, _, _) in zip(self.ids[v], row):
                lookup[b] = i
            chosen.extend(lookup[b] for b in wanted[v])
        return [self.words[i] for i in self.minimal(chosen)]
