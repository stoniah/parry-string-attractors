"""Verify arbitrary sets of positions from a CDAWG. See marked.md.

The reference implementation uses persistent AVL joins to balance the
grammar. This gives O((e+g) log(n+2)) time for e edges and g marks.
"""
from .compact import _Index


class _Grammar:
    """Terminal zero is a text position. Other terminals are edge IDs."""

    def __init__(self, terminals):
        self.pair = [None]*terminals
        self.height = [0]*terminals
        self.width = [1]+[0]*(terminals-1)

    def _node(self, x, y):
        assert abs(self.height[x]-self.height[y]) <= 1
        self.pair.append((x, y))
        self.height.append(1+max(self.height[x], self.height[y]))
        self.width.append(self.width[x]+self.width[y])
        return len(self.pair)-1

    def _balance(self, x, y):
        h = self.height
        if h[x] > h[y]+1:
            a, b = self.pair[x]
            if h[a] >= h[b]:
                return self._node(a, self._node(b, y))
            c, d = self.pair[b]
            return self._node(self._node(a, c), self._node(d, y))
        if h[y] > h[x]+1:
            a, b = self.pair[y]
            if h[b] >= h[a]:
                return self._node(self._node(x, a), b)
            c, d = self.pair[a]
            return self._node(self._node(x, c), self._node(d, b))
        return self._node(x, y)

    def join(self, x, y):
        if x is None:
            return y
        if self.height[x] > self.height[y]+1:
            a, b = self.pair[x]
            return self._balance(a, self.join(b, y))
        if self.height[y] > self.height[x]+1:
            a, b = self.pair[y]
            return self._balance(self.join(x, a), b)
        return self._node(x, y)

    def distances(self, root, marks):
        """Minimum number of positions before a mark following each symbol."""
        inf = self.width[root]
        dist = [inf]*len(self.pair)
        for pos in marks:
            if not 0 <= pos < inf:
                raise ValueError('mark outside text')
            v = root
            while self.pair[v] is not None:
                x, y = self.pair[v]
                if pos < self.width[x]:
                    v = x
                else:
                    pos -= self.width[x]
                    dist[x] = min(dist[x], pos)
                    v = y
            assert v == 0
        for v in reversed(range(len(self.pair))):
            if self.pair[v] is not None and dist[v] < inf:
                x, y = self.pair[v]
                dist[y] = min(dist[y], dist[v])
                dist[x] = min(dist[x], dist[v]+self.width[y])
        return dist


class MarkIndex:
    """The same length-labelled graph as compact.shortest_cdawg.

    The text has two sentinel characters numbered k and k+1, in that order.
    Marks and reported intervals are relative to the original unpadded word.
    """

    def __init__(self, edges):
        graph = _Index(edges)
        self.n = graph.n-2
        k = graph.sigma-2
        self.grammar = g = _Grammar(1+sum(map(len, edges)))
        self.targets = []
        partial = [None]*len(edges)
        token = 0
        for v in range(1, len(edges)):
            block = None
            for u, b, offset in sorted(graph._parts(v, 0), key=lambda p: p[2]):
                # The last position contributed by this incoming edge
                # corresponds to the shortest path to u, then the edge.
                token += 1
                if b < k:
                    length = graph.minimum[u]+1
                    start = graph.n-graph.tail[v]-graph.depth[v]+offset
                    if u:
                        start += g.width[partial[u]]
                    self.targets.append((token, length, start-1, graph.paths[v]))
                # Append all but the last position, then put the edge token
                # immediately before that last (still pending) position.
                if block is not None:
                    block = g.join(block, 0)
                if u:
                    block = g.join(block, partial[u])
                block = g.join(block, token)
            partial[v] = block
        self.root = g.join(partial[-1], 0)
        assert g.width[self.root] == graph.n

    def shortest(self, marks):
        """Return None if valid, else (start, stop, copies) for a shortest miss."""
        def padded():
            for i in marks:
                if not 0 <= i < self.n:
                    raise ValueError('mark outside text')
                yield i+1
        dist = self.grammar.distances(self.root, padded())
        best = min(((length, start, copies) for token, length, start, copies in self.targets
                    if dist[token] >= length), default=None)
        if best is None:
            return None
        length, start, copies = best
        return start, start+length, copies
