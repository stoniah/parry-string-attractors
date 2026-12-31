"""Static weighted internal matching on the edge dictionary of a bare CDAWG."""
from bisect import bisect_left
from .compact import _Index


class WeightedIndex:
    """Edges as in compact.md, integer weights in flattened outgoing order.

    Query [lo, hi) in the unpadded word. Both guards are excluded.
    No suffix links, edge order or text access are required.
    """

    def __init__(self, edges, weights):
        g = _Index(edges)
        n = len(edges)
        self.n = g.n - 2
        self.low, self.high = g.minimum, g.depth
        self.weight = list(weights)
        self.arcs = arcs = [(v, z, d) for v, row in enumerate(edges) for _, z, d in row]
        m = len(arcs)
        if len(weights) != m:
            raise ValueError("one weight per edge required")
        self.levels = m.bit_length()
        inc = [[] for _ in edges]
        for i, (v, z, d) in enumerate(arcs):
            inc[z].append((g.depth[v]+d, i))
        self.inc = inc
        self.parent = parent = [None] * n
        sibling = [None] * m
        anchor = [None] * n
        children = [[] for _ in edges]
        for z in reversed(range(1, n)):
            row = inc[z]
            row.sort()
            parent[z] = row[-1][1]
            children[arcs[parent[z]][0]].append(z)
            for k, (_, i) in enumerate(row):
                v = arcs[i][0]
                if k:
                    sibling[i] = row[k-1][1]
                if v and anchor[v] is None:
                    anchor[v] = arcs[sibling[i]][0] if k else anchor[z]

        # Exact depths in the active longest path. Root and sink link to root.
        ask = [[] for _ in edges]
        for v in range(1, n-1):
            ask[anchor[v]].append(v)
        link = [0]*n
        path, depths = [], []
        self.up = [[] for _ in edges]
        stack = [(0, False)]
        while stack:
            v, leaving = stack.pop()
            if leaving:
                path.pop()
                depths.pop()
                continue
            if v:
                self.up[v] = [path[-(1 << j)] for j in range(len(path).bit_length())]
            path.append(v)
            depths.append(g.depth[v])
            for u in ask[v]:
                k = bisect_left(depths, g.minimum[u]-1)
                assert depths[k] == g.minimum[u]-1
                link[u] = path[k]
            stack.append((v, True))
            stack.extend((u, False) for u in children[v])

        # An arc emits its own weight plus a shifted path.
        self.shift = []
        for i, (v, z, _) in enumerate(arcs):
            f = sibling[i]
            self.shift.append((link[v], link[z] if f is None else arcs[f][0], f))

        self.total = [0]*m
        self.potential = [0]*n
        events = [(g.depth[v], 1, v) for v in range(1, n)]
        events.extend((g.minimum[v]+d, 0, i) for i, (v, _, d) in enumerate(arcs))
        for _, kind, i in sorted(events):
            if kind:
                e = parent[i]
                self.potential[i] = self.potential[arcs[e][0]] + self.total[e]
            else:
                u, r, f = self.shift[i]
                self.total[i] = (self.weight[i]+self.potential[r]-self.potential[u]
                                 + (0 if f is None else self.total[f]))

        # Lift the unique child covering more than half of a sequence.
        inner = [None]*m
        for i, (_, _, d) in enumerate(arcs):
            step = self._part(i, d//2+1)
            if step and 2*arcs[step[0]][2] > d:
                inner[i] = step
        self.inner = self._lift(inner)
        outer = [None]*n
        for z in range(1, n):
            def width(pair):
                u = arcs[pair[1]][0]
                return self.high[u]-self.low[u]+1
            e = max(inc[z], key=width)[1]
            v, _, d = arcs[e]
            outer[z] = (v, d, self.total[e])
        self.outer = self._lift(outer)

    def _lift(self, base):
        result = [base]
        for _ in range(1, self.levels):
            prev = result[-1]
            layer = [None]*len(base)
            for i, a in enumerate(prev):
                if a and (b := prev[a[0]]):
                    layer[i] = (b[0], a[1]+b[1], a[2]+b[2])
            result.append(layer)
        return result

    def _part(self, i, t):
        """One-based cell t. Return child, offset, contribution before its prefix."""
        root = int(self.arcs[i][0] == 0)
        if t <= root:
            return None
        u, r, f = self.shift[i]
        p = self.high[u]+t-root
        if p > self.high[r]:
            j = f
            v = r
        else:
            z = r
            for k in reversed(range(len(self.up[z]))):
                if k < len(self.up[z]) and self.high[self.up[z][k]] >= p:
                    z = self.up[z][k]
            j = self.parent[z]
            v = self.arcs[j][0]
        return (j, root+self.high[v]-self.high[u],
                self.weight[i]+self.potential[v]-self.potential[u])

    def _prefix(self, i, t):
        answer = 0
        while True:
            for layer in reversed(self.inner):
                a = layer[i]
                if a and a[1] < t <= a[1]+self.arcs[a[0]][2]:
                    i, offset, value = a
                    t -= offset
                    answer += value
            a = self._part(i, t)
            if a is None:
                return answer+self.weight[i]
            i, offset, value = a
            t -= offset
            answer += value

    def query(self, lo, hi):
        if not 0 <= lo <= hi <= self.n:
            raise ValueError("invalid interval")
        if lo == hi:
            return 0
        z = len(self.low)-1
        s, length = self.n+1-lo, hi-lo
        answer = 0
        while z:
            for layer in reversed(self.outer):
                a = layer[z]
                if not a:
                    continue
                v, d, value = a
                if self.low[v] <= s-d <= self.high[v] and (s <= length or s-d >= length):
                    if s <= length:
                        answer += value
                    z, s = v, s-d
            if z:
                row = self.inc[z]
                i = row[bisect_left(row, (s,))][1]
                v, _, d = self.arcs[i]
                if s <= length:
                    answer += self.total[i]
                elif s-d < length:
                    answer += self._prefix(i, length-(s-d))
                z, s = v, s-d
        return answer
