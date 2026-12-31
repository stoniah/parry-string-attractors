"""Binary SLP balancing for the marked CDAWG index. See deletion.md.

Based on Ganardi, Jeż and Lohrey, Balancing Straight-Line Programs,
Proposition 2.3 and Theorem 1.2. Expanded length includes all terminals.
"""
from .compact import _Index
from .marked import MarkIndex, _Grammar


class _Rules:
    distances = _Grammar.distances

    def __init__(self, terminals):
        self.terminals = terminals
        self.pair = [None]*terminals
        self.width = [1]+[0]*(terminals-1)
        self.length = [1]*terminals
        self.height = [0]*terminals

    def cat(self, x, y):
        if x is None:
            return y
        if y is None:
            return x
        self.pair.append((x, y))
        self.length.append(self.length[x]+self.length[y])
        self.width.append(self.width[x]+self.width[y])
        self.height.append(1+max(self.height[x], self.height[y]))
        return len(self.pair)-1

    def suffixes(self, seq, flip=False):
        """One rule per suffix, reversing the concatenation order if requested."""
        def join(a, b):
            return self.cat(b, a) if flip else self.cat(a, b)

        out = [None]*(len(seq)+1)
        # Consecutive runs of equal ceil(log2(suffix weight)).
        # In a run [l,r] the pivot is r. Recurse only on paired [l,r).
        r = len(seq)-1
        tail = 0
        while r >= 0:
            tail += self.length[seq[r]]
            level = (tail-1).bit_length()
            l = r
            while l and (tail+self.length[seq[l-1]]-1).bit_length() == level:
                l -= 1
                tail += self.length[seq[l]]
            out[r] = join(seq[r], out[r+1])
            if l < r:
                paired = [join(seq[i], seq[i+1] if i+1 < r else None)
                          for i in range(l, r, 2)]
                suffix = self.suffixes(paired, flip)
                for i in range(l, r):
                    # An even offset starts at a whole pair. An odd one
                    # contributes one letter before the next pair suffix.
                    x = suffix[(i-l+1)//2]
                    if (i-l) % 2:
                        x = join(seq[i], x)
                    out[i] = join(x, out[r])
            r = l-1
        return out

    def balance(self, root):
        """Every raw symbol must be reachable. IDs grow from children to parents."""
        copies = [0]*len(self.pair)
        copies[root] = 1
        for v in reversed(range(self.terminals, len(copies))):
            a, b = self.pair[v]
            copies[a] += copies[v]
            copies[b] += copies[v]
        assert min(copies) > 0
        # Both coordinates of the difference are monotone in opposite
        # directions. Equal ranks pick disjoint symmetric centroid paths.
        lim = self.length[root].bit_length()
        rank = [lim+s.bit_length()-c.bit_length() for s,c in zip(self.length, copies)]
        chains = [[] for _ in range(2*lim+1)]
        child = [None]*len(copies)
        head = [True]*len(copies)
        for v in range(self.terminals, len(copies)):
            for u in self.pair[v]:
                if rank[u] == rank[v]:
                    assert child[v] is None and head[u]
                    child[v] = u
                    head[u] = False
        for v in range(self.terminals, len(copies)):
            if head[v]:
                chains[rank[v]].append(v)
        g = _Rules(self.terminals)
        mapped = list(range(self.terminals))+[None]*(len(copies)-self.terminals)
        for bucket in chains:
            for v in bucket:
                left, right, steps = [], [], []
                while child[v] is not None:
                    a, b = self.pair[v]
                    steps.append((v, len(left), len(right)))
                    if child[v] == a:
                        right.append(mapped[b])
                    else:
                        left.append(mapped[a])
                    v = child[v]
                a, b = self.pair[v]
                center = mapped[v] = g.cat(mapped[a], mapped[b])
                pre, post = g.suffixes(left), g.suffixes(right, flip=True)
                for u, i, j in steps:
                    mapped[u] = g.cat(g.cat(pre[i], center), post[j])
        return g, mapped[root]


def _ordered(graph, v, method, incoming):
    if incoming is not None:
        return incoming[v]  # trusted copy of graph.inc[v] in descending upper length
    row = graph.inc[v]
    def high(edge):
        u, _, d = edge
        return graph.depth[u]+d
    if method == 'sort':
        return sorted(row, key=high, reverse=True)
    if method != 'chain':
        raise ValueError("use 'sort', 'chain' or supply ordered incoming lists")
    by_end = {high(edge): edge for edge in row}
    result = []
    cursor = graph.depth[v]
    for _ in row:
        edge = by_end[cursor]
        result.append(edge)
        u, _, d = edge
        cursor = graph.minimum[u]+d-1
    return result


class BalancedMarks(MarkIndex):
    """Same interface as MarkIndex. Linear space, including temporary rules.

    Default comparison sorts. 'chain' relies on dictionary performance.
    Optional incoming[v] lists (tail, initial, arc length) by decreasing
    maximum path length into v. Graph consistency is a precondition.
    """
    def __init__(self, edges, method='sort', incoming=None):
        graph = _Index(edges)
        self.n = graph.n-2
        k = graph.sigma-2
        raw = _Rules(1+sum(map(len, edges)))
        self.targets = []
        partial = [None]*len(edges)
        token = 0
        for v in range(1, len(edges)):
            block = None
            cursor = graph.depth[v]
            for u, b, d in _ordered(graph, v, method, incoming):
                assert cursor == graph.depth[u]+d
                cursor = graph.minimum[u]+d-1
                token += 1
                if b < k:
                    start = graph.n-graph.tail[v]-graph.minimum[u]-d-1
                    self.targets.append((token, graph.minimum[u]+1, start, graph.paths[v]))
                if block is not None:
                    block = raw.cat(block, 0)
                block = raw.cat(raw.cat(block, partial[u]), token)
            assert cursor == graph.minimum[v]-1
            partial[v] = block
        self.grammar, self.root = raw.balance(raw.cat(partial[-1], 0))
        assert self.grammar.width[self.root] == graph.n
