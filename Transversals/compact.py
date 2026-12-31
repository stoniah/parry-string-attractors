"""Shortest failures from a CDAWG with edge initials and lengths, without text access.

See compact.md for the input conventions and correctness argument.
All internal offsets include the left sentinel. Output offsets exclude it.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Certificate:
    start: int
    stop: int
    marks: tuple          # one uncovered position per letter
    choices: tuple        # exact number of choices per letter
    shortest: tuple       # (first start, number of occurrences) per shortest word


@dataclass(frozen=True)
class _Record:
    a: int
    b: int
    length: int
    prefix: int           # node for t minus its final letter
    dest: int             # destination of b-edge from prefix
    width: int            # length of this edge


class _Index:
    def __init__(self, edges):
        self.edges = edges
        self.sigma = len(edges[0])
        self.paths = [0]*len(edges)
        self.paths[-1] = 1
        self.tail = [0]*len(edges)
        self.depth = [0]*len(edges)
        self.inc = [[] for _ in edges]
        self.minimum = [None]*len(edges)
        self.minimum[0] = 0
        self.initial = [None]*len(edges)
        for v in reversed(range(len(edges)-1)):
            for _, t, size in edges[v]:
                self.paths[v] += self.paths[t]
                self.tail[v] = max(self.tail[v], size+self.tail[t])
        for v, row in enumerate(edges):
            for a, t, size in row:
                self.depth[t] = max(self.depth[t], self.depth[v]+size)
                self.inc[t].append((v, a, size))
                length = self.minimum[v]+size
                if self.minimum[t] is None or length < self.minimum[t]:
                    self.minimum[t] = length
                    self.initial[t] = self.initial[v] if v else a
        self.n = self.depth[-1]
        self.freq = [0]*self.sigma
        self.first = [0]*self.sigma
        for a, t, size in edges[0]:
            self.freq[a] = self.paths[t]
            self.first[a] = self.n-size-self.tail[t]

    def flags(self):
        """Return the candidate family before substring containment filtering."""
        gap = [self.n]*self.sigma
        requests = [[] for _ in self.edges]
        flagged = []
        for v in range(1, len(self.edges)-1):
            a = self.initial[v]
            for b, t, size in self.edges[v]:
                r = _Record(a, b, self.minimum[v]+1, v, t, size)
                if a == b:
                    gap[a] = min(gap[a], r.length-1)
                    requests[t].append(r)
                elif self.paths[t] < self.freq[b]:
                    flagged.append(r)

        # Missing extensions have zero count. Timestamp rows by node index.
        lookup = [(-1, 0)]*self.sigma
        for v, group in enumerate(requests):
            for b, t, _ in self.edges[v]:
                lookup[b] = v, self.paths[t]
            for r in group:
                stamp, value = lookup[r.a]
                more = value if stamp == v and r.width == gap[r.a] else 0
                if self.paths[r.prefix]+more > 2*self.paths[v]:
                    flagged.append(r)
        return flagged, gap

    def shortest(self):
        """Return all records with the minimum flagged length."""
        flagged, gap = self.flags()
        length = min((r.length for r in flagged), default=None)
        return [r for r in flagged if r.length == length], gap

    def start(self, r):
        return self.n-r.length-(r.width-1)-self.tail[r.dest]

    def _parts(self, v, offset):
        # The strings reaching v have consecutive lengths. Each incoming
        # edge contributes an interval of first letters in decreasing length.
        for u, a, width in self.inc[v]:
            yield u, a, offset+self.depth[v]-self.depth[u]-width

    def _char(self, pos):
        v, base = len(self.edges)-1, 0
        while True:
            # Find the rightmost block start at or before pos.
            base, v, a = max((i, u, a) for u, a, i in self._parts(v, base) if i <= pos)
            if not v:
                return a

    def _slice(self, lo, hi):
        """Counts and one representative for each letter in a single interval."""
        copies = [0]*len(self.edges)
        base = [0]*len(self.edges)
        count = [0]*self.sigma
        rep = [-1]*self.sigma
        sizes = [1]*len(self.edges)
        for v in range(1, len(self.edges)):
            sizes[v] = sum(sizes[u] for u, _, _ in self.inc[v])
        # Only partial expansions need an explicit walk. Full expansions
        # are accumulated and propagated together in reverse node order.
        stack = [(len(self.edges)-1, 0)]
        while stack:
            v, start = stack.pop()
            for u, a, i in self._parts(v, start):
                j = i+sizes[u]
                if hi <= i or j <= lo:
                    continue
                if not u:
                    count[a] += 1
                    rep[a] = i
                elif lo <= i and j <= hi:
                    copies[u] += 1
                    base[u] = i
                else:
                    stack.append((u, i))
        for v in reversed(range(1, len(self.edges))):
            if copies[v]:
                for u, a, i in self._parts(v, base[v]):
                    if u:
                        copies[u] += copies[v]
                        base[u] = i
                    else:
                        count[a] += copies[v]
                        rep[a] = i
        return count, rep

    def _outside(self, large, small, forbid=None):
        """Length of a tail in large but not small, avoiding an optional initial.

        A locus (v, h) has h forced characters left before reaching node v.
        The smaller tail language is included in the larger one. There is
        a strict count gap after the optional exclusion.
        """
        v, p = large
        u, q = small
        if p:
            # A strict residual gap implies the shared forced initial is allowed.
            forbid = None
        matched = 0
        lookup = [(-1, None)]*self.sigma
        while True:
            assert p <= q and (not p or forbid is None)
            matched += p
            q -= p
            if q:
                forced = self._char(self.n-self.tail[u]-q)
                # Take a different initial whenever possible. Only the
                # excluded-initial step can need to follow the forced edge.
                for a, t, length in self.edges[v]:
                    if a != forbid and a != forced:
                        return matched+length+self.tail[t]
            else:
                for a, dest, length in self.edges[u]:
                    lookup[a] = (u, (dest, length))
            for a, t, length in self.edges[v]:
                if a == forbid:
                    continue
                if q:
                    other = (u, q) if a == forced else None
                else:
                    stamp, edge = lookup[a]
                    other = edge if stamp == u else None
                if other is None:
                    return matched+length+self.tail[t]
                if self.paths[t] > self.paths[other[0]]:
                    v, p = t, length
                    u, q = other
                    forbid = None
                    break
            else:
                raise AssertionError('no continuation with strict count gap')

    def certificate(self):
        rows, gap = self.shortest()
        if not rows:
            return None
        r = min(rows, key=self.start)
        a, b = r.a, r.b
        start = self.start(r)
        freq = self.paths[r.dest]
        if a != b:
            d = r.length-1
            # Find a failed prefix extension and a failed suffix extension.
            alt = next(size+self.tail[t] for c, t, size in self.edges[r.prefix] if c != b)
            row = self.n-alt-d
            y = next((t, size-1) for c, t, size in self.edges[0] if c == b)
            tail = self._outside(y, (r.dest, r.width-1))
            end = self.n-tail-1
            used, mark = self._slice(row, row+d)
            mark[b] = end
            used[b] = 1
            covered = [freq*m for m in used]
        else:
            d = gap[a]
            # An occurrence of (aU)^h at a chain end with no preceding aU.
            tail = self._outside((r.prefix, 0), (r.dest, r.width-d), a)
            row = self.n-tail-(r.length-1)
            used, mark = self._slice(row, row+d)
            long_chains = freq
            if r.width == d:
                long_chains -= sum(self.paths[t] for c, t, _ in self.edges[r.dest] if c == a)
            h = (r.length-1)//d
            covered = [(freq+(h-1)*long_chains)*m for m in used]
            covered[a] += long_chains

        choices = tuple(f-c for f, c in zip(self.freq[:-2], covered))
        marks = tuple((self.first[x] if i < 0 else i)-1 for x, i in enumerate(mark[:-2]))
        assert min(choices) >= 1
        return Certificate(start-1, start-1+r.length, marks, choices,
                           tuple((self.start(t)-1, self.paths[t.dest]) for t in rows))


def shortest_cdawg(edges):
    """Return None if every transversal works. Otherwise give a Certificate.

    Supply the CDAWG of #word$ with source first, sink last, in topological
    order, and dense integer letters followed by two fresh sentinel codes.
    Edges are (initial, destination, length). No text access, edge strings
    or suffix links are required.
    """
    return _Index(edges).certificate()
