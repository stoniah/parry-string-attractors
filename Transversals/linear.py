"""Certifying linear recognizer for words on which every transversal works.

Positions are zero-based. See linear.md for the two certificate formats.
"""
from dataclasses import dataclass

from .transversals import canonical


@dataclass(frozen=True)
class Grammar:
    # Each nonempty rule has its letter as index (in order of first use).
    # (l, r, 1) -> L x R, (l, l, p) -> L (x L)^p, -1 means empty.
    rules: tuple
    root: int

    def expand(self):
        """Generate the canonical word by an iterative in-order walk."""
        stack = [self.root]
        while stack:
            event = stack.pop()
            if isinstance(event, tuple):
                yield event[0]
            elif event != -1:
                l, r, p = self.rules[event]
                for _ in range(p):
                    stack.extend((r, (event,)))
                stack.append(l)


@dataclass(frozen=True)
class Failure:
    # No copy of w[start:stop] hits any position in marks.
    start: int
    stop: int
    marks: tuple


def _separate(w, rank, x):
    """Extract a missed factor at a failed grouped Cartesian node."""
    n = len(w)
    blocks = []
    cuts = []
    first = 0
    for i in range(n+1):
        if i == n or rank[w[i]] < rank[x]:
            if cuts:
                blocks.append([first-1, *cuts, i])
                cuts = []
            first = i+1
        elif w[i] == x:
            cuts.append(i)

    def witness(start, stop, copies):
        covered = bytearray(n)
        for a, b in copies:
            covered[a:b] = b'\x01'*(b-a)
        marks = [-1]*len(rank)
        for i, c in enumerate(w):
            if not covered[i]:
                marks[c] = i
        assert min(marks) >= 0
        return Failure(start, stop, tuple(marks))

    for step in (1, -1):
        rows = []
        for block in blocks:
            for j in range(1, len(block)-1):
                u, v = block[j], block[j+step]
                rows.append((u, abs(v-u)))
        ref, common = rows[0]
        for u, length in rows[1:]:
            limit = min(common, length)
            i = 0
            while i < limit and w[u+step*i] == w[ref+step*i]:
                i += 1
            common = i
        size = common+1

        def segment(i):
            return (i, i+size) if step == 1 else (i+1-size, i+1)

        copies = []
        for u, length in rows:
            if length < size:
                continue
            a, b = segment(u)
            if not copies or w[a:b] == w[copies[0][0]:copies[0][1]]:
                copies.append((a, b))
        if copies:
            return witness(*copies[0], copies)

    # All rows agree on both sides. Only the exponents can differ.
    longest = max(b[-1]-b[0] for b in blocks)
    copies = [(b[0]+1, b[-1]) for b in blocks if b[-1]-b[0] == longest]
    return witness(*copies[0], copies)


def certify_dense(word):
    """Deterministic O(n) for integers in [0,n). Labels in order of first use."""
    n = len(word)
    if not n:
        return Grammar((), -1)

    index = [-1]*n
    freq, w = [], []
    for c in word:
        if not 0 <= c < n:
            raise ValueError('expected dense letters in [0,n)')
        if index[c] == -1:
            index[c] = len(freq)
            freq.append(0)
        x = index[c]
        freq[x] += 1
        w.append(x)

    buckets = [[] for _ in range(n+1)]
    for x, f in enumerate(freq):
        buckets[f].append(x)
    rank = [0]*len(freq)
    j = 0
    for bucket in buckets:
        for x in bucket:
            rank[x] = j
            j += 1

    # Stable min Cartesian tree. Equal ranks form right chains.
    left, right = [-1]*n, [-1]*n
    stack = []
    for i, x in enumerate(w):
        while stack and rank[w[stack[-1]]] > rank[x]:
            left[i] = stack.pop()
        if stack:
            right[stack[-1]] = i
        stack.append(i)

    root = w[stack[0]]
    rules = [None]*len(freq)
    visited = bytearray(n)
    for i, x in enumerate(w):
        if visited[i]:
            continue
        p = 1
        l = -1 if left[i] < 0 else w[left[i]]
        j = i
        while right[j] >= 0 and w[right[j]] == x:
            j = right[j]
            visited[j] = 1
            p += 1
            gap = -1 if left[j] < 0 else w[left[j]]
            if gap != l:
                return _separate(w, rank, x)
        r = -1 if right[j] < 0 else w[right[j]]
        rule = l, r, p
        if (p > 1 and l != r) or (rules[x] is not None and rules[x] != rule):
            return _separate(w, rank, x)
        rules[x] = rule
    return Grammar(tuple(rules), root)


def certify(word):
    """Expected O(n) on hashable symbols with constant expected dictionary cost."""
    return certify_dense(canonical(word))
