"""An exact MAW or EBF membership target on explicit documents.

See explicit.md and stars.md. Input letters are dense starting at 0. No packed vector
over the documents is needed. The output middle refers to one positive text.
"""
from dataclasses import dataclass
from itertools import groupby

from ExactLength.index import _Ranges
from ExactLength.target import _subsets
from ExactLength.stars import Shared, digit_lists, plan_rows
from Transversals.basis import _buckets, _suffix_array


@dataclass
class _Context:
    doc: int
    start: int
    length: int
    left: list
    right: list
    pairs: list


def _global(text):
    """Sort suffixes. Give equal LCP minima in one interval the same node."""
    sa = _suffix_array([x+1 for x in text])
    rank = [0]*len(sa)
    for i, j in enumerate(sa):
        rank[j] = i
    h = 0
    lcp = [0]*len(sa)
    for i, k in enumerate(rank):
        if not k:
            h = 0
            continue
        j = sa[k-1]
        # The last symbol is unique.
        while text[i+h] == text[j+h]:
            h += 1
        lcp[k] = h
        h = max(0, h-1)
    ids = []
    stack = [0]
    for k, height in enumerate(lcp):
        while lcp[stack[-1]] > height:
            stack.pop()
        if lcp[stack[-1]] < height:
            stack.append(k)
        ids.append(stack[-1])
    return sa, lcp, ids


def _contexts(docs, sigma):
    """Induce each local suffix tree, then join on global node IDs."""
    text, owner, base = [], [], []
    for i, w in enumerate(docs):
        base.append(len(text))
        text.extend(w)
        text.append(sigma+i)
        owner.extend([i]*(len(w)+1))
    sa, lcp, ids = _global(text)
    rmq = _Ranges(lcp)
    ranks = [[] for _ in docs]
    for k, pos in enumerate(sa):
        ranks[owner[pos]].append(k)

    centers = [[] for _ in text]
    seen = [None]*(sigma+1)  # index -1 represents a left boundary
    for i, order in enumerate(ranks):
        # Local leaves are offset by the number of suffixes in this document.
        size = len(order)
        depth, node, begin, children = [0], [0], [0], [[]]
        spine = [0]
        for j, k in enumerate(order):
            if j:
                height, p = rmq.rmq(order[j-1]+1, k+1)
                while depth[spine[-1]] > height:
                    spine.pop()
                if depth[spine[-1]] < height:
                    parent = children[spine[-1]]
                    children.append([parent.pop()])
                    parent.append(len(node))
                    spine.append(len(node))
                    depth.append(height)
                    node.append(ids[p])
                    begin.append(sa[k]-base[i])
            children[spine[-1]].append(size+j)

        # A new parent can be created after a child, so take actual postorder.
        visit = [0]
        for x in visit:
            visit.extend(y for y in children[x] if y < size)
        pred = [None]*len(node)
        for x in reversed(visit):
            before, right, cells = [], [], []
            stamp = (i, x)
            for y in children[x]:
                if y >= size:
                    start = sa[order[y-size]]-base[i]
                    letters = [docs[i][start-1] if start else -1]
                else:
                    start = begin[y]
                    letters = pred[y]
                b = text[base[i]+start+depth[x]]
                if b < sigma:
                    right.append(b)
                for a in letters:
                    if seen[a] != stamp:
                        before.append(a)
                        seen[a] = stamp
                    if a >= 0 and b < sigma:
                        cells.append((a, b))
            pred[x] = before
            if x == 0 or len(before) >= 2:
                left = [a for a in before if a >= 0]
                centers[node[x]].append(_Context(i, begin[x], depth[x], left, right, cells))
    return centers


def _radix(items, size, fields):
    for j in reversed(range(fields)):
        items = _buckets(items, lambda t: t[j]+1, size+2)
    return items


def _sorted_events(events, n):
    # The tile code may exceed n, but is smaller than (n+1)^3.
    base = n+1
    for j in (5, 4):
        events = _buckets(events, lambda row: row[j]+1, n+2)
    power = 1
    last = max((row[3] for row in events), default=0)
    while power <= last:
        events = _buckets(events, lambda row: row[3]//power % base, base)
        power *= base
    return _radix(events, n, 3)


def _direct(rows, cells, workspace):
    slots, _, seen = workspace
    for aa, bb, pairs in rows:
        for a, b in pairs:
            slots[a].append(b)
        for a in aa:
            for b in slots[a]:
                seen[b] = 1
            cells[a].extend((b, -1) for b in bb if not seen[b])
            for b in slots[a]:
                seen[b] = 0
            slots[a].clear()


class ExplicitIndex:
    def __init__(self, docs, positive, *, extra=0, absent=True):
        """positive contains the required document indices, all others excluded.

        extra letters follow the dense observed alphabet. absent=False selects
        extended bispecial factors, with any number of excluded documents.
        """
        docs = [tuple(w) for w in docs]
        n = len(docs)+sum(map(len, docs))
        required = [False]*len(docs)
        for i in positive:
            if not 0 <= i < len(docs):
                raise ValueError('bad document index')
            required[i] = True
        p = sum(required)
        if not p or extra < 0:
            raise ValueError('need a positive document and a nonnegative extra count')
        self.pivot = min((i for i in range(len(docs)) if required[i]),
                         key=lambda i: len(docs[i]))
        sigma = 1+max((a for w in docs for a in w), default=-1)
        if sigma > n or any(a < 0 for w in docs for a in w):
            raise ValueError('expected dense letters starting at zero')
        self.table = [[] for _ in range(len(docs[self.pivot])+3)]
        self.counts = [0]*len(self.table)
        self.direct = self.split = self.mixed = self.tiled = 0
        centers = _contexts(docs, sigma)
        anchor = [None]*n
        for x, rows in enumerate(centers):
            for row in rows:
                if row.doc == self.pivot:
                    anchor[x] = row.start, row.length

        def emit(x, a, row, lo, hi):
            if hi > lo:
                start, width = anchor[x]
                self.table[width+2].append((a, start, row, lo, hi))
                self.counts[width+2] += hi-lo

        if not absent:
            items = [(x, a, b, row.doc) for x, rows in enumerate(centers)
                     for row in rows if len(row.left) >= 2 and len(row.right) >= 2
                     for a, b in row.pairs]
            for (x, a, b), group in groupby(_radix(items, n, 3), lambda t: t[:3]):
                ids = [t[3] for t in group]
                if len(ids) == p and all(required[i] for i in ids):
                    emit(x, a, (b,), 0, 1)
        else:
            occ = [0]*sigma
            must = [False]*sigma
            for row in centers[0]:
                for b in row.right:
                    occ[b] += 1
                    must[b] |= required[row.doc]
            if not all(occ):
                raise ValueError('gaps in alphabet')
            singles = [b for b in range(sigma) if not must[b] and occ[b] == len(docs)-p]
            self.table[1] = [singles]
            if extra and p == len(docs):
                self.table[1].append(range(sigma, sigma+extra))
            self.counts[1] = len(singles) + (extra if p == len(docs) else 0)
            events = self._events(centers, required, p, sigma)
            rank = [0]*sigma
            for (x, _, _, _), group in groupby(_sorted_events(events, n), lambda t: t[:4]):
                cols = []
                letter = -1
                lo = 0
                for _, _, _, _, a, b in group:
                    if a == -1:
                        rank[b] = len(cols)
                        cols.append(b)
                    elif b == -1:
                        if letter != -1:
                            emit(x, letter, cols, lo, len(cols))
                        letter, lo = a, 0
                    else:
                        assert letter == a and lo <= rank[b] and cols[rank[b]] == b
                        emit(x, letter, cols, lo, rank[b])
                        lo = rank[b]+1
                if letter != -1:
                    emit(x, letter, cols, lo, len(cols))
            for x, a, b in self._exceptions:
                emit(x, a, (b,), 0, 1)
            del self._exceptions
        self.lengths = [i for i, size in enumerate(self.counts) if size]
        self.total = sum(self.counts)

    def _events(self, centers, required, p, sigma):
        # Reuse dense per-letter arrays. Only clear touched entries.
        lp, rp, lm, rm = ([0]*sigma for _ in range(4))
        cells = [[] for _ in range(sigma)]
        values = [None]*sigma
        workspace = ([[] for _ in range(sigma)], [0]*sigma, [0]*sigma)
        shared = Shared(len(centers))
        events = []
        self._exceptions = []
        for x, records in enumerate(centers):
            pos = [row for row in records if required[row.doc]]
            if len(pos) != p:
                continue
            for row in pos:
                for a in row.left:
                    lp[a] += 1
                for b in row.right:
                    rp[b] += 1
            left = [a for a in pos[0].left if lp[a] == p]
            right = [b for b in pos[0].right if rp[b] == p]

            def relevant(row):
                return [(a, b) for a, b in row.pairs if lp[a] == rp[b] == p]

            neg = []
            for row in records:
                if required[row.doc]:
                    continue
                aa = [a for a in row.left if lp[a] == p]
                bb = [b for b in row.right if rp[b] == p]
                pairs = relevant(row)
                missing = len(aa)*len(bb)-len(pairs)
                if missing:
                    neg.append((aa, bb, pairs))
            folded, direct, plan = plan_rows(neg, len(left), len(right), workspace)
            j, u, v = plan
            self.direct += int(not folded)
            self.split += int(bool(folded))
            self.mixed += int(bool(folded and direct))
            self.tiled += int(j > 0)

            # Positive occurrences and direct vetoes both force rejection.
            _direct(direct, cells, workspace)
            for row in pos:
                for a, b in relevant(row):
                    cells[a].append((b, -1))
            for row in pos:
                for a in row.left:
                    lp[a] = 0
                for b in row.right:
                    rp[b] = 0
            for i, (aa, bb, pairs) in enumerate(folded):
                bit = 1 << i
                for a in aa:
                    lm[a] |= bit
                for b in bb:
                    rm[b] |= bit
                for a, b in pairs:
                    cells[a].append((b, bit))

            # Split the low u+v bits. The other 4j bits use digit lists.
            h = (1 << u)-1
            k = (1 << v)-1
            shift = u+v
            for b in right:
                col = rm[b]
                for code in digit_lists(col >> shift, j, True):
                    for z in _subsets(h & ~col):
                        events.append((x, z, (col >> u) & k, code, -1, b))
            for a in left:
                row = lm[a]
                for code in digit_lists(row >> shift, j, False):
                    for t in _subsets(k & ~(row >> u)):
                        events.append((x, row & h, t, code, a, -1))
                touched = []
                for b, value in cells[a]:
                    if values[b] is None:
                        touched.append(b)
                        values[b] = 0
                    values[b] |= value
                for b in touched:
                    col = rm[b]
                    overlap = row & col
                    if overlap:
                        if values[b] == overlap:
                            self._exceptions.append((x, a, b))
                    elif values[b]:
                        code = shared.common(row >> shift, col >> shift, j)
                        events.append((x, row & h, (col >> u) & k, code, a, b))
                    values[b] = None
                cells[a].clear()
                lm[a] = 0
            for b in right:
                rm[b] = 0
        return events

    def count(self, length=None):
        if length is None:
            return self.total
        return self.counts[length] if 0 <= length < len(self.counts) else 0

    def report(self, length=None):
        """Yield (a,) or (a,i,j,b), referring to docs[self.pivot][i:j]."""
        for size in self.lengths if length is None else (length,):
            if not 0 <= size < len(self.table):
                continue
            if size == 1:
                for group in self.table[1]:
                    for a in group:
                        yield (a,)
                continue
            for a, start, letters, lo, hi in self.table[size]:
                for k in range(lo, hi):
                    yield a, start, start+size-2, letters[k]
