"""A shared BBWT index for all substrings, and a faster rotation profile.

See rotation-index.md. All indices, shifts and occurrence numbers are
zero-based. Rank uses half-open prefixes. Only strings need be supplied.
"""
from bisect import bisect_left, bisect_right
from functools import cmp_to_key
from math import isqrt

from cycle_rank import Index, doubling, first
from optimal import label, partition_profile, transitions


def lifetimes(index):
    """Emit (begin, end, l, r) for suffix factorizations at cuts in [begin,end)."""
    initial, edits = transitions(index)
    # transitions builds the two stacks independently, even on a text
    # that is not a minimum rotation. Keep only the suffix operations.
    birth = [None]*index.n
    for l, r in initial:
        birth[l] = (0, r)
    for t, (removed, added) in enumerate(edits, 1):
        l, r = removed[-1]
        assert l == t-1
        b, right = birth[l]
        assert right == r
        yield b, t, l, r
        for i, j in added[:-1]:
            assert birth[i] is None
            birth[i] = (t, j)
    b, r = birth[-1]
    yield b, index.n, index.n-1, r


def cover(base, b, e):
    """Canonical time nodes covering [b,e)."""
    b += base
    e += base
    while b < e:
        if b & 1:
            yield b
            b += 1
        if e & 1:
            e -= 1
            yield e
        b //= 2
        e //= 2


class TextIndex:
    def __init__(self, text):
        n = len(text)
        if not n:
            raise ValueError('the index needs a nonempty text')
        self.n = n
        self.idx = idx = Index(text)
        self.alphabet_column = sorted(text)
        self.base = base = 1 << (n-1).bit_length()
        self.stored = [[] for _ in range(2*base)]
        self.owners = [[] for _ in range(n)]
        self.deferred = [[] for _ in range(n)]
        records = []
        cost = 0
        for b, e, l, r in lifetimes(idx):
            assert b < e and e == l+1
            cost += min(e-b, r-l)
            if r-l <= e-b:
                for i in range(l, r):
                    self.owners[i].append((b, l, r))
                    records.append(((i, l, r), b, e))
            else:
                for t in range(b, e):
                    self.deferred[t].append((l, r))
        bound = (n+1).bit_length()-1
        assert cost <= n*bound and max(map(len, self.deferred)) <= bound
        self.cost = cost
        for owner in self.owners:
            owner.sort()
        key = cmp_to_key(idx.compare)
        # Distribute in sorted order. Each active stored row appears once
        # on the queried time path, including every copy of a repeated key.
        records.sort(key=lambda t: key(t[0]))
        for row, b, e in records:
            for node in cover(base, b, e):
                self.stored[node].append(row)
        self.anchors = sorted(((i, 0, n) for i in range(n)), key=key)
        # Minima of ordinary suffix ranks over intervals of starting positions.
        self.mins = [n]*(2*base)
        for k, i in enumerate(idx.sa):
            self.mins[base+i] = k
        for p in reversed(range(1, base)):
            self.mins[p] = min(self.mins[2*p], self.mins[2*p+1])

    def _lists(self, t):
        p = self.base+t
        while p:
            if self.stored[p]:
                yield self.stored[p]
            p //= 2

    def _owner(self, t, i):
        for l, r in self.deferred[t]:
            if l <= i < r:
                return i, l, r
        a = self.owners[i]
        j = bisect_right(a, (t, self.n, self.n))-1
        assert j >= 0
        _, l, r = a[j]
        return i, l, r

    def _less(self, t, q, prepared):
        answer = 0
        for rows in self._lists(t):
            answer += first(len(rows), lambda j: self.idx.compare(rows[j], q) >= 0)
        for interval in self.deferred[t]:
            answer += self.idx.rank(interval, prepared)
        return answer

    def _minimum(self, l, r):
        """Start of the least nonempty finite suffix of text[l:r]."""
        idx = self.idx
        best = l
        for k in range((r-l).bit_length()):
            h = 1 << k
            x, y = max(l, r-2*h+1), r-h+1
            rank = min(self.mins[p] for p in cover(self.base, x, y))
            i = idx.sa[rank]
            # Among the starts in [x,y), the least h-letter prefix
            # belongs to i. Find the end of its suffix-array interval.
            end = rank+first(idx.n-rank, lambda j:
                             idx.n-idx.sa[rank+j] < h or idx.lce(i, idx.sa[rank+j], h) < h)
            _, a, b = idx._rectangle(x, y, rank, end)
            for u in (a, b):
                if idx.less((u, r), (best, r)):
                    best = u
        return best

    def _clipped(self, l, r):
        """Distinct factors of a Lyndon prefix, from right to left."""
        while l < r:
            i = self._minimum(l, r)
            p = r-i
            # Longest equal suffix of text[l:i] and text[l+p:r].
            match = 0
            for k in reversed(range((i-l).bit_length())):
                d = 1 << k
                layer = self.idx.layers[k]
                if match+d <= i-l and layer[i-match-d] == layer[r-match-d]:
                    match += d
            copies = 1+match//p
            yield (i, r), copies
            r -= copies*p

    def fragment(self, l, r):
        if not 0 <= l < r <= self.n:
            raise IndexError((l, r))
        return Fragment(self, l, r)


class Fragment:
    """A view of the BBWT of the nonempty substring text[l:r]."""
    def __init__(self, parent, l, r):
        self.parent = parent
        self.idx = parent.idx
        self.l, self.r = l, r
        _, self.x, end = parent._owner(l, r-1)
        assert self.x < r <= end
        self.tail = list(parent._clipped(self.x, r))
        assert len(self.tail) <= (r-self.x).bit_length()
        self.extra = [(a, b) for a, b in parent.deferred[l] if a < self.x]
        self.extra.extend(factor for factor, _ in self.tail)

    def less(self, q):
        """Count rows strictly below a periodic key (i,a,b) of the indexed text."""
        prepared = self.idx.prepare(q)
        count = 0
        if self.l < self.x:
            count = (self.parent._less(self.l, q, prepared)
                     - self.parent._less(self.x, q, prepared))
        return count+sum(m*self.idx.rank(interval, prepared) for interval, m in self.tail)

    def row_rank(self, i):
        """Strict key rank of position i in the source text (absolute coordinates)."""
        if not self.l <= i < self.r:
            raise IndexError(i)
        if i < self.x:
            return self.less(self.parent._owner(self.l, i))
        for (a, b), m in self.tail:
            if b-m*(b-a) <= i < b:
                return self.less((a+(i-a) % (b-a), a, b))
        raise AssertionError('missing tail factor')

    def _bands(self, l, r, ranges):
        idx = self.idx
        for k in range((r-l).bit_length()):
            h = 1 << k
            m, a, b = idx._rectangle(max(l, r-2*h+1), r-h+1, *ranges[k])
            if not m:
                continue
            step = (b-a)//(m-1) if m > 1 else 0
            if idx.compare((a, l, r), (b, l, r)) <= 0:
                yield m, a, step
            else:
                yield m, b, -step

    def key_at(self, k):
        """A descriptor of the k-th key. Its representative can lie outside the view."""
        if not 0 <= k < self.r-self.l:
            raise IndexError(k)
        idx = self.idx
        best = None

        def consider(m, row):
            nonlocal best
            j = first(m, lambda x: self.less(row(x)) > k)
            if j:
                q = row(j-1)
                if best is None or idx.compare(best, q) < 0:
                    best = q

        if self.l < self.x:
            for rows in self.parent._lists(self.l):
                consider(len(rows), rows.__getitem__)
        anchors = self.parent.anchors
        j = first(len(anchors), lambda x: self.less(anchors[x]) > k)
        for anchor in anchors[max(0, j-1):j+1]:
            ranges = idx.prepare(anchor)[2]
            for l, r in self.extra:
                for m, a, step in self._bands(l, r, ranges):
                    consider(m, lambda x: (a+x*step, l, r))
        assert best is not None
        return best

    def access(self, k):
        return label(self.idx.text, self.key_at(k))

    def _psi(self, j):
        q = self.key_at(j)
        i, l, r = q
        tail = (i+1 if i+1 < r else l, l, r)
        return self.less(tail)+(j-self.less(q))

    def _bucket(self, letter):
        a = bisect_left(self.parent.alphabet_column, letter)
        b = bisect_right(self.parent.alphabet_column, letter)
        return tuple(self.idx._rectangle(self.l, self.r, 0, x)[0] for x in (a, b))

    def select(self, letter, k):
        """Position of the k-th occurrence, counting from zero."""
        a, b = self._bucket(letter)
        if not 0 <= k < b-a:
            raise IndexError(k)
        return self._psi(a+k)

    def rank(self, letter, end):
        """Count occurrences in the output prefix ending before end."""
        if not 0 <= end <= self.r-self.l:
            raise IndexError(end)
        a, b = self._bucket(letter)
        return first(b-a, lambda j: self._psi(a+j) >= end)


def profile(text, budget=None, depth=None):
    """Compute every BBWT run count in order of left shifts."""
    n = len(text)
    if not n:
        return []
    ranks = doubling(text+text)[-1]
    p = min(range(n), key=ranks.__getitem__)
    w = text[p:]+text[:p]
    shared = TextIndex(w+w)
    idx = Index(w)
    initial, edits = transitions(idx)
    b = isqrt(n-1)+1
    if budget is None:
        budget = 4*b
    if depth is None:
        depth = b
    view = None

    def exact(t, i):
        nonlocal view
        if view is None or view.l != t:
            view = shared.fragment(t, t+n)
        return view.row_rank(i if i >= t else i+n)

    ans = partition_profile(idx, initial, edits, budget, depth, rank_at=exact)
    return ans[-p:]+ans[:-p]


def optimal(text):
    counts = profile(text)
    if not counts:
        return 0, 0
    shift = min(range(len(text)), key=counts.__getitem__)
    return shift, counts[shift]
