"""All rotation BBWT run counts in O(n^(5/3) log^4 n) deterministic time.

See optimal.md. Left-rotation offsets start at zero. This implementation
prioritizes auditability and the worst-case bound over small input speed.
"""
from bisect import bisect_left, bisect_right
from functools import cmp_to_key
from itertools import chain

from cycle_rank import Index, doubling, first


def transitions(index):
    """Factor interval edits between successive cuts of a minimum rotation."""
    n = index.n
    prefix, suffix = [], []
    left, right = [], []
    for i in range(n):
        fresh = (i, i+1)
        lost = []
        while left and index.less(left[-1], fresh):
            lost.append(left.pop())
            fresh = (lost[-1][0], i+1)
        left.append(fresh)
        prefix.append((lost, fresh))
    for i in reversed(range(n)):
        fresh = (i, i+1)
        lost = []
        while right and index.less(fresh, right[-1]):
            lost.append(right.pop())
            fresh = (i, lost[-1][1])
        right.append(fresh)
        suffix.append((lost, fresh))
    edits = []
    for (lost, new), (born, old) in zip(prefix[:-1], reversed(suffix[1:])):
        edits.append((lost+[old], born+[new]))
    return right[::-1], edits


def item(key, length=1):
    return (length, key, key, 1, False) if length else None


def join(a, b):
    # length, first (context,letter), last pair, runs, mixed context present
    if not a:
        return b
    if not b:
        return a
    return (a[0]+b[0], a[1], b[2], a[3]+b[3]-(a[2][1] == b[1][1]),
            a[4] or b[4] or (a[2][0] == b[1][0] and a[2][1] != b[1][1]))


def size(x):
    return x[0] if x else 0


class Active:
    """Segment tree on the block's catalog ordered by context and letter."""
    def __init__(self, keys):
        self.keys = keys
        self.base = 1 << (len(keys)-1).bit_length()
        self.t = [None]*(2*self.base)

    def toggle(self, i):
        p = self.base+i
        self.t[p] = None if self.t[p] else item(self.keys[i])
        while p > 1:
            p //= 2
            self.t[p] = join(self.t[p*2], self.t[p*2+1])

    def span(self, l, r):
        a = b = None
        l += self.base
        r += self.base
        while l < r:
            if l & 1:
                a = join(a, self.t[l])
                l += 1
            if r & 1:
                r -= 1
                b = join(self.t[r], b)
            l //= 2
            r //= 2
        return join(a, b)

    def select(self, i):
        p = 1
        assert 0 <= i < self.t[p][0]
        while p < self.base:
            p *= 2
            n = size(self.t[p])
            if i >= n:
                i -= n
                p += 1
        return p-self.base

    def mixed(self, p=1):
        if self.t[p] and self.t[p][4]:
            yield from self.mixed(2*p)
            a, b = self.t[2*p], self.t[2*p+1]
            if a and b and a[2][0] == b[1][0] and a[2][1] != b[1][1]:
                yield a[2][0]
            yield from self.mixed(2*p+1)


def label(w, row):
    i, l, r = row
    return w[i-1 if i > l else r-1]


def new_descriptors(removed, added, depth):
    """Revisit both sides of each changed factor boundary."""
    intervals = sorted(added)
    starts = [l for l, _ in intervals]
    touched = []
    for l, r in chain(removed, added):
        touched.append(l)
        touched.extend(range(max(l, r-depth+1), r))
    prev = None
    for i in sorted(touched):
        if i != prev:
            l, r = intervals[bisect_right(starts, i)-1]
            assert l <= i < r
            yield (i, l, r)
            prev = i


def catalog(index, rows, depth):
    def compare(i, j):
        a, b = rows[i], rows[j]
        c = index.compare(a, b, depth)
        if c:
            return c
        x, y = label(index.text, a), label(index.text, b)
        return (x > y)-(x < y)

    perm = sorted(range(len(rows)), key=cmp_to_key(compare))
    keys, starts = [], []
    inverse = [0]*len(rows)
    for k, i in enumerate(perm):
        if not k or index.compare(rows[perm[k-1]], rows[i], depth):
            starts.append(k)
        keys.append((len(starts)-1, label(index.text, rows[i])))
        inverse[i] = k
    starts.append(len(keys))
    return Active(keys), starts, perm, inverse


def corrected(context, default, n, exceptions):
    """Fill all unreported slots with the median color. Ranks are strict."""
    res, pos = None, 0
    prev = None
    for rank, color in sorted(exceptions):
        if prev == rank:
            assert res[2][1] == color
        else:
            assert pos <= rank < n
            res = join(res, item((context, default), rank-pos))
            pos = rank
        res = join(res, item((context, color)))
        pos += 1
        prev = rank
    assert pos <= n
    return join(res, item((context, default), n-pos))


def block(index, factors, edits, depth, rank_at=None, start=0):
    n = index.n
    rows = [(i, l, r) for l, r in factors for i in range(l, r)]
    base = sorted(rows, key=cmp_to_key(index.compare)) if rank_at is None else None
    offsets = [n]
    for removed, added in edits:
        rows.extend(new_descriptors(removed, added, depth))
        offsets.append(len(rows))
    tree, starts, perm, inverse = catalog(index, rows, depth)
    where = inverse[:n]
    for t in where:
        tree.toggle(t)
    changes = []

    def exact(i, state):
        if rank_at is not None:
            return rank_at(state, i)
        # The catalog row may be stale beyond its prefix. Locate the current cycle.
        q = rows[i]
        for sign, interval in reversed(changes):
            l, r = interval
            if sign > 0 and l <= i < r:
                q = (i, l, r)
                break
        rank = first(n, lambda j: index.compare(base[j], q) >= 0)
        if changes:
            prepared = index.prepare(q)
            for sign, interval in changes:
                rank += sign*index.rank(interval, prepared)
        return rank

    def evaluate(state):
        out, cursor = None, 0
        for c in tree.mixed():
            l, r = starts[c], starts[c+1]
            if l < cursor:  # several color changes within the same context
                continue
            out = join(out, tree.span(cursor, l))
            offset = size(out)
            length = tree.span(l, r)[0]
            key = tree.keys[tree.select(offset+length//2)]
            a = bisect_left(tree.keys, key, l, r)
            b = bisect_right(tree.keys, key, l, r)
            before, after = size(tree.span(l, a)), size(tree.span(b, r))
            exceptions = []
            for j in chain(range(before), range(length-after, length)):
                t = tree.select(offset+j)
                i = rows[perm[t]][0]
                exceptions.append((exact(i, state)-offset, tree.keys[t][1]))
            out = join(out, corrected(c, key[1], length, exceptions))
            cursor = r
        out = join(out, tree.span(cursor, len(rows)))
        assert out[0] == n
        return out[3]

    yield evaluate(start)
    for j, (removed, added) in enumerate(edits):
        changes.extend((-1, x) for x in removed)
        changes.extend((1, x) for x in added)
        for t in range(offsets[j], offsets[j+1]):
            i = rows[t][0]
            tree.toggle(where[i])
            where[i] = inverse[t]
            tree.toggle(where[i])
        yield evaluate(start+j+1)


def partition_profile(index, initial, edits, budget=None, depth=None, *, rank_at=None):
    """Run counts before and after each interval repartition.

    The initial list partitions a nonempty text, in position order.
    Each edit removes some current intervals and partitions their union
    into the supplied new intervals. The list of edits may be empty.
    An optional rank_at(state, position) returns the strict full-key rank
    of the current row. The original implementation is the default.
    """
    n = index.n
    # Use integer cube root rounded up. Two edits are needed even for a trivial cut.
    b = first(n+1, lambda x: x**3 >= n)
    if budget is None:
        budget = 4*b
    if depth is None:
        depth = b*b
    if budget < 1 or depth < 1:
        raise ValueError('positive budget and depth required')
    active = [None]*n
    for l, r in initial:
        active[l] = r
    ans = []
    start, weight = 0, 0
    factors = initial
    for j, (removed, added) in enumerate(edits):
        cost = max(1, len(removed)+len(added))
        if weight+cost > budget:
            ans.extend(block(index, factors, edits[start:j], depth, rank_at, start))
            start, weight = j+1, 0
        else:
            weight += cost
        for l, r in removed:
            assert active[l] == r
            active[l] = None
        for l, r in added:
            assert active[l] is None
            active[l] = r
        if start == j+1:
            factors = [(l, r) for l, r in enumerate(active) if r is not None]
    ans.extend(block(index, factors, edits[start:], depth, rank_at, start))
    assert len(ans) == len(edits)+1
    return ans


def profile(w, budget=None, depth=None):
    """Number of BBWT runs for each left rotation. Optional positive test knobs."""
    n = len(w)
    if not n:
        return []
    ranks = doubling(w+w)[-1]
    pivot = min(range(n), key=ranks.__getitem__)
    index = Index(w[pivot:]+w[:pivot])
    initial, edits = transitions(index)
    ans = partition_profile(index, initial, edits, budget, depth)
    assert len(ans) == n
    return ans[-pivot:]+ans[:-pivot]


def optimal(w):
    """Smallest optimal left shift and its run count. The empty word uses (0,0)."""
    counts = profile(w)
    if not counts:
        return 0, 0
    shift = min(range(len(w)), key=counts.__getitem__)
    return shift, counts[shift]
