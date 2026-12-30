"""One requested MAW mask. Split the negative bits into two halves."""
from collections import defaultdict

from ExactLength.index import _Ranges


def _subsets(bits):
    sub = bits
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & bits


def build(index, target, g, rights, hard, bottom, stops, order, children,
          level, soft, put, Batch):
    neg = index.full ^ target
    h = 0
    for _ in range(neg.bit_count()//2):
        rem = neg ^ h
        h |= rem & -rem
    k = neg ^ h

    def buckets(m):
        for v in _subsets(k & ~m):
            yield m & h, v

    # Soft rows with at least one negative document need no correction
    # for the forced continuation. Group paths by compatible half masks.
    queries = [[] for _ in order]
    for x, row in enumerate(rights):
        data = defaultdict(list)
        for b, r in row.items():
            if r & target == target:
                for u in _subsets(h & ~r):
                    data[u, r & k].append(b)
        queries[x] = data
    minus = [[] for _ in order]
    for (q, _, m), count in stops.items():
        if m != target and m & target == target:
            minus[q].append((m, count))

    # Process subtree queries offline. Sparse snapshots only at nodes
    # with a right list for the respective bucket.
    rows = defaultdict(list)
    keys = defaultdict(list)
    balance = defaultdict(int)
    spans = [{} for _ in order]
    stack = [(0, False)]
    while stack:
        x, done = stack.pop()
        if not done:
            for w in queries[x]:
                spans[x][w] = len(rows[w]), balance[w]
            for m, a, _, floor in bottom[x]:
                if m != target and m & target == target:
                    for w in buckets(m):
                        rows[w].append(a)
                        keys[w].append(floor)
                        balance[w] += 1
            for m, count in minus[x]:
                for w in buckets(m):
                    balance[w] -= count
            stack.append((x, True))
            stack.extend((y, False) for y, _ in children[x])
            continue

        length = g.depth[x]+2
        start = g.n-g.depth[x]-g.tail[x]-1 if x else 0

        def emit(left, right, lo, hi, count=1, skip=None):
            if count and lo < hi:
                put(True, target, length, start, Batch(left, right, lo, hi, skip),
                    count*(hi-lo-int(skip is not None)))

        # All eligible right letters, in order, for rows with m = target.
        allowed = [b for b, r in rights[x].items() if r & target == target]
        for left, c, count in soft[x][target]:
            assert rights[x][c] & target == target
            emit(left, allowed, 0, len(allowed), count, c)
        rank = {}
        for w, row in queries[x].items():
            lo, before = spans[x][w]
            query = (w, lo, len(rows[w]), level[x])
            emit(query, row, 0, len(row), balance[w]-before)
            for i, b in enumerate(row):
                rank[w, b] = i
        for a, m, entries in hard[x]:
            if m & target != target:
                continue
            holes = defaultdict(list)
            for b, f in entries.items():
                r = rights[x][b]
                if (m & r) & ~f == target:
                    emit(a, (b,), 0, 1)
                if m & r == target:
                    w = m & h, r & k
                    holes[w].append(rank[w, b])
            for w in buckets(m):
                row = queries[x].get(w)
                if row:
                    lo = 0
                    for i in holes[w]+[len(row)]:
                        emit(a, row, lo, i)
                        lo = i+1
    for w, letters in rows.items():
        if letters:
            index.rows[w] = letters, _Ranges(keys[w])
