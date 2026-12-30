"""Sampled run counts from adjacent gaps. All intervals are half-open.

Each record (a,b,c,letter) is visible on [a,b) x [c,size). Equal keys
are already ordered. A monotone chain of switch locations is needed
only for the time bound, not for correctness. See algebra-grid.md.
"""
from collections import Counter


def zeros(n):
    return [[0]*n for _ in range(n)]


def add(a, b, sign=1):
    return [[u+sign*v for u, v in zip(x, y)] for x, y in zip(a, b)]


def quadrants(a):
    h = len(a)//2
    return tuple([r[j:j+h] for r in a[i:i+h]] for i in (0, h) for j in (0, h))


def multiply(a, b, cutoff=16):
    """Strassen over integers. The side must be a power of two."""
    n = len(a)
    if n <= cutoff:
        out = zeros(n)
        for i, row in enumerate(a):
            for k, x in enumerate(row):
                if x:
                    for j, y in enumerate(b[k]):
                        out[i][j] += x*y
        return out
    u, v, w, x = quadrants(a)
    y, z, s, t = quadrants(b)
    m1 = multiply(add(u, x), add(y, t), cutoff)
    m2 = multiply(add(w, x), y, cutoff)
    m3 = multiply(u, add(z, t, -1), cutoff)
    m4 = multiply(x, add(s, y, -1), cutoff)
    m5 = multiply(add(u, v), t, cutoff)
    m6 = multiply(add(w, u, -1), add(y, z), cutoff)
    m7 = multiply(add(v, x, -1), add(s, t), cutoff)
    q = add(add(add(m1, m4), m5, -1), m7)
    r = add(m3, m5)
    s = add(m2, m4)
    t = add(add(add(m1, m2, -1), m3), m6)
    return [l+r for l, r in zip(q+s, r+t)]


def gaps(labels, intervals, d):
    """Lifetimes of consecutive pairs under point toggles on one axis.

    Each gap is (left, right, color_left, color_right, start, end).
    Virtual boundaries 0 and n+1 are present in both lists.
    """
    events = [[] for _ in range(d)]
    for pos, a, b in intervals:
        events[a].append((pos, True))
        if b < d:
            events[b].append((pos, False))
    end = len(labels)-1
    base = 1 << end.bit_length()
    largest = [-1]*(2*base)
    nxt = [end]*(end+1)
    born = [0]*(end+1)
    out = []

    def update(i, on):
        v = base+i
        largest[v] = i if on else -1
        while v > 1:
            v //= 2
            largest[v] = max(largest[v*2], largest[v*2+1])

    def close(i, t):
        if born[i] < t:
            j = nxt[i]
            out.append((i, j, labels[i], labels[j], born[i], t))
        born[i] = t

    update(0, True)
    for t, changes in enumerate(events):
        for i, on in changes:
            v = base+i
            while not (v & 1 and largest[v-1] >= 0):
                v //= 2
            left = largest[v-1]
            close(left, t)
            if on:
                born[i] = t
                nxt[i], nxt[left] = nxt[left], i
            else:
                assert nxt[left] == i
                close(i, t)
                nxt[left] = nxt[i]
            update(i, on)
    i = 0
    while i != end:
        close(i, d)
        i = nxt[i]
    return out


def products(a, b, tests):
    """Disjoint bicliques for a conjunction of signed, strict/weak comparisons.

    Each test (i,j,sign,weak) asks sign*x[i] < sign*y[j], allowing
    equality if weak. The split goes between tagged endpoints.
    """
    if not a or not b:
        return
    if not tests:
        yield a, b
        return
    i, j, sign, weak = tests[0]
    points = [(sign*x[i], int(not weak), x) for x in a]
    points.extend((sign*y[j], int(weak), y) for y in b)
    points.sort()

    def rec(items):
        if len(items) < 2:
            return
        m = len(items)//2
        lo, hi = items[:m], items[m:]
        left = [x for _, tag, x in lo if tag != weak]
        right = [x for _, tag, x in hi if tag == weak]
        if left and right:
            yield from products(left, right, tests[1:])
        yield from rec(lo)
        yield from rec(hi)
    yield from rec(points)


def interactions(a, b):
    """Count one unequal edge per nonempty intersection. Ties go to A."""
    # A supplies both endpoints. B supplies both endpoints.
    yield from products([x for x in a if x[2] != x[3]], b,
                        [(0, 0, -1, True), (1, 1, 1, True)])
    yield from products(a, [x for x in b if x[2] != x[3]],
                        [(0, 0, 1, False), (1, 1, -1, False)])
    for sign in (-1, 1):
        # bl <= al < br < ar, then al < bl < ar <= br.
        yield from products(a, b, [(0, 0, -1, True), (0, 1, 1, False),
                                   (1, 1, -1, False), (2, 3, sign, False)])
        yield from products(a, b, [(0, 0, 1, False), (1, 0, -1, False),
                                   (1, 1, 1, True), (3, 2, sign, False)])


def count_tile(labels, rows, cols, d, stats, threshold=None, cutoff=16):
    """Difference matrix on a square with two independent subsequences."""
    a, b = gaps(labels, rows, d), gaps(labels, cols, d)
    stats['gap spans'] += len(a)+len(b)
    if threshold is None:
        # floor(d^((log_2(7)-1)/2)), calculated using integers.
        from math import isqrt
        threshold = isqrt(7**(d.bit_length()-1)//d)
    diff = zeros(d)
    pending = []

    def flush():
        left, right = zeros(d), zeros(d)
        for j, (xx, yy) in enumerate(pending):
            for *_, l, r in xx:
                left[l][j] += 1
                if r < d:
                    left[r][j] -= 1
            for *_, l, r in yy:
                right[j][l] += 1
                if r < d:
                    right[j][r] -= 1
        ans = multiply(left, right, cutoff)
        for i in range(d):
            for j in range(d):
                diff[i][j] += ans[i][j]
        pending.clear()
        stats['matrix batches'] += 1

    for xx, yy in interactions(a, b):
        stats['incidences'] += len(xx)+len(yy)
        if min(len(xx), len(yy)) <= threshold:
            stats['direct pairs'] += len(xx)*len(yy)
            for *_, i, k in xx:
                for *_, j, l in yy:
                    diff[i][j] += 1
                    if k < d:
                        diff[k][j] -= 1
                    if l < d:
                        diff[i][l] -= 1
                    if k < d and l < d:
                        diff[k][l] += 1
        else:
            pending.append((xx, yy))
            if len(pending) == d:
                flush()
    if pending:
        flush()
    # Distinct dummy colors make the answer edges - 1 even for an empty word.
    diff[0][0] -= 1
    for i, row in enumerate(diff):
        total = 0
        for j, v in enumerate(row):
            total += v
            row[j] = total+(diff[i-1][j] if i else 0)
    return diff


def compact(items, x, y, d):
    """Remove absent items and contract permanently present stretches."""
    out, hidden, mixed = [], 0, False
    start = None

    def finish():
        if start is not None:
            out.append((x, x+d, y, start))
            if last != start:
                out.append((x, x+d, y, last))
            return cost-int(last != start)
        return 0

    for a, b, c, z in items:
        if b <= x or a >= x+d or c >= y+d:
            continue
        row = a > x or b < x+d
        col = c > y
        if not row and not col:
            if start is None:
                start, cost = z, 0
            else:
                cost += int(last != z)
            last = z
        else:
            mixed |= row and col
            hidden += finish()
            start = None
            out.append((a, b, c, z))
    hidden += finish()
    return out, hidden, mixed


def table(items, size, stats=None, threshold=None, cutoff=16):
    """Colors are nonnegative integers. The side is a power of two."""
    assert size > 0 and not size & (size-1)
    if stats is None:
        stats = Counter()
    ans = zeros(size)

    def visit(items, x, y, d, carry):
        stats['scanned'] += len(items)
        items, extra, mixed = compact(items, x, y, d)
        carry += extra
        if mixed:
            stats['splits'] += 1
            h = d//2
            assert h
            for i in (x, x+h):
                for j in (y, y+h):
                    visit(items, i, j, h, carry)
            return
        rows, cols, labels = [], [], [-2]
        for i, (a, b, c, z) in enumerate(items, 1):
            labels.append(z)
            if c <= y:
                rows.append((i, max(0, a-x), min(d, b-x)))
            else:
                assert a <= x and b >= x+d
                cols.append((i, c-y, d))
        labels.append(-1)
        if len(items) <= 2:
            for i in range(x, x+d):
                for j in range(y, y+d):
                    prev = None
                    v = carry
                    for a, b, c, z in items:
                        if a <= i < b and j >= c:
                            v += int(prev != z)
                            prev = z
                    ans[i][j] = v
            return
        values = count_tile(labels, rows, cols, d, stats, threshold, cutoff)
        for i, line in enumerate(values, x):
            for j, value in enumerate(line, y):
                ans[i][j] = carry+value

    visit(items, 0, 0, size, 0)
    return ans
