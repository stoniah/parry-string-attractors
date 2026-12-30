"""Merge repeated supports of negative MAW tables. See stars.md.

All names are local integers. No comparison sorting or hashing is needed.
A negative record (A, B, F) vetoes (A x B) minus F, with no duplicates.
"""

from ExactLength.tiles import _LEFT, _RIGHT
from Transversals.basis import _buckets


def _area(row):
    a, b, pairs = row
    return len(a)*len(b)-len(pairs)


def _names(rows, side, slots):
    """Intern sets of letters, ignoring the order of each input list."""
    touched = []
    for i, row in enumerate(rows):
        for a in row[side]:
            if not slots[a]:
                touched.append(a)
            slots[a].append(i)
    name = [0]*len(rows)
    # A fresh identifier for each different (letter, old name).
    stamp, new = [-1], [0]
    for a in touched:
        for i in slots[a]:
            old = name[i]
            if stamp[old] != a:
                stamp[old] = a
                new[old] = len(stamp)
                stamp.append(-1)
                new.append(0)
            name[i] = new[old]
        slots[a].clear()
    return name, len(stamp)


def _atoms(rows, left, right, nl, nr):
    """First occurrence of each distinct edge, in prefix order."""
    order = _buckets(range(len(rows)), right.__getitem__, nr)
    order = _buckets(order, left.__getitem__, nl)
    fresh = [False]*len(rows)
    last = None
    for i in order:
        e = left[i], right[i]
        if e != last:
            fresh[i] = True
            last = e
    return fresh


def _cover(edges):
    """Minimum cover of a small bipartite graph. Return local vertex IDs."""
    n = 1+max(max(e) for e in edges)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
    mate = [-1]*n
    while True:
        queue = [u for u in range(n) if adj[u] and mate[u] == -1]
        parent = [-1]*n
        end = -1
        for u in queue:
            for v in adj[u]:
                if parent[v] >= 0:
                    continue
                parent[v] = u
                if mate[v] == -1:
                    end = v
                    break
                queue.append(mate[v])
            if end >= 0:
                break
        if end == -1:
            cover = [p != -1 for p in parent]
            for u in range(n):
                if adj[u]:
                    cover[u] = True
            for u in queue:
                cover[u] = False
            return cover
        while end != -1:
            u = parent[end]
            mate[end] = u
            end, mate[u] = mate[u], end


def _choices(left, right, nl, nr, fresh, limit):
    """Yield (prefix length, cover size) at the end of each size plateau.

    Keep an edge only if both endpoints have current degree <= limit.
    A skipped edge touches a vertex forced in any cover of size <= limit.
    """
    degree = [0]*(nl+nr)
    ids = [-1]*len(degree)
    vertices, kept = [], []
    saved = []
    k = 0
    for i, (a, b) in enumerate(zip(left, right)):
        b += nl
        if not fresh[i] or max(degree[a], degree[b]) > limit:
            continue
        for v in (a, b):
            if not degree[v]:
                ids[v] = len(vertices)
                vertices.append(v)
            degree[v] += 1
        kept.append((ids[a], ids[b]))
        cover = _cover(kept)
        size = sum(cover)
        if size > k:
            yield i, saved
            if size > limit:
                return
            k = size
        saved = [vertices[j] for j, yes in enumerate(cover) if yes]
    yield len(left), saved


def _combine(group, side, slots, count, hits):
    """A star with shared side. A cell survives iff every claim is cancelled."""
    fixed = group[0][side]
    union, keep = [], []
    for row in group:
        for b in row[1-side]:
            if not count[b]:
                union.append(b)
            count[b] += 1
        for pair in row[2]:
            slots[pair[side]].append(pair[1-side])
    for a in fixed:
        touched = []
        for b in slots[a]:
            if not hits[b]:
                touched.append(b)
            hits[b] += 1
        for b in touched:
            if hits[b] == count[b]:
                keep.append((b, a) if side else (a, b))
            hits[b] = 0
        slots[a].clear()
    for b in union:
        count[b] = 0
    return (union, fixed, keep) if side else (fixed, union, keep)


def _plan(l, s, q):
    """Minimize the copy bound over four-bit blocks and an asymmetric split."""
    best = None
    for j in range(q//4+1):
        rem = q-4*j
        for h in range(rem+1):
            k = rem-h
            cost = 3**j*((l << k)+(s << h))
            item = cost, j, h, k
            if best is None or item < best:
                best = item
    return best


def reduce_rows(rows, l, s, workspace):
    """Return compressed prefix, direct suffix and (four-bit blocks, H, K)."""
    if not rows:
        return [], [], (0, 0, 0)
    slots, count, hits = workspace
    base = l+s+1
    rows = _buckets(rows, lambda r: _area(r) % base, base)
    rows = _buckets(rows, lambda r: _area(r) // base, base)
    rows.reverse()
    left, nl = _names(rows, 0, slots)
    right, nr = _names(rows, 1, slots)
    fresh = _atoms(rows, left, right, nl, nr)
    total = sum(map(_area, rows))
    limit = 4*total.bit_length()
    best, pos, pick, params = total+l+s, 0, [], (0, 0, 0)
    last = 0
    for i, selected in _choices(left, right, nl, nr, fresh, limit):
        while last < i:
            total -= _area(rows[last])
            last += 1
        cost, j, h, k = _plan(l, s, len(selected))
        if total+cost < best:
            best, pos, pick, params = total+cost, i, selected, (j, h, k)
    if not pos:
        return [], rows, params
    marked = [False]*(nl+nr)
    groups = [[] for _ in marked]
    for v in pick:
        marked[v] = True
    for i in range(pos):
        v = left[i] if marked[left[i]] else nl+right[i]
        assert marked[v]
        groups[v].append(rows[i])
    folded = [_combine(groups[v], int(v >= nl), slots, count, hits) for v in pick]
    return folded, rows[pos:], params


def _prefold(rows, side, workspace):
    """First merge every family sharing the specified support."""
    names, size = _names(rows, side, workspace[0])
    groups = [[] for _ in range(size)]
    for v, record in zip(names, rows):
        groups[v].append(record)
    return [_combine(group, side, *workspace) for group in groups if group]


def _budget(answer, l, s):
    _, tail, (j, h, k) = answer
    return sum(map(_area, tail))+3**j*((l << k)+(s << h))


def plan_rows(rows, l, s, workspace):
    """Compare the original family and both one-sided preliminary folds."""
    best = reduce_rows(rows, l, s, workspace)
    if len(rows) < 2:
        return best
    for side in range(2):
        merged = _prefold(rows, side, workspace)
        if len(merged) == len(rows):
            continue  # No merges. Keep the original tie order.
        candidate = reduce_rows(merged, l, s, workspace)
        if _budget(candidate, l, s) < _budget(best, l, s):
            best = candidate
    return best


def digit_lists(mask, blocks, column):
    codes = [0]
    for _ in range(blocks):
        v = mask & 15
        digits = _RIGHT[15-v] if column else _LEFT[v]
        codes = [x*16+y for x in codes for y in digits]
        mask >>= 4
    return codes


def _one(x, y):
    if x & y:
        return 0
    d, = (v for v in _LEFT[x] if v in _RIGHT[15-y])
    return d


class Shared:
    """One lazy common-key table per build, independent of center."""
    def __init__(self, n):
        self.width = max(4, ((n.bit_length()-1)//8)*4)
        self.table = None

    def common(self, x, y, blocks):
        if not blocks:
            return 0
        if self.table is None:
            # One table per chunk length, with digits in generation order.
            digit = [_one(a, b) for a in range(16) for b in range(16)]
            self.table = [[0], digit]
            for w in range(8, self.width+1, 4):
                prev = self.table[-1]
                row = [(digit[((a & 15) << 4)+(b & 15)] << (w-4))
                       +prev[((a >> 4) << (w-4))+(b >> 4)]
                       for a in range(1 << w) for b in range(1 << w)]
                self.table.append(row)
        code = 0
        while blocks:
            j = min(blocks, self.width//4)
            w = j*4
            mask = (1 << w)-1
            key = ((x & mask) << w)+(y & mask)
            code = (code << w)+self.table[j][key]
            x >>= w
            y >>= w
            blocks -= j
        return code
