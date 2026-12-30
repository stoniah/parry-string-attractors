"""Two-depth script for BWT letters with boundary and gap depths.

The model rebuilds suffix arrays and scans old records. The group planner
uses projected ranks and never has to locate the near majority positions.
See batch.md for the dynamic implementation and output-size bounds.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from math import ceil, floor, log2, sqrt

from index import Suffixes


class Projection:
    """Rank and select after removing a known sparse set of ranks."""
    def __init__(self, skipped):
        self.skip = sorted(skipped)
        self.at = [x-i for i, x in enumerate(self.skip)]

    def rank(self, i):
        return i-bisect_left(self.skip, i)

    def select(self, r):
        return r+bisect_right(self.at, r)


def records(s):
    """Tags on the full suffix order. Missing depths are -1."""
    last = {}
    out = []
    for r in range(len(s.word)):
        c = s.label(r)
        boundary = gap = -1
        if r and out[-1][0] != c:
            boundary = s.depth(r-1, r)
            if c in last:
                gap = s.depth(last[c], r)
        out.append((c, boundary, gap))
        last[c] = r
    return out


def runs(s, tags, depth):
    """Only groups containing label changes at or below this trie level."""
    deep = [i for i, row in enumerate(tags) if row[1] >= depth]
    j = 0
    while j < len(deep):
        start, stop = s.interval(deep[j], depth)
        endpoints = [start]
        while j < len(deep) and deep[j] < stop:
            endpoints.append(deep[j])
            j += 1
        endpoints.append(stop)
        yield [(l, r, tags[l][0]) for l, r in zip(endpoints, endpoints[1:])]


def minority(group, proj):
    weights = Counter()
    for l, r, c in group:
        weights[c] += proj.rank(r)-proj.rank(l)
    mode = max(weights, key=weights.get)
    for l, r, c in group:
        if c != mode:
            for j in range(proj.rank(l), proj.rank(r)):
                yield proj.select(j)


def scales(n, k):
    ell = log2(2*n)
    ratio = n/k
    if ratio < 16*ell:
        return 1, 1
    a = floor((ratio/ell)**0.25)
    return ceil(sqrt(ratio*ell/log2(a+1))), ceil(ratio/a)


def gaps(start, stop, old, new):
    """Compare removing every anchor with trimming majority stretches."""
    assert len(old) == len(new)
    x = y = start
    left, right = [], []
    for u, v in zip(old+[stop], new+[stop]):
        common = min(u-x, v-y)
        assert common >= 0
        left.append((x+common, u))
        right.append((y+common, v))
        x, y = u+1, v+1
    count = sum(r-l for l, r in left)
    assert count == sum(r-l for l, r in right)
    if count > len(old):
        return old, new, 'drop_anchors'
    return ([i for l, r in left for i in range(l, r)],
            [i for l, r in right for i in range(l, r)], 'trim_gaps')


def touched(tags, removed, proj):
    """Slots exposed by deletions, using the original order in this model."""
    successors = set()
    letters = {}
    for i in reversed(range(len(tags))):
        c = tags[i][0]
        if i in removed:
            if i+1 < len(tags) and i+1 not in removed:
                successors.add(proj.rank(i+1))
            if c in letters:
                successors.add(proj.rank(letters[c]))
        else:
            letters[c] = i
    return successors


def script(text, pieces, thresholds=None, stats=None):
    """Return old ranks to delete, then (new rank, complete record) inserts."""
    if stats is None:
        stats = Counter()
    parts, common = [], []
    size = 0
    for part in pieces:
        if isinstance(part, str):
            word = part
        else:
            l, r = part
            if not 0 <= l < r <= len(text):
                raise ValueError(part)
            common.append((l, r, size))
            word = text[l:r]
        parts.append(word)
        size += len(word)
    common.sort()
    if any(w[1] > v[0] for w, v in zip(common, common[1:])):
        raise ValueError('overlap')
    old = Suffixes(text)
    new = Suffixes(''.join(parts))
    a, b = records(old), records(new)
    # Nonempty literals are paid for by length. Charge empty descriptors too.
    k = 1+len(common)+len(text)+size-2*sum(r-l for l, r, _ in common)
    k += sum(not word for word in parts)
    D, U = thresholds or scales(max(len(a), len(b)), k)
    if not 1 <= D <= U:
        raise ValueError('invalid scales')

    def move(rank):
        i = old.sa[rank]
        l, r, pos = common[bisect_right(common, (i, len(text)+1))-1]
        assert l <= i < r
        return new.isa[pos+i-l], r-i < U

    left, right = set(), set()
    last = 0
    for l, r, pos in common:
        left.update(old.isa[i] for i in range(last, l))
        left.add(old.isa[l])
        left.update(old.isa[i] for i in range(max(l, r-D+1), r))
        last = r
    left.update(old.isa[i] for i in range(last, len(a)))
    for group in runs(old, a, U):
        left.update(minority(group, Projection(())))
    last = 0
    for l, r, pos in sorted(common, key=lambda x: x[2]):
        right.update(new.isa[i] for i in range(last, pos))
        last = pos+r-l
    right.update(new.isa[i] for i in range(last, len(b)))
    for rank in left:
        i = old.sa[rank]
        j = bisect_right(common, (i, len(text)+1))-1
        if j >= 0 and i < common[j][1]:
            right.add(move(rank)[0])

    # The old D-groups determine both filtered orders up to permuting
    # individual equal-context rows. Only nonmodal ranks need translation.
    base = Projection(left)
    blocks = []
    for group in runs(old, a, D):
        anchors = []
        for rank in minority(group, base):
            dest, near = move(rank)
            if near:
                left.add(rank)
                right.add(dest)
                stats['near_minority'] += 1
            else:
                anchors.append((rank, dest))
        if anchors:
            blocks.append((group[0][0], group[-1][1], anchors))

    p, q = Projection(left), Projection(right)
    for start, stop, anchors in blocks:
        x = [p.rank(i) for i, _ in anchors]
        y = sorted(q.rank(j) for _, j in anchors)
        assert [a[p.select(i)][0] for i in x] == [b[q.select(j)][0] for j in y]
        s, t, how = gaps(p.rank(start), p.rank(stop), x, y)
        stats[how] += 1
        stats['trimmed'] += len(s)
        left.update(p.select(i) for i in s)
        right.update(q.select(i) for i in t)

    # In a dynamic index temporarily replay the letter script, then
    # compare the marked records by predecessor and LCE queries.
    p, q = Projection(left), Projection(right)
    candidates = touched(a, left, p) | touched(b, right, q)
    deep = {p.rank(i) for i, row in enumerate(a) if row[1] >= D and i not in left}
    fix = {j for j in candidates | deep if a[p.select(j)] != b[q.select(j)]}
    stats['deep_only'] += len(fix-candidates)
    stats['retag'] += len(fix)
    stats['scripts'] += 1
    left.update(p.select(i) for i in fix)
    right.update(q.select(i) for i in fix)
    return sorted(left, reverse=True), [(i, b[i]) for i in sorted(right)]
