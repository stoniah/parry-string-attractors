"""Count two-position attractors from a binary gap code. See pair-cells.md.

Positions returned are one-based in the original word. No expansion is needed.
The word has m = len(code)+1 ones. The exterior zero runs have lengths a,b.
A code bit 0 means p zeros, 1 means q zeros. Both lengths must occur, with
a full p run allowed at either exterior. There must be a complete short gap.
"""
from typing import NamedTuple


class Answer(NamedTuple):
    count: int
    example: tuple[int, int] | None


def pads(p, q, outside):
    return sorted({0, q+1} | ({outside+1} if outside < p else set()))


def layout(g, p, left, right):
    """Keep the one cells and every cell of a longest zero run."""
    cuts = sorted({p-l for l in left} | set(right))
    ones, cells = [], []
    pos = 1
    for i, size in enumerate(g):
        if size == p:
            for lo, hi in zip(cuts, cuts[1:]):
                cells.append((pos+lo, hi-lo, False))
        pos += size
        if i+1 < len(g):
            ones.append(len(cells))
            cells.append((pos, 1, True))
            pos += 1
    lo = {l: [j-(len(cuts)-1-cuts.index(p-l) if g[i] == p else 0)
              for i, j in enumerate(ones)] for l in left}
    hi = {r: [j+(cuts.index(r) if g[i+1] == p else 0)
              for i, j in enumerate(ones)] for r in right}
    return cells, lo, hi


def constraints(g, q, l, r, lo, hi, size):
    """Yield disjoint half-open intervals forming each missed set.

    Each group consists of all starts with the same k-gap code that admit l.
    An unchanged class inherits its flag for a previous full right test.
    """
    m = len(g)-1
    groups = [([i for i in range(m) if g[i] >= l], False)]
    for k in range(m):
        new = []
        for starts, seen in groups:
            children = ([], [])
            active = []
            for i in starts:
                after = g[i+k+1]
                if after >= r:
                    active.append(i)
                if i+k+1 < m:
                    children[int(after == q)].append(i)
            full = len(active) == len(starts)
            if active and not (seen and full):
                end = 0
                missed = []
                for i in active:
                    if end < lo[i]:
                        missed.append((end, lo[i]))
                    end = max(end, hi[i+k]+1)
                if end < size:
                    missed.append((end, size))
                if missed:
                    yield missed
            for child in children:
                if child:
                    new.append((child, (seen or full) and len(child) == len(starts)))
        groups = new


def low_complexity(g, q):
    """Each valid pair hits at most 2(k+1) distinct unpadded k-gap codes."""
    m = len(g)-1
    groups = [list(range(m))]
    for k in range(1, m):
        new = []
        for starts in groups:
            children = ([], [])
            for i in starts:
                if i+k < m:
                    children[int(g[i+k] == q)].append(i)
            new.extend(z for z in children if z)
        if len(new) > 2*(k+1):
            return False
        groups = new
    return True


def count_pairs(p, q, a, code, b):
    """O(m²) word operations and O(m log(2m)) working words."""
    if not (1 <= q < p and 0 <= a <= p and 0 <= b <= p and
            '1' in code and set(code) <= {'0', '1'}):
        raise ValueError("invalid input or no complete short gap")
    g = [a]+[q if char == '1' else p for char in code]+[b]
    if p not in g:
        raise ValueError("a full long run is required")
    if not low_complexity(g, q):
        return Answer(0, None)
    left, right = pads(p, q, a), pads(p, q, b)
    cells, lo, hi = layout(g, p, left, right)
    n = len(cells)
    events = [[] for _ in range(n+1)]
    for l in left:
        for r in right:
            for missed in constraints(g, q, l, r, lo[l], hi[r], n):
                for i, j in missed:
                    events[i].append((1, missed))
                    events[j].append((-1, missed))
    diff = [0]*(n+1)
    count = 0
    pair = None
    for x, (pos, weight, one) in enumerate(cells):
        for change, missed in events[x]:
            for i, j in missed:
                diff[i] += change
                diff[j] -= change
        if one:
            continue
        bad = 0
        for y, (other, _, is_one) in enumerate(cells):
            bad += diff[y]
            if is_one and bad == 0:
                count += weight
                if pair is None:
                    pair = (min(pos, other), max(pos, other))
    return Answer(count, pair)


def tight(p, q, v):
    """Tight image of a mixed word with no restriction on adjacent ones."""
    if set(v) != {'0', '1'}:
        raise ValueError("mixed binary parent required")
    l, r = int(v[0] == '0'), int(v[-1] == '0')
    return count_pairs(p, q, l*p, v[l:len(v)-r], r*p)


def signature(v):
    """Return formulas (C,P,Q) meaning C + P*p + Q*q on each region."""
    def at(p, q):
        return tight(p, q, v).count
    x, y = at(2, 1), at(3, 2)
    unit = (2*x-y, 0, y-x)
    x, y, z = at(4, 2), at(5, 3), at(6, 3)
    mid = (x-4*(z-y)-2*(2*y-z-x), z-y, 2*y-z-x)
    x, y, z = at(4, 1), at(5, 1), at(6, 2)
    wide = (x-4*(y-x)-(z-2*y+x), y-x, z-2*y+x)
    return unit, mid, wide
