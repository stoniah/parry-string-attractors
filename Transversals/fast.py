"""Accelerated distinct-block reduction from recognition.md. Exact substring keys."""
from collections import defaultdict
from heapq import heapify, heappop, heappush

from .transversals import canonical


def _keys(w):
    # Equal ranks at level j mean identical length-2**j strings.
    levels = [w]
    width = 1
    while 2*width <= len(w):
        ids = {}
        row = levels[-1]
        levels.append([ids.setdefault(pair, len(ids))
                       for pair in zip(row, row[width:])])
        width *= 2

    def key(a, b):
        n = b-a
        if not n:
            return (0,)
        j = n.bit_length()-1
        return n, levels[j][a], levels[j][b-(1 << j)]

    return key


def recognize(word):
    """Expected O(n log n) time and O(n log n) space, no probabilistic matches."""
    w = canonical(word)
    if not w:
        return True
    n = len(w)
    key = _keys(w)
    positions = defaultdict(list)
    for i, x in enumerate(w):
        positions[x].append(i)
    freq = [len(positions[x]) for x in range(len(positions))]
    heap = [(m, x) for x, m in enumerate(freq)]
    heapify(heap)
    intervals = [(0, n)]
    owner = [0]*n
    active = {key(0, n)}

    def discard(a, b):
        for i in range(a, b):
            owner[i] = -1
            x = w[i]
            freq[x] -= 1
            if freq[x]:
                heappush(heap, (freq[x], x))

    while active:
        m, x = heappop(heap)
        if freq[x] != m:
            continue
        hits = [i for i in positions[x] if owner[i] >= 0]
        block = owner[hits[0]]
        if any(owner[i] != block for i in hits):
            return False
        a, b = intervals[block]
        active.remove(key(a, b))
        i = hits[0]
        if m > 1:
            cuts = [a-1, *hits, b]
            if any(key(l+1, r) != key(a, i) for l, r in zip(cuts, cuts[1:])):
                return False
            discard(i, b)
            pieces = [(a, i)]
        else:
            discard(i, i+1)
            pieces = sorted([(a, i), (i+1, b)], key=lambda p: p[0]-p[1])
        for j, (l, r) in enumerate(pieces):
            if l == r:
                continue
            token = key(l, r)
            if token in active:
                discard(l, r)
                continue
            active.add(token)
            if j == 0:
                intervals[block] = (l, r)
            else:
                owner[l:r] = [len(intervals)]*(r-l)
                intervals.append((l, r))
    return True
