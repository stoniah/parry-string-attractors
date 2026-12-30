"""All minimal factors missed by some transversal. See basis.md.

Intervals are half-open. Groups of equal factors are ordered by first start.
"""
from .linear import Failure
from .transversals import canonical


def _buckets(items, key, size):
    bins = [[] for _ in range(size)]
    for item in items:
        bins[key(item)].append(item)
    return [v for group in bins for v in group]


def _suffix_array(s):
    """DC3 / skew (Kärkkäinen, Sanders and Burkhardt), positive dense symbols."""
    n = len(s)
    if n < 3:
        return sorted(range(n), key=lambda i: s[i:])
    size = max(s)+1
    s = s+[0, 0, 0]
    # The mod-1 part includes n if n == 1 mod 3. Its final triple
    # always includes padding, so ties cannot cross the part boundary.
    sample = list(range(1, n+1, 3))+list(range(2, n, 3))
    order = range(len(sample))
    for k in (2, 1, 0):
        order = _buckets(order, lambda j: s[sample[j]+k], size)
    names = [0]*len(sample)
    prev, name = None, 0
    for j in order:
        i = sample[j]
        triple = s[i:i+3]
        if triple != prev:
            name += 1
            prev = triple
        names[j] = name
    if name < len(sample):
        order = _suffix_array(names)
    a = [sample[j] for j in order]
    ranks = [0]*(n+3)
    for r, i in enumerate(a, 1):
        ranks[i] = r
    b = _buckets((i-1 for i in a if i % 3 == 1), s.__getitem__, size)
    p, q = int(a[0] == n), 0
    result = []
    while p < len(a) and q < len(b):
        i, j = a[p], b[q]
        h = i % 3  # both tails after h symbols are sampled or empty
        if (s[i:i+h], ranks[i+h]) < (s[j:j+h], ranks[j+h]):
            result.append(i)
            p += 1
        else:
            result.append(j)
            q += 1
    return result+a[p:]+b[q:]


def _rows(w, rank):
    """Return row lengths per position and common lengths per letter."""
    n = len(w)
    common = [n]*len(rank)
    length = [0]*n
    stack = []
    for i in reversed(range(n)):
        x = w[i]
        while stack and rank[w[stack[-1]]] > rank[x]:
            stack.pop()
        length[i] = (stack[-1] if stack else n)-i
        common[x] = min(common[x], length[i])
        stack.append(i)

    # Kasai scan. Keep only the minimum adjacent LCP in each letter block.
    sa = _suffix_array([x+1 for x in w])
    index = [0]*n
    for j, i in enumerate(sa):
        index[i] = j
    h = 0
    for i, x in enumerate(w):
        if not index[i]:
            h = 0
            continue
        j = sa[index[i]-1]
        while i+h < n and j+h < n and w[i+h] == w[j+h]:
            h += 1
        if x == w[j]:
            common[x] = min(common[x], h)
        h = max(0, h-1)
    return length, common


def basis_dense(word):
    """List tuples of starts and exclusive stops grouped as tuples of intervals.

    Deterministic linear time and space for integers in [0,len(word)).
    """
    w = list(word)
    n = len(w)
    if not n:
        return []
    pos = [[] for _ in range(n)]
    for i, x in enumerate(w):
        if not 0 <= x < n:
            raise ValueError('expected dense letters in [0,n)')
        pos[x].append(i)
    order = _buckets((x for x in range(n) if pos[x]), lambda x: len(pos[x]), n+1)
    rank = [0]*n
    for j, x in enumerate(order):
        rank[x] = j
    end = [n+1]*n
    right, r = _rows(w, rank)
    left, l = _rows(w[::-1], rank)
    for i, x in enumerate(w):
        if right[i] > r[x]:
            end[i] = min(end[i], i+r[x]+1)
        if left[n-1-i] > l[x]:
            a = i-l[x]
            end[a] = min(end[a], i+1)

    for x in order:
        if l[x] != r[x]:
            continue
        d = r[x]
        p = pos[x]
        cuts = [0]+[j for j in range(1, len(p)) if p[j]-p[j-1] != d]+[len(p)]
        c = min(v-u for u, v in zip(cuts, cuts[1:]))
        for u, v in zip(cuts, cuts[1:]):
            for j in range(u, v-c):
                end[p[j]] = min(end[p[j]], p[j+c]+1)

    best = n+1
    intervals = []
    for i in reversed(range(n)):
        if end[i] < best:
            best = end[i]
            intervals.append((i, best))
    intervals.reverse()

    # Endpoint injection lets us group the survivors with two stable passes.
    by_last = _buckets(intervals, lambda t: w[t[1]-1], n)
    by_pair = _buckets(by_last, lambda t: w[t[0]], n)
    groups = []
    prev = None
    for i, j in by_pair:
        pair = w[i], w[j-1]
        if pair != prev:
            groups.append([])
            prev = pair
        groups[-1].append((i, j))
    return _buckets([tuple(g) for g in groups], lambda g: g[0][0], n)


def basis(word):
    """Expected linear time on hashable symbols with constant-cost dictionaries."""
    return basis_dense(canonical(word))


def shortest_dense(word):
    """Give a shortest missed factor and marks in increasing symbol order."""
    groups = basis_dense(word)
    if not groups:
        return None
    g = min(groups, key=lambda a: a[0][1]-a[0][0])
    count = [0]*(len(word)+1)
    for i, j in g:
        count[i] += 1
        count[j] -= 1
    marks = [-1]*len(word)
    active = 0
    for i, x in enumerate(word):
        active += count[i]
        if not active:
            marks[x] = i
    return Failure(*g[0], tuple(i for i in marks if i >= 0))


def shortest(word):
    """Like shortest_dense for hashable symbols, marks in order of first use."""
    return shortest_dense(canonical(word))
