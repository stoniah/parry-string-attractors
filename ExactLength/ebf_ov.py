"""Two-list OV to one EBF vector on joint or separate forward CDAWGs.

Blocks are (marker, prefix length). Letters 0..width-1 form the spine.
Graph construction operates on the block sequence, never the text.
"""
from Transversals.basis import _buckets

from ExactLength.explicit import _global
from ExactLength.index import _Ranges


def instance(a, b, dimension):
    """Two equal-sized lists of bitsets. The first document is positive."""
    m = len(a)
    if not m or len(b) != m or any(not 0 <= t < 1 << dimension for t in a+b):
        raise ValueError('expected two nonempty lists of equal size in the stated dimension')
    width = m+1
    z = width+m
    end = iter(range(z+2+m, z+3+m+dimension))

    def full(rows):
        return [(width+i, width) for i in rows]+[(z, width), (z+1, width)]

    def short(cols):
        return [(z+2+j, j+1) for j in cols]+[(next(end), 0)]

    head = full(range(m))
    tail = short(range(m))
    docs = [head+tail, head, head[-2:]+tail]
    for k in range(dimension):
        docs.append(full(i for i, t in enumerate(a) if (t >> k) & 1)+
                    short(j for j, t in enumerate(b) if (t >> k) & 1))
    return width, docs


def joined(docs):
    sep = max(a for doc in docs for a, _ in doc)+1
    out = list(docs[0])
    for i, doc in enumerate(docs[1:]):
        out.append((sep+i, 0))
        out.extend(doc)
    return out


def _radix(items, key, base):
    """Stable sort by keys in [0, base**2)."""
    by_low = _buckets(items, lambda i: key(i) % base, base)
    return _buckets(by_low, lambda i: key(i) // base, base)


def compressed(blocks, width):
    """Return local CDAWG and its alphabet map.

    Every occurrence may have its own expansion length. A full
    block is required. Boundary letters are added outside the input.
    """
    if (width <= 0 or not blocks or any(a < width or not 0 <= n <= width
                                       for a, n in blocks)
            or not any(n == width for _, n in blocks)):
        raise ValueError('invalid prefix lengths or markers')
    base = len(blocks)+width+3

    def marker(i):
        return blocks[i][0]

    if max(map(marker, range(len(blocks)))) < base**2:
        order = _radix(range(len(blocks)), marker, base)
    else:
        order = sorted(range(len(blocks)), key=marker)
    alphabet = list(range(width))
    letters = [0]*(len(blocks)+2)
    for i in order:
        if marker(i) != alphabet[-1]:
            alphabet.append(marker(i))
        letters[i+1] = len(alphabet)-1
    k = len(alphabet)
    letters[0], letters[-1] = k, k+1
    lengths = [0]+[n for _, n in blocks]+[0]
    offset = [0]
    for n in lengths:
        offset.append(offset[-1]+1+n)

    # All markers rank above the spine. At ties, continuing on the
    # spine sorts before a shorter prefix followed by another marker.
    order = _buckets(range(len(letters)), lambda i: width-lengths[i], width+1)
    ranks = [0]*len(letters)
    prev, rank = None, -1
    for i in _buckets(order, letters.__getitem__, k+2):
        token = letters[i], lengths[i]
        if token != prev:
            rank += 1
            prev = token
        ranks[i] = rank
    sa, lcp, _ = _global(ranks)
    rmq = _Ranges(lcp)
    groups = [[] for _ in range(width+1)]
    for i, start in enumerate(sa):
        if start and lengths[start-1]:
            groups[lengths[start-1]].append(i)

    # Leaf equivalence and exact keys for non-unary states.
    dag, count, shortest = [[]], [1], [0]

    def record(row):
        count.append(sum(count[u] for _, u, _ in row))
        shortest.append(min(shortest[u]+w for _, u, w in row))
        dag.append(row)
        return len(dag)-1

    def trie(order):
        # Induced compact trie. Depths are in expanded letters.
        depth, pos, children, spine = [0], [None], [[]], [0]
        for j, rank in enumerate(order):
            i = sa[rank]
            if j:
                common = rmq.rmq(order[j-1]+1, rank+1)[0]
                v, w = i+common, sa[order[j-1]]+common
                h = offset[v]-offset[i]
                if letters[v] == letters[w]:
                    h += 1+min(lengths[v], lengths[w])
                while depth[spine[-1]] > h:
                    spine.pop()
                if depth[spine[-1]] < h:
                    prev = children[spine[-1]]
                    children.append([prev.pop()])
                    prev.append(len(depth))
                    spine.append(len(depth))
                    depth.append(h)
                    pos.append(i)
            children[spine[-1]].append(len(depth))
            children.append([])
            depth.append(offset[-1]-offset[i])
            pos.append(i)
        visit = [0]
        for v in visit:
            visit.extend(children[v])
        dest = [0]*len(depth)
        for v in reversed(visit):
            if not children[v] and v:
                continue
            row = []
            for u in children[v]:
                i = pos[u]
                start = offset[i]+depth[v]
                # A negative initial encodes an unresolved position.
                row.append((~start, dest[u], depth[u]-depth[v]))
            if not v:
                return row
            dest[v] = record(row)

    root = trie(range(len(sa)))
    for n in range(width, 0, -1):
        row = trie(groups[n])
        if n < width:
            row.append((n, dest, length+1))
        if len(row) == 1:
            _, dest, length = row[0]
        else:
            dest, length = record(row), 0
        root.append((n-1, dest, length+1))
    last = record(root)
    assert count[last] == offset[-1]

    # Resolve all initial-letter queries with one sorted merge.
    queries = [(~a, v, j) for v, row in enumerate(dag)
               for j, (a, _, _) in enumerate(row) if a < 0]
    block = 0
    for start, v, j in _radix(queries, lambda q: q[0], base):
        while offset[block+1] <= start:
            block += 1
        delta = start-offset[block]
        _, u, w = dag[v][j]
        dag[v][j] = (letters[block] if not delta else delta-1, u, w)

    # Count strictly decreases along every edge after unary suppression.
    # This order simultaneously minimizes and numbers topologically.
    by_tail = _radix(range(len(dag)), shortest.__getitem__, base)
    representative, ids = [], [0]*len(dag)
    prev = None
    for v in reversed(_radix(by_tail, count.__getitem__, base)):
        key = count[v], shortest[v]
        if key != prev:
            representative.append(v)
            prev = key
        ids[v] = len(representative)-1
    return [[(a, ids[u], w) for a, u, w in dag[v]]
            for v in representative], alphabet, False
