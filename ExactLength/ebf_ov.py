"""Two-list OV to one EBF vector on joint or separate forward CDAWGs.

Blocks are (marker, prefix length). Letters 0..width-1 form the spine.
Graph construction operates on the block sequence, never the text.
"""
from collections import defaultdict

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


def compressed(blocks, width):
    """Return local CDAWG and its alphabet map.

    One fixed prefix length per marker, with some full block present.
    Two padding letters are added outside the block sequence.
    """
    sizes = dict(blocks)
    if min(sizes) < width or max(sizes.values()) != width or min(sizes.values()) < 0:
        raise ValueError('invalid prefix lengths or markers')
    if any(sizes[x] != n for x, n in blocks):
        raise ValueError('one marker cannot expand two different ways')
    alphabet = list(range(width))+sorted(sizes)
    codes = {x: j for j, x in enumerate(alphabet)}
    k = len(alphabet)
    letters = [k]+[codes[x] for x, _ in blocks]+[k+1]
    lengths = [0]+[n for _, n in blocks]+[0]
    offset = [0]
    for n in lengths:
        offset.append(offset[-1]+1+n)

    sa, lcp, _ = _global(letters)
    rmq = _Ranges(lcp)
    groups = defaultdict(list)
    for i, start in enumerate(sa):
        if start and lengths[start-1]:
            groups[lengths[start-1]].append(i)

    # Leaf equivalence and exact keys for non-unary states.
    dag, count, shortest = [[]], [1], [0]
    lookup = {(1, 0): 0}

    def intern(row):
        number = sum(count[u] for _, u, _ in row)
        rest = min(shortest[u]+w for _, u, w in row)
        if (number, rest) not in lookup:
            lookup[number, rest] = len(dag)
            dag.append(row)
            count.append(number)
            shortest.append(rest)
        return lookup[number, rest]

    def trie(order):
        # Induced compact trie. All depths here are block counts.
        depth, pos, children, spine = [0], [None], [[]], [0]
        for j, rank in enumerate(order):
            i = sa[rank]
            if j:
                h = rmq.rmq(order[j-1]+1, rank+1)[0]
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
            depth.append(len(letters)-i)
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
                start = i+depth[v]
                row.append((letters[start], dest[u], offset[i+depth[u]]-offset[start]))
            if not v:
                return row
            dest[v] = intern(row)

    root = trie(range(len(sa)))
    for n in range(width, 0, -1):
        row = trie(groups[n])
        if n < width:
            row.append((n, dest, length+1))
        if len(row) == 1:
            _, dest, length = row[0]
        else:
            dest, length = intern(row), 0
        root.append((n-1, dest, length+1))
    assert intern(root) == len(dag)-1
    last = len(dag)-1
    return [[(a, last-u, w) for a, u, w in row] for row in reversed(dag)], alphabet, False
