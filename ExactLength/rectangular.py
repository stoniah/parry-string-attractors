"""Rectangular OV batches for extended bispecial factors, without expansion.

A block (c, k) spells marker c followed by the first k spine symbols.
Use ExactLength.ebf_ov.compressed on each list or on joined(docs).
"""


def batch(rows, columns, dimension, *, padding=True):
    """Use all rows and one column batch of width m >= 2.

    Returns spine width, documents and the dense digit representation for
    every group. Final rows are padded cyclically. The caller pads columns.
    Optional padding adds a row-free negative so the graph contains
    at least len(rows)*(dimension+1) distinct centers in either model.
    A surviving pair has descriptor (width+i, tag[t], j+2) with zero-based
    row i+m*t and column j. The last component is its spine prefix length.
    """
    m = len(columns)
    if (m < 2 or not rows or dimension < 0 or
            any(x < 0 or x >= 1 << dimension for seq in (rows, columns) for x in seq)):
        raise ValueError('invalid rows, columns or dimension')
    width = m+1
    groups = (len(rows)+m-1)//m
    total = ((len(rows)*(dimension+1)+m-1)//m if padding else groups)
    z, y, u, h, f = range(width+2*m, width+2*m+5)
    free = f+1+dimension

    # Distinct position alphabets. Allocate only the digits that occur.
    powers = [1]
    while powers[-1]*m < total:
        powers.append(powers[-1]*m)
    tags = [[] for _ in range(total)]
    for p in reversed(powers):
        for t, tag in enumerate(tags):
            tag.append(free+(t//p) % m)
        free += min(m, 1+(total-1)//p)

    def put(out, char, t, length):
        out.append((char, 0))
        out.extend((a, 0) for a in tags[t][:-1])
        out.append((tags[t][-1], length))

    def doc(k):
        out = []
        bit = 1 << (k-1) if k else 0
        for t in range(groups):
            for i in range(m):
                if not bit or rows[(t*m+i) % len(rows)] & bit:
                    put(out, width+i, t, width)
        for t in range(groups):
            put(out, z, t, width)
            put(out, y, t, width)
        out.append((h, 0))
        for t in range(groups):
            for j, x in enumerate(columns, 1):
                if not bit or x & bit:
                    put(out, u, t, j)
        out.append((f+k, 0))
        return out

    pos = doc(0)
    prefix = pos[:pos.index((h, 0))+1]
    renamed = [(c+m if width <= c < width+m else c, n) for c, n in pos]
    docs = [pos, prefix, renamed]+[doc(k+1) for k in range(dimension)]
    if padding:
        extra = []
        for t in range(total):
            put(extra, z, t, width)
            put(extra, y, t, width)
        extra.append((h, 0))
        for t in range(total):
            for j in range(1, m+1):
                put(extra, u, t, j)
        extra.append((f, 0))
        docs.append(extra)
    return width, docs, tags[:groups]
