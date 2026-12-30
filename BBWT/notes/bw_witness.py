"""Binary lower witnesses for the several-edit BW-distance theorem.

A record stores its payload, a marker, a one-bit flag, a guard, and a
fixed-width order tag. Only the flags of designated records change.
"""
from itertools import product

MARK = '10001'
HEAD = '000001'


def encode(bits):
    return ''.join(x+'1' for x in bits)


def digits(z, width):
    return encode(format(z, f'0{width}b'))


def order(z):
    """First digit is binary. Reverse each later digit after an even digit."""
    return (z[0],)+tuple(y if x % 2 else -y for x, y in zip(z, z[1:]))


def data(h, d, copies=1):
    """Yield (copy, key digits, edited, payload digits) in physical order."""
    for c in range(copies):
        for x in product(range(h), repeat=d):
            for side in (0, 1):
                yield c, (side,)+x, False, x
        for tail in product(range(h), repeat=d-1):
            yield c, (0,)+tail+(0,), True, (h-1,)+tail


def dimensions(h, d, copies=1):
    if h < 4 or h % 4 or d < 1 or copies < 1:
        raise ValueError('h must be a positive multiple of four, d and copies positive')
    k = copies*h**(d-1)
    records = k*(2*h+1)
    width = records.bit_length()
    step = 2*h*d+len(MARK)+2+2*width
    return len(HEAD)+2*width+records*step, k, width, step


def instance(h, d, copies=1, pad=0):
    """Return a pair of Lyndon strings and their actual substitution sites."""
    if pad < 0:
        raise ValueError('negative padding')
    n, k, width, step = dimensions(h, d, copies)
    rows = list(data(h, d, copies))
    ranks = [0]*len(rows)
    for r, p in enumerate(sorted(range(len(rows)), key=lambda j:
                                (rows[j][0], order(rows[j][1]), rows[j][2])), 1):
        ranks[p] = r
    parts = [HEAD, digits(0, width)]
    edits = []
    code = [encode('0'*(h-1-i)+'1'+'0'*i) for i in range(h)]
    for p, (_, _, changed, x) in enumerate(rows):
        if changed:
            edits.append(len(HEAD)+2*width+p*step+2*h*d+len(MARK))
        parts.extend((''.join(code[i] for i in x), MARK, '11' if changed else '01',
                      digits(ranks[p], width)))
    a = ''.join(parts)+'1'*pad
    b = bytearray(a, 'ascii')
    for j in edits:
        b[j] = ord('0')
    assert len(a) == n+pad and len(edits) == k
    return a, b.decode('ascii'), edits


def protected(x, i, j, h):
    """Sufficient condition for forcing two extra transitions at level i."""
    return (h//4 <= j < h//2 and
            (i == 0 or i >= 2 and x[i-1] % 2 and x[i] >= h//2 and x[i] % 2 == 0) and
            (i+1 == len(x) or x[i+1] < h//4))


def certificates(h, d, copies=1):
    """Count guaranteed gaps without expanding the records."""
    k = copies*h**(d-1)
    first = k if d == 1 else k//4
    last = k//8 if d >= 3 else 0
    return h//4*(first+last+max(0, d-3)*(k//32))


def gain_bound(h, d, copies=1):
    _, k, width, _ = dimensions(h, d, copies)
    # Delete the preceding tags, all seven marker/flag/guard starts and
    # every changed-record row emitting a payload one. The trailing zeros duplicate
    # the last helper wherever a surviving changed row is present.
    return 2*(certificates(h, d, copies)-k*(2*width+len(MARK)+2+d))
