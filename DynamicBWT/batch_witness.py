"""Binary words with a large change at one substring profile coefficient.

The words in each pair are collections (singletons except for splits).
Digits are numbered 0,...,h-1. All lengths exclude sentinels.
"""
from dataclasses import dataclass
from itertools import product


@dataclass
class Pair:
    before: list
    after: list
    edits: int
    index: int
    drop: int


def bitwidth(h):
    if h < 4 or h & (h-1):
        raise ValueError('h must be a power of two, at least 4')
    return h.bit_length()-1


def dimensions(h, d, f=1):
    bitwidth(h)
    if d < 1 or not 1 <= f < h:
        raise ValueError('invalid depth or bundle count')
    k = f*h**(d-1)
    records = (h+1)*k
    # Reserve one extra bit per edited record for deletion or relocation.
    return k, records, 8+records*(48*d*h+14)+k


def fit(n, k):
    """Dyadic parameters of the proof. Use explicit sizes for small tests."""
    if not 1 <= k <= n:
        raise ValueError('invalid budget')
    ell = n.bit_length()+1
    cap = min(k, n//(4096*ell))
    best = None
    b = 2
    while cap and 128*cap*4**b <= n:
        d = 1+(cap.bit_length()-1)//b
        h = 2**b
        if 128*cap*d*h*h <= n:
            best = h, d, cap//h**(d-1)
        b += 1
    if best is None:
        raise ValueError('below asymptotic threshold')
    return best


def fixed_fit(n, k, m):
    """Prescribe coefficient m+1, in the range of Section 6."""
    if not 1 <= k <= n or not 256*(n.bit_length()+1) <= m <= n//64:
        raise ValueError('outside prescribed depth regime')
    cap = min(k, n//(64*m))
    best = None
    b = 2
    while 16*m*cap*(1 << b) <= n:
        h = 1 << b
        d = 1+(cap.bit_length()-1)//b
        if 64*h*d <= m:
            best = h, d, cap//h**(d-1)
        b += 1
    assert best is not None
    return best


def loss(h, d, k):
    if d == 1:
        return k*(h-2)
    num = k*(d+4)*(h-1)*(h-2)
    assert num % (6*h) == 0
    return num//(6*h)


def tag(i, b):
    return ''.join(c+'0' for c in format(i, '0%db' % b))


def instance(h, d, f=1, mode='substitute', n=None, m=None):
    """Change marked 4-runs to 3-runs, or join across broken 3-runs."""
    if mode not in ('substitute', 'delete', 'move', 'join'):
        raise ValueError(mode)
    k, records, base = dimensions(h, d, f)
    n = base if n is None else n
    if n < base:
        raise ValueError('insufficient length')
    surplus = n-base+(0 if mode in ('delete', 'move') else k)
    extra, rem = divmod(surplus, 2*records)
    H = 16*d*h+extra
    padding = shift = 0
    if m is not None:
        H, shift = divmod(m-6-(d-1)*4*h-2*(h-1), 2)
        padding = surplus-records*(2*(H-16*d*h)+shift)
        rem = 0
        if H < 16*d*h or padding < 0:
            raise ValueError('incompatible depth and length')
    b = bitwidth(h)
    t = records.bit_length()
    sep, mark = '01111110', '011100'
    initial = '0'*padding+sep
    old, new = [initial], [initial]
    cuts = []
    pos = len(initial)
    serial = 0

    def arm(digits, right):
        guard = H+right*shift
        w = ['0']*(guard+8*d*h+(2*serial+right < rem))
        w[guard-2*b:guard] = tag(bundle, b)
        for i, v in enumerate(reversed(digits) if right else digits):
            offset = 2*(h-1-v if right else v)
            w[guard+i*4*h+offset] = '1'
        w[-2*t:] = tag(serial+1, t)
        return ''.join(w)

    for bundle in range(f):
        for edited in (False, True):
            for x in product(range(h), repeat=d-int(edited)):
                a = arm(x+(h-1,) if edited else x, False)[::-1]
                bside = arm((0,)+x if edited else x, True)
                before = mark
                end = sep
                if edited:
                    if mode == 'join':
                        cuts.append(pos+len(a)+2)
                    elif mode == 'substitute':
                        before = '011110'
                    else:
                        before = '0111100'
                        if mode == 'move':
                            end = '011111110'
                old.extend((a, before, bside, sep))
                new.extend((a, mark, bside, end))
                pos += len(a)+len(before)+len(bside)+len(sep)
                serial += 1
    x, y = ''.join(old), ''.join(new)
    assert serial == records and len(x) == n and len(y) == n-k*(mode == 'delete')
    if mode == 'substitute':
        assert sum(u != v for u, v in zip(x, y)) == k
    if mode == 'join':
        assert x == y and len(cuts) == k
    docs = [x[l:r] for l, r in zip([0]+cuts, cuts+[len(x)])]
    j = 2*H+shift+len(mark)+(d-1)*4*h+2*(h-1)+1
    return Pair(docs, [y], k, j, loss(h, d, k))
