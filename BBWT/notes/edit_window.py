"""Witnesses for edit-window.md. Lengths count input characters, no sentinel."""
from bijective_witness import witness
from bw_witness import instance, dimensions, data, HEAD

MARK = '0001'


def helpers(h):
    if h < 1:
        raise ValueError('h must be positive')
    rank = lambda j: ''.join(b+'1' for b in format(j, f'0{h.bit_length()}b'))
    return ''.join('0'+'1'*j+MARK+tag+rank(h-j if tag == '01' else j)
                   for tag in ('01', '11') for j in range(1, h+1))


def append_pair(h, pad=0):
    """Both Lyndon. Also use x0 versus x1 for a substitution at the end."""
    assert pad >= 0
    x = HEAD+'1'*pad+helpers(h)+'0'+'1'*(h+1)+MARK
    return x, x+'1'


def sentinel_pair(h, before, after):
    """Put the substitution at offset before, placing the helpers on either side."""
    records = helpers(h)
    tail = '0'+'1'*(h+1)+MARK
    room = before-len(tail)
    if room < 0:
        raise ValueError('the moving rows must fit before the edit')
    if room >= len(records):
        left = '1'*(room-len(records))+records+tail
        right = '0'*after
    else:
        if after < len(records)+4:
            raise ValueError('insufficient room for the helpers')
        left = '1'*room+tail
        right = '0000'+records+'0'*(after-len(records)-4)
    return left+'0'+right, left+'1'+right


def prepend_pair(h, copies=1, sigma=2, width=None, pad=0):
    """Delete the old header. After prepending 0 the first key beats the tail."""
    f, _, m, _ = witness(h, copies, sigma, width, pad)
    f = f[2:]
    f[-1] = '0000001'+'1'*(2*h.bit_length())+f[-1][7:]
    s = ''.join(f)
    return s, '0'+s, f, m


def clustered(h, d, copies=1, edited_first=True, front=0, back=0):
    """Place every edited record together, and pad after the header and at end."""
    assert front >= 0 and back >= 0
    x, y, _ = instance(h, d, copies)
    n, k, w, step = dimensions(h, d, copies)
    metadata = list(data(h, d, copies))
    offset = len(HEAD)+2*w
    indices = sorted(range(len(metadata)), key=lambda j: metadata[j][2] != edited_first)
    def reorder(word):
        body = ''.join(word[offset+j*step:offset+(j+1)*step] for j in indices)
        return HEAD+'1'*front+word[len(HEAD):offset]+body+'1'*back
    a, b = reorder(x), reorder(y)
    assert len(a) == len(b) == n+front+back
    left = offset+front+(0 if edited_first else (len(metadata)-k)*step)
    right = left+k*step
    assert a[:left] == b[:left] and a[right:] == b[right:]
    assert sum(u != v for u, v in zip(a, b)) == k
    return a, b, (left, right)
