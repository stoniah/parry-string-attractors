"""An oscillating family for consecutive BWT, sentinel BWT and BBWT run counts."""
P = '011'


def stem(h, zeros=5):
    """The final zero supplies the exceptional predecessor of the repeated tail."""
    if h < 2 or zeros < 5:
        raise ValueError('h >= 2 and zeros >= 5 required')
    pieces = ['0'*zeros+'1']
    for j in range(1, h+1):
        for tip, tag in [('0', h-j), ('01', j)]:
            pieces.append('0'+P*j+tip+'000'+'1'*(3+tag)+'001')
    pieces.append('0')
    prefix = ''.join(pieces)
    assert len(prefix) == 4*h*h+26*h+zeros+2
    return prefix


def quartet(h, m, zeros=5):
    """The four words at and between two complete tail copies."""
    if m < h+2:
        raise ValueError('m >= h+2 required')
    base = stem(h, zeros)+P*m
    return [base+P[:r] for r in range(4)]


def block(h, m, high):
    """Predicted subword for sorted rows beginning in 0110."""
    pieces = []
    for k in range(1, h+1):
        p = h-k
        if high:
            pieces.append('1'*p+'010'+'1'*p)
        else:
            pieces.append('1'*(p+1)+'00'+'1'*p)
    pieces.append('1'*(m-h-1)+'0')
    return ''.join(pieces)


def sliding(h, w, steps):
    """Exactly w+steps letters, first window high, next window low."""
    first = quartet(h, h+2)[2]
    pad = w-len(first)
    if not 1 <= steps <= pad:
        raise ValueError('need initial padding for every left deletion')
    return '0'*pad+first+('101'*(steps//3+1))[:steps]

def base_groups(h, m, zeros=5):
    """Predicted complete circular BWT of stem(h,zeros) + P*m, by prefix."""
    left = (h-1)//2
    tail = []
    for i in range(h+1):
        for j in range(1, h+1):
            for size in (h-j, j):
                if size >= i:
                    tail.append('0' if size == i else '1')
    return {
        '000': ('1'+'0'*(zeros-4)+'1'*h+'00'+'10'*left+'01'*(h-1-left)+'1'),
        '001': '0'+'1'*(4*h+1)+'0'*(2*h),
        '010': '1'*h+'0'*(2*h+1),
        '0110': block(h, m, False),
        '0111': '0'*(2*h),
        '100': '1'*(h+1)+'0'*h+'1'*(2*h)+'0'*(2*h+1),
        '101': '1'*(h*h+m-1),
        '110': '0'*(h+1)+'1'*(2*h)+'0'*(h*h+m-1),
        '111': ''.join(tail),
    }


def base_runs(h):
    return 7*h+16-h % 2
