"""Lower witnesses for BBWT sensitivity. Symbols are ordered from '0' upwards."""
from itertools import product

OLD = '000100001'
NEW = '000000001'
END = '00001'


def code(x, width, sigma=2):
    """Fixed width, each digit followed by 1."""
    bits = []
    for _ in range(width):
        x, r = divmod(x, sigma)
        bits.append(chr(48+r)+'1')
    assert x == 0
    return ''.join(reversed(bits))


def witness(h, copies=1, sigma=2, width=None, pad=0):
    """Return old factors, new text, number of keys, and payload metadata."""
    if h < 1 or copies < 1 or sigma < 2 or pad < 0:
        raise ValueError('invalid dimensions')
    if width is None:
        width = 1
        while sigma**width < copies:
            width += 1
    assert width >= 1 and sigma**width >= copies
    # Delimiters h and 2h+1 sit inside the ordered list of tail digits.
    m = (2*h+2).bit_length()
    digits = [code(j, m) for j in range(2*h+3)]
    lo, hi = digits[h], digits[2*h+1]
    choices = [(j, h-j) for j in range(h)]
    choices += [(h+j, j) for j in range(1, h+1)]
    choices += [(2*h+2, h+1)]
    marker = ['000001'+code(j, h.bit_length()) for j in range(h)]
    tail = ['0000001']
    keys = set()
    for c in range(copies):
        name = code(c, width, sigma)
        for vector in product(choices, repeat=h):
            blocks = [digits[j]+'0'+'1'*d+mark for (j, d), mark in zip(vector, marker)]
            echoes = [digits[j] for j, _ in vector]
            tail.append(''.join(blocks)+name+''.join(echoes))
            for i in range(h):
                keys.add(marker[i]+''.join(blocks[i+1:])+name+''.join(echoes[:i]))
    assert len(keys) == copies*h*(2*h+1)**(h-1)
    pairs = []
    for key in sorted(keys, reverse=True):
        pairs.extend((key+hi+'000'+'1'*(h+1), key+lo+'0001'))
    tail.append('1'*pad+END)
    factors = ['0001', '00001']+pairs+[''.join(tail)]
    assert ''.join(factors[:2]) == OLD
    new = NEW+''.join(factors[2:])
    return factors, new, len(keys), (keys, lo, hi)


def removed(factors):
    """Starts removed from both lists before counting transitions."""
    drop = set(range(len(OLD)))
    offset = len(OLD)
    for record in factors[2:-1]:
        first = record.rindex('000')  # start of the final separator
        drop.update(range(offset+first, offset+first+4))
        offset += len(record)
    end = offset+len(factors[-1])
    drop.update(range(end-len(END), end))
    return drop
