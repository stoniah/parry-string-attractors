"""Binary lower bounds for the suffix paths in suffix-paths.md."""
from edit_window import helpers, MARK


def circular(h, copies):
    assert h >= 2 and copies > 0
    return '10000'*copies + helpers(h) + '0' + '1'*(h+1) + MARK


def active(h, q):
    assert 5 <= q <= h
    return '0'*q + '1'*h + MARK


def tail(h):
    """Two oppositely ordered lists at each odd threshold."""
    def code(j):
        return ''.join(b+'1' for b in format(j, f'0{h.bit_length()}b'))

    def record(q, j, side):
        rank = h-j if side == -1 else j
        return ('0'+'1'*j+MARK+'0'*q+'1'*(h+side)+'01'+code(rank))

    assert h >= 7
    return '0'*(h+1)+'1'+''.join(record(q, j, side)
                                 for q in range(5, h, 2)
                                 for side in (-1, 1)
                                 for j in range(1, h))


def bijective(h, copies):
    """Use h**2 copies for the asymptotic lower bound."""
    assert copies >= 0
    return active(h, h)*copies + tail(h)
