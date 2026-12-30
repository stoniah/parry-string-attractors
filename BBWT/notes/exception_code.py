"""Direct BBWT and inverse when all nonbulk letters are distinct.

The q exceptions have ranks 0..q-1 ignoring the bulk letter. Exactly
'low' of them are smaller than the bulk letter. Gaps are linear, with
leading and trailing gaps both present. No word expansion is used.
"""
from itertools import chain


class _Available:
    """Fenwick tree for an initially full set of ranks 0..n-1."""

    def __init__(self, n):
        self.tree = [i & -i for i in range(n+1)]

    def remove(self, x):
        i = x+1
        while i < len(self.tree):
            self.tree[i] -= 1
            i += i & -i

    def before(self, x):
        total = 0
        while x:
            total += self.tree[x]
            x &= x-1
        return total

    def select(self, index):
        n = len(self.tree)-1
        i = 0
        for bit in reversed(range(n.bit_length())):
            j = i+(1 << bit)
            if j <= n and self.tree[j] <= index:
                i = j
                index -= self.tree[j]
        assert i < n
        return i


def _pack(lengths):
    """High-side rule, also used on the reflected low side."""
    m = len(lengths)
    order = sorted(range(m), key=lambda x: (-lengths[x], x))
    gaps = [0]*m
    available = _Available(m)
    next_len = next_digit = 0
    for i in range(m, 0, -1):
        x = order[i-1]
        digit = i-1-available.before(x)
        available.remove(x)
        gaps[i-1] = i*(lengths[x]-next_len) + digit-next_digit
        assert gaps[i-1] >= 0
        next_len, next_digit = lengths[x], digit
    return order, gaps


def _unpack(gaps):
    m = len(gaps)
    available = _Available(m)
    order, lengths = [0]*m, [0]*m
    length = digit = 0
    for i in range(m, 0, -1):
        delta, digit = divmod(gaps[i-1]+digit, i)
        length += delta
        x = available.select(i-1-digit)
        available.remove(x)
        order[i-1], lengths[x] = x, length
    return order, lengths


def _check(order, gaps, low):
    n = len(order)
    if not (0 <= low <= n and len(gaps) == n+1 and min(gaps) >= 0 and
            sorted(order) == list(range(n))):
        raise ValueError('expected dense exception ranks and nonnegative linear gaps')


def _key(x, lengths, low):
    return (0, 0, x) if x < low else (1, -lengths[x], x)


def encode(order, gaps, low):
    """Forward BBWT on the exception permutation and gap counts."""
    _check(order, gaps, low)
    q = len(order)
    lengths = [0]*q
    pred = [0]*q
    singleton = gaps[-1]
    start = None
    for x, g in zip(order, gaps):
        lengths[x] = g
        if start is None or _key(x, lengths, low) < _key(start, lengths, low):
            if start is not None:
                pred[start] = prev
            if x < low:
                if start is not None and start < low:
                    lengths[start] = g
                else:
                    singleton = g
            start = x
        else:
            pred[x] = prev
        prev = x
    if start is not None:
        pred[start] = prev
        if start < low:
            lengths[start] = gaps[-1]
    lo, left = _pack(lengths[:low][::-1])
    hi, right = _pack(lengths[low:])
    events = [low-1-j for j in reversed(lo)]+[low+j for j in hi]
    return tuple(pred[x] for x in events), tuple(left[::-1]+[singleton]+right)


def decode(order, gaps, low):
    """Inverse without building a permutation on the expanded positions."""
    _check(order, gaps, low)
    q = len(order)
    lo, left = _unpack(gaps[:low][::-1])
    hi, right = _unpack(gaps[low+1:])
    lengths = left[::-1]+right
    events = [low-1-j for j in reversed(lo)]+[low+j for j in hi]
    nxt = [0]*q
    for pred, x in zip(order, events):
        nxt[pred] = x

    # Visit potential factor starts in token order. Each cycle starts
    # at its least token. Emit the cycles in reverse discovery order.
    seen, cycles = [False]*q, []
    for x in chain(range(low), (low+j for j in hi)):
        if seen[x]:
            continue
        cycle = []
        while not seen[x]:
            seen[x] = True
            cycle.append(x)
            x = nxt[x]
        cycles.append(cycle)
    source, data = [], []
    carry = gaps[low]
    for cycle in reversed(cycles):
        first = cycle[0]
        if first < low:
            data.append(carry)
            carry = lengths[first]
            data.extend(lengths[x] for x in cycle[1:])
        else:
            data.extend(lengths[x] for x in cycle)
        source.extend(cycle)
    data.append(carry)
    return tuple(source), tuple(data)
