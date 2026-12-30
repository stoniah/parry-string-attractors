"""Finite experiment only. See the 13:40 entry in research/log/2026-12-30.md.
One-based unordered attractor pairs of period-doubling prefixes.
"""
from argparse import ArgumentParser


def predicted(n):
    assert n >= 8
    h = 1 << (n.bit_length()-4)
    pairs = set()
    if n < 12*h:
        pairs.update([(3*h, 6*h), (4*h, 6*h)])
    if n >= 10*h-1:
        pairs.add((4*h, 8*h))
    if n >= 12*h-1:
        pairs.add((4*h, 10*h))
    if n >= 13*h-1:
        pairs.add((5*h, 10*h))
    if n >= 14*h-1:
        pairs.update([(6*h, 11*h), (6*h, 12*h)])
    if n == 16*h-1:
        pairs.add((8*h, 12*h))
    return pairs


def direct(w):
    n = len(w)
    # For each possible first mark, maintain a bit set of second marks.
    alive = {i: ((1 << n)-1) ^ ((1 << (i+1))-1) for i in range(n)}
    for size in range(1, n+1):
        hits = {}
        for i in range(n-size+1):
            t = w[i:i+size]
            hits[t] = hits.get(t, 0) | (((1 << size)-1) << i)
        for mask in hits.values():
            alive = {i: (v if mask >> i & 1 else v & mask)
                     for i, v in alive.items() if v}
    return {(i+1, j+1) for i, v in alive.items() for j in range(n) if v >> j & 1}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--through', type=int, default=257)
    end = parser.parse_args().through
    assert end >= 8
    word = '0'
    while len(word) < end:
        word = ''.join('01' if c == '0' else '00' for c in word)
    assert all(int(c) == ((i & -i).bit_length()-1) % 2 for i, c in enumerate(word, 1))
    for n in range(8, end+1):
        found = direct(word[:n])
        assert found == predicted(n), (n, found, predicted(n))
    print('All pairs match the proposed formula for 8 through', end)
