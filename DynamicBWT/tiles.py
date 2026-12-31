"""Binary words with many different subword complexity sequences."""
from functools import lru_cache


def size(t, i, bit):
    return 8*(1 << t) + i + t*(1 << i)*bit


@lru_cache(None)
def tile(t, i, bit):
    width = (2*t-1).bit_length()
    tag = ''.join(v+'0' for v in format(2*i+bit, f'0{width}b'))
    start = str(bit)+'011110'+tag
    return start.ljust(size(t, i, bit)-1, '0')+str(bit)


def contexts(t):
    """Pairs (missing column, bit vector with zero in that column)."""
    return [(i, u) for i in range(0, t, 2) for u in range(1 << t)
            if not (u >> i & 1) and u >> (i+1)]


def target(t, i, u):
    return sum(size(t, j, u >> j & 1) for j in range(t) if j != i)


def cycle(t, diagonal):
    assert t >= 4 and t % 2 == 0
    assert set(diagonal) <= set(contexts(t))
    edges = {}
    for i in range(t):
        j = (i+1) % t
        for u in range(1 << t):
            v = u if (i, u & ~(1 << i)) in diagonal else u ^ (1 << i)
            edges[i, u] = [(j, u), (j, v)]
    stack, path = [(0, 0)], []
    while stack:
        options = edges[stack[-1]]
        if options:
            stack.append(options.pop())
        else:
            path.append(stack.pop())
    assert len(path) == 2*t*(1 << t)+1 and path[0] == path[-1]
    return [(i, u >> i & 1) for i, u in reversed(path[1:])]


def encode(t, diagonal):
    tokens = cycle(t, diagonal)
    circle = ''.join(tile(t, *v) for v in tokens)
    limit = max(target(t, i, (1 << t)-1) for i in range(t))
    return circle + circle[:limit+1], limit
