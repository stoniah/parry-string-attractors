"""Independent finer-grid tests for row 2. Assumes the top and profile lemmas.
Bit i on the right stands for distance i+1. Verifies all large-budget splits.
"""
from itertools import accumulate


def symbol(i):
    return ((i & -i).bit_length()-1) % 2


def hits(p, d):
    q, r = divmod(p, d)
    triple = any(all(symbol(t) == 0 for t in range(s, s+3))
                 and s*d <= p <= (s+2)*d for s in range(q-2, q+1))
    if d == 1:
        return (triple,)
    pad = 0 if d == 2 else d//2
    left = r == 0 and not symbol(q) or 0 < d-r <= pad and not symbol(q+1)
    right = r <= pad and not symbol(q)
    return triple, left, right


def graph(k):
    h = 2**k
    rows = [(1 << h)-1]*h
    for i in range(1, k+1):
        d = h >> i
        middle = hits(12*h, d)
        right = [hits(24*h-z, d) for z in range(1, h+1)]
        choices = [sum(1 << z for z, bit in enumerate(bits) if bit)
                   for bits in zip(*right)]
        for a in range(1, h+1):
            for j, hit in enumerate(hits(8*h+a, d)):
                if not hit and not middle[j]:
                    rows[a-1] &= choices[j]
    return rows


def check(k):
    h = 2**k
    M = 2*h-2
    rows = graph(k)
    F = lambda t: (rows[0] & ((1 << t)-1)).bit_count()
    G = F(h)
    assert rows[-1] == 1 << (h//2-1)
    assert [a+1 for a, row in enumerate(rows) if row.bit_count() == h] == [h//2]
    for j in range(1, k+1, 2):
        d = h >> j
        assert rows[d-1] & ((1 << (2*d))-1) == (1 << (2*d))-1
    J = (3*k+12-(-1)**k)*h-17
    counts = list(accumulate((row.bit_count() for row in rows), initial=0))
    assert 3*(counts[-1]+2*(M-1)) == J
    # Hold the lesser deficit u fixed. Count pairs missed by BOTH thresholds
    # with a rolling rectangle sum. If v>=h only the a-threshold can survive.
    rect = [0]*h
    best = [(-1, []) for _ in range(h+2)]
    for u in range((h+1)//2+1):
        if u:
            for v in range(h):
                rect[v] += (rows[u-1] & ((1 << v)-1)).bit_count()
        for v in range(max(u, 2-u), h+2-u):
            r = u+v
            pairs = counts[-1]-rect[v] if v < h else counts[M+1-v]-counts[u]
            score = 3*(2*(M-r+1-(u == 0))+pairs-G*(u == 0))
            value, splits = best[r]
            if score > value:
                best[r] = score, [u]
            elif score == value:
                splits.append(u)
    for r in range(2, h+2):
        assert best[r] == (J-6*(r-2)-3*(F(r-1)+(r == h+1)), [1])
    print("h", h, "pairs", counts[-1], "budgets", h)


if __name__ == "__main__":
    for k in range(2, 11):
        check(k)
