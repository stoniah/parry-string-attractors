"""Counts up to letter renaming, and additionally up to reversal."""


def gap_coefficients(size, degree, reflection):
    # Initial rows -1 and 0. For reflection the size is the number of
    # noncentral mirror orbits. Truncate in x at the requested degree.
    old = [0] * (degree+1)
    row = [1] + [0] * degree
    stride = 2 if reflection else 1
    for i in range(1, size+1):
        curr = []
        prefix = 0
        previous = [0] * stride
        for j, value in enumerate(row):
            a = value + (row[j-stride] if j >= stride else 0)
            if reflection:
                a += prefix
            a += stride * (i-1) * previous[j % stride]
            curr.append(a)
            prefix += value
            previous[j % stride] += old[j]
        old, row = row, curr
    return row


def counts(n, k):
    """Return (renaming classes, classes fixed by reversal, joint orbits)."""
    if not 1 <= k <= n:
        raise ValueError('require 1 <= k <= n')
    if n > 2*k or k == 1:
        return 1, 1, 1
    if n == 2*k:
        return {2: (4, 2, 3), 3: (5, 1, 3), 4: (3, 1, 2)}.get(k, (1, 1, 1))
    g, r = 2*k-n+1, n-k
    total = gap_coefficients(g, r, False)[r]
    mirrors = gap_coefficients(g//2, r, True)
    fixed = mirrors[r] + (mirrors[r-1] if g % 2 and r else 0)
    return total, fixed, (total + fixed)//2


if __name__ == '__main__':
    assert counts(8, 6) == (65, 9, 37)
    assert counts(7, 5)[1] == 7
    assert counts(5, 3)[1] == 2
    print('Classes, fixed, orbits at n=8 k=6', counts(8, 6))
