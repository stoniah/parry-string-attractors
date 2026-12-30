"""Sharp bounds for the number of minimal missed words and their length.

Inputs have 1 <= k <= n unless (n,k) = (0,0). See basis.md.
"""


def count_bound(n, k):
    """Maximum number of distinct minimal missed words."""
    if k <= 1:
        return 0
    s = n-k
    m = min(k, s)
    return max(0, min(s+m-1, m*m-max(0, 2*m-s)))


def longest(n, k):
    """Maximize the length of a shortest failure, when a failure is possible."""
    if k < 2 or n < k+2:
        raise ValueError('no missed factor is possible')
    h = (n-k+2)//2
    return [0]*(h+(n-k) % 2)+list(range(1, k))+[0]*(h-1)


def most(n, k):
    """Attain count_bound(n,k) with letters 0,...,k-1."""
    m = min(k, n-k)
    if m <= 1:
        return list(range(k))+[0]*(n-k)
    size = n-k+m
    if m == 2:
        if size <= 5:
            w = [0, 1, 1, 0, 0][:size]
        else:
            w = [0, 0, 1, 1, 0, 1]+[0]*(size-6)
        return w+list(range(m, k))

    # Visit a cycle in both directions. Add two-edge excursions on
    # non-neighbor pairs, then loops and finally any extra copies of 0.
    trail = min(size, m*(m-1)+1)
    pairs = (trail-2*m)//2
    loops = size-trail
    w = []
    for x in range(m):
        w.append(x)
        if 1 <= x <= loops:
            w.append(x)
        if pairs:
            for y in range(x+2, m-int(x == 0)):
                w.extend([y, x])
                pairs -= 1
                if not pairs:
                    break
    w.append(0)
    w.extend(range(m-1, 0, -1))
    w.extend([0]*(trail % 2 + max(0, loops-m+1)))
    return w+list(range(m, k))
