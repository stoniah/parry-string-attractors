"""Realize an interval of maximizing lengths for an integer density."""


def walk(a):
    # First the directed ring, then Hierholzer in its loopless complement.
    out = [[y for y in range(a) if y != x and y != (x+1) % a] for x in range(a)]
    stack, end = [0], []
    while stack:
        x = stack[-1]
        if out[x]:
            stack.append(out[x].pop())
        else:
            end.append(stack.pop())
    path = list(range(a)) + end[::-1]
    assert len(set(zip(path, path[1:]))) == a*(a-1)
    return path


def construct(n, a, k, s, r):
    assert a >= 2 and k >= a and n >= (k+1)*r-1 and 1 <= s <= r
    if a == k:
        assert s == 1
        return (0,)*(n+1-(a+1)*r) + tuple(i for i in range(a) for _ in range(r)) + (0,)*(r-1)
    assert 2 <= s <= k-a+1
    t = (k-a+s-2)//(s-1)
    assert k+t <= a*(a-1)
    path = walk(a)
    out, vertex, left = [], 0, k-a
    for i in range(k+1):
        if a < i <= a+t:
            size = min(s-1, left)
            left -= size
            out.extend([path[vertex]]*size)
            vertex += 1
        size = r if i < a else r-1
        out.extend([path[vertex]]*size)
        vertex += 1
    assert left == 0 and len(out) == (k+1)*r-1
    return (0,)*(n-len(out)) + tuple(out)


def high(n, a, k, r):
    assert a >= 3 and a*a < 2*k <= 2*a*(a-1) and r >= 3
    assert n >= (k+1)*r-1
    h = k-a
    nonadjacent = [(i, j) for i in range(a) for j in range(i+2, a)
                   if (i, j) != (0, a-1)]
    pairs = nonadjacent[:h//2]
    g = h-2*len(pairs)
    assert 0 <= g <= a
    odd_cycle = a//2 if a % 2 == 0 and g > a//2 else 0
    arcs = []

    def reverse(start, count):
        x = start
        for _ in range(count):
            arcs.append((x, (x-1) % a, (x-2) % a))
            x = (x-2) % a

    for i in range(a):
        for x, y in pairs:
            if i in (x, y):
                arcs.append((i, x+y-i, i))
        if i == 1:
            reverse(i, odd_cycle)
        arcs.append((i, None, (i+1) % a))
    reverse(0, g-odd_cycle)
    assert len(arcs) == k
    seen = {0}
    out = [0]*r
    for x, marker, y in arcs:
        assert out[-1] == x
        if marker is not None:
            out.append(marker)
        out.extend([y]*(r-(y in seen)))
        seen.add(y)
    assert len(out) == (k+1)*r-1
    return (0,)*(n-len(out)) + tuple(out)


def check(w, a, k, s, r):
    assert len(set(w)) == a
    wins = []
    for j in range(1, (len(w)+1)//(k+1)+1):
        d = len({w[i:i+j] for i in range(len(w)-j+1)})
        assert d <= j*k, (a, k, s, r, w, j)
        if d == j*k:
            wins.append(j)
    assert wins == list(range(s, r+1))


if __name__ == '__main__':
    total = max_k = 0
    for a in range(2, 10):
        for k in range(a, a*(a-1)+1):
            for s in range(1, min(8, k-a+1)+1):
                if s == 1 and k > a:
                    continue
                if s > 1 and k+(k-a+s-2)//(s-1) > a*(a-1):
                    continue
                max_k = max(max_k, k)
                for r in sorted({s, s+2, 10}):
                    for pad in [0, 1, 2*k+3]:
                        n = (k+1)*r-1+pad
                        w = construct(n, a, k, s, r)
                        assert len(w) == n
                        check(w, a, k, s, r)
                        total += 1
    print('checked', total, 'max density', max_k)

    total = 0
    for a in range(3, 14):
        for k in range(a*a//2+1, a*(a-1)+1):
            for r in [3, 4, 7]:
                for pad in [0, 1, 2*k+3]:
                    n = (k+1)*r-1+pad
                    w = high(n, a, k, r)
                    check(w, a, k, 3, r)
                    total += 1
    print('paired', total)
