"""Multiplicity-sensitive two-way BBWT paths. See jumps.md.

Strings use their usual character order. Moves use the linear.py format.
The implementation uses doubling rather than a linear BBWT primitive.
"""
from collections import Counter
from transform import lyndon_factors


def _counting(order, key):
    """Stable sort by integer labels in [0,n)."""
    head = [0]*len(key)
    for i in order:
        head[key[i]] += 1
    total = 0
    for j, count in enumerate(head):
        head[j], total = total, total+count
    out = [0]*total
    for i in order:
        bucket = key[i]
        out[head[bucket]] = i
        head[bucket] += 1
    return out


def _ranks(w):
    rank = [0]*len(w)
    last, r = None, -1
    for i in sorted(range(len(w)), key=w.__getitem__):
        if w[i] != last:
            last, r = w[i], r+1
        rank[i] = r
    return rank


def column(w):
    """Cyclic suffix doubling on the factors. No expanded rotations."""
    n = len(w)
    successor, emitted = list(range(1,n+1)), list(w)
    a = 0
    for f in lyndon_factors(w):
        successor[a+len(f)-1] = a
        emitted[a:a+len(f)] = f[-1:]+f[:-1]
        a += len(f)
    rank = _ranks(w)
    order = _counting(range(n), rank)
    size = 1
    while size < n:
        second = [rank[j] for j in successor]
        order = _counting(_counting(range(n), second), rank)
        new, prev, r = [0]*n, None, -1
        for i in order:
            pair = rank[i], second[i]
            if pair != prev:
                prev, r = pair, r+1
            new[i] = r
        rank = new
        successor = [successor[j] for j in successor]
        size *= 2
    return ''.join(emitted[i] for i in order)


def invert_at_last(w):
    """Decode and report the position spelling F[n] in one-based notation.

    The returned Python split offset is zero-based, immediately BEFORE F[n].
    """
    if not w:
        raise ValueError("the last row requires a nonempty word")
    psi = sorted(range(len(w)), key=w.__getitem__)
    seen, cycles = [False]*len(w), []
    total = 0
    for i in range(len(w)):
        if seen[i]:
            continue
        j, letters, inside = i, [], False
        while not seen[j]:
            if j == len(w)-1:
                last = len(letters)
                inside = True
            seen[j] = True
            j = psi[j]
            letters.append(w[j])
        assert j == i
        total += len(letters)
        if inside:
            offset = len(w)-total+last
        cycles.append(''.join(letters))
    return ''.join(reversed(cycles)), offset


def bound(w):
    """Worst number of paired rounds given just the multiplicities."""
    m, rounds = 0, 0
    for _, c in sorted(Counter(w).items()):
        if m:
            r = c
            while r:
                r -= (r+m-1)//m
                rounds += 1
        m += c
    return rounds


def steps(w):
    """Each step yields the moves, resulting word, and protected suffix length."""
    if not w:
        return
    target = ''.join(sorted(w))
    a = target[0]
    split = w.index(a)
    if split:
        w = w[split:]+w[:split]
        yield [-split], w, 0
    t = 0
    while w != target:
        x = target[len(w)-1-t]
        assert a < x
        y, cut = invert_at_last(w[1:]+a)
        z = y[cut:]+y[:cut]
        assert z[-1] == a and z[t] == x
        while t < len(w) and z[t] == x:
            t += 1
        w = column(z)
        assert w[0] == a and w.endswith(target[-t:])
        yield [-1,'I',-cut,'B'], w, t


def sort_path(w):
    return [op for move, _, _ in steps(w) for op in move]


def between(s, t):
    if sorted(s) != sorted(t):
        raise ValueError("unequal contents")
    if s == t:
        return []
    back = [-m if isinstance(m, int) else {'B':'I', 'I':'B'}[m]
            for m in reversed(sort_path(t))]
    return sort_path(s)+back


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = between(word, sys.argv[2]) if len(sys.argv)>2 else sort_path(word)
    print(path)
    print(sum(isinstance(x, str) for x in path), 'transforms')
