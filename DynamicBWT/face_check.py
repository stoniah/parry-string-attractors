"""Independent suffix automaton and convex chain tests for tied lengths."""
from itertools import combinations, product
from math import gcd
from gaps import parameters, distances, spell


def counts(w):
    # Every nonroot state contributes one substring at each length
    # strictly above its suffix-link length through its own length.
    link, length, edges = [-1], [0], [{}]
    last = 0
    for ch in w:
        cur = len(edges)
        edges.append({})
        link.append(0)
        length.append(length[last]+1)
        p, last = last, cur
        while p >= 0 and ch not in edges[p]:
            edges[p][ch] = cur
            p = link[p]
        if p < 0:
            continue
        v = edges[p][ch]
        if length[v] == length[p]+1:
            link[cur] = v
            continue
        clone = len(edges)
        edges.append(dict(edges[v]))
        length.append(length[p]+1)
        link.append(link[v])
        link[cur] = link[v] = clone
        while p >= 0 and edges[p].get(ch) == v:
            edges[p][ch] = clone
            p = link[p]
    delta = [0]*(len(w)+2)
    for i in range(1, len(edges)):
        delta[length[link[i]]+1] += 1
        delta[length[i]+1] -= 1
    for i in range(1, len(w)+1):
        delta[i] += delta[i-1]
    return delta[1:-1]


def hull(d):
    stack = []
    for x, y in enumerate(d, 1):
        while len(stack) >= 2:
            (a, b), (c, e) = stack[-2:]
            if (e-b)*(x-c) > (y-e)*(c-a):
                break
            stack.pop()
        stack.append((x, y))
    return tuple(stack)


def minimal():
    for n in range(1, 12):
        seen = {}
        for w in product('01', repeat=n):
            d = counts(w)
            assert d == [len({w[i:i+j] for i in range(n-j+1)}) for j in range(1, n+1)]
            ties = tuple(j for j, v in enumerate(d, 1)
                         if all(v*i >= j*x for i, x in enumerate(d, 1)))
            h = hull(d)
            if h in seen and seen[h] != ties:
                assert n == 11
                return n
            seen[h] = ties
    raise AssertionError('no hull collision')


def family(ell, p, q):
    b, _ = parameters(ell, p, q)
    m = (b-ell-3)//4
    assert m >= 3
    variants = []
    shapes = set()
    wrong = set()
    total = 0
    for chosen in combinations(range(1, m), (m-1)//2):
        bits = [1]+[0]*(b-ell-1)+[1]
        for i in chosen:
            bits[2+2*i] = 1
        g = distances(ell, p, q, bits)
        tail = 2*g[-1]
        wrong.add(hull(counts(spell(g, tail))))
        start = b+2
        old = g[start:start+4*m]
        block = []
        for i in range(m):
            block.extend(old[2*i:2*i+2])
            block.extend(old[4*m-2*i-2:4*m-2*i])
        g[start:start+4*m] = block
        w = spell(g, tail)
        d = counts(w)
        total += len(w)
        loss = [j*((b-ell)*q+p)-q*v for j, v in enumerate(d, 1)]
        assert min(loss) == 0
        win = tuple(j for j, v in enumerate(loss, 1) if not v)
        assert win == tuple(4*q*i for i, e in enumerate(bits, ell) if not e)
        variants.append((chosen, w))
        shapes.add((hull(d), len(win), win[0], win[-1], len(w), w.count('1')))
    assert len(shapes) == 1
    assert len(wrong) > 1
    for (a, x), (bset, y) in combinations(variants, 2):
        changed = [i for i in range(len(x)) if x[i] != y[i]]
        assert len(changed) == 2*len(set(a)^set(bset))
        for i, j in zip(changed[::2], changed[1::2]):
            assert j == i+1 and x[i]+x[j] == y[j]+y[i]
    return len(variants), total


if __name__ == '__main__':
    print('first binary collision', minimal())
    cases = [family(ell, p, q) for q in range(2, 6)
             for p in range(1, q) if gcd(p, q) == 1 for ell in (40, 56)]
    print('families', len(cases), 'words and lengths', tuple(map(sum, zip(*cases))))
