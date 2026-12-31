"""Independent period-doubling triple enumeration. See triples.md for commands."""
from itertools import combinations
from functools import reduce
from operator import and_

def D(i):
    return str(((i & -i).bit_length() - 1) % 2)

def word(i, n):
    return ''.join(map(D, range(i, i + n)))

def constraints(s):
    """Shortest word per end-position class, then inclusion-minimal supports."""
    n = len(s)
    l = [0]
    par = [-1]
    occ = [0]
    trans = [{}]
    last = 0
    for i, ch in enumerate(s):
        p = last
        last = len(l)
        l.append(i + 1)
        par.append(0)
        occ.append(1 << i)
        trans.append({})
        while p >= 0 and ch not in trans[p]:
            trans[p][ch] = last
            p = par[p]
        if p < 0:
            continue
        q = trans[p][ch]
        if l[p] + 1 == l[q]:
            par[last] = q
            continue
        clone = len(l)
        l.append(l[p] + 1)
        par.append(par[q])
        occ.append(0)
        trans.append(trans[q].copy())
        while p >= 0 and trans[p].get(ch) == q:
            trans[p][ch] = clone
            p = par[p]
        par[last] = par[q] = clone
    masks = set()
    for j in sorted(range(1, len(l)), key=l.__getitem__, reverse=True):
        mask = occ[j]
        occ[par[j]] |= mask
        r = l[par[j]] + 1
        width = 1
        while width < r:
            step = min(width, r - width)
            mask |= mask >> step
            width += step
        masks.add(mask)
    out = []
    for m in sorted(masks, key=int.bit_count):
        if not any((o & m == o for o in out)):
            out.append(m)
    return out

def sets(s):
    """Minimum solutions, assuming some solution of size at most three."""
    masks = constraints(s)
    ans = set()

    def visit(chosen, forbidden, left, d):
        if not left:
            ans.add(tuple(sorted(chosen)))
            return
        options = reduce(and_, left) if d == 1 else left[0]
        options &= ~forbidden
        while options:
            bit = options & -options
            options -= bit
            v = chosen + [bit.bit_length() - 1]
            if d == 1:
                ans.add(tuple(sorted(v)))
            else:
                visit(v, forbidden, [m for m in left if not m & bit], d - 1)
            forbidden |= bit
    visit([], 0, masks, 3)
    best = min(map(len, ans))
    return {a for a in ans if len(a) == best}

def literal(s):
    """Every literal substring and every candidate subset up to size three."""
    masks = {}
    for i in range(len(s)):
        for j in range(i + 1, len(s) + 1):
            t = s[i:j]
            masks[t] = masks.get(t, 0) | (1 << j) - (1 << i)
    for m in [1, 2, 3]:
        ans = set()
        for a in combinations(range(len(s)), m):
            bm = sum((1 << i for i in a))
            if all((bm & m for m in masks.values())):
                ans.add(a)
        if ans:
            return ans

def check(k, i):
    h = 1 << k
    M = 2 * h - 2
    e = (-1) ** k
    g = 1 << k // 2
    p, c = [(48, 17), (8, 17), (6, 21), (44, 25)][i - 1]
    L = (c - 1) * h
    maxn = [h * (6 * k * k + 36 * k + 44) + 2, h * (12 * k * k + 64 * k + 60) + (8 * (-2) ** k + 19) // 3, h * (12 * k * k + 70 * k + 76) + (2 * (-2) ** k + 22) // 3, h * (12 * k * k + 78 * k + 106) + (14 * (-2) ** k + 7) // 3][i - 1]
    minn = [46, 69, 84, 113][i - 1] if k == 0 else [h * (36 * k + 132 - 4 * e) + 6 * k - 5 - 27 * e + g * (180 if e == 1 else 120), h * (42 * k + 120 + 2 * e) + 12 * k - 2 + 54 * e + g * (132 if e == 1 else 396), h * (72 * k + 240 - 8 * e) + 12 * k - 10 + 54 * e + g * (156 if e == 1 else 468), h * (96 * k + 384) + 12 * k - 81 - 57 * e + g * (432 if e == 1 else 288)][i - 1] // 6
    expected = 0 if k == 0 else [0, (3 * k + 12 - e) * h - 17, 0, ((12 * k + 12 + 4 * e) * h + 5 + 3 * e - (30 + 6 * e) * g) // 6][i - 1]

    def compute(x, y):
        s = word(p * h - x, L + 1 + x + y)
        got = sets(s)
        assert len(next(iter(got))) == 3
        return {(a - x, b - x, d - x) for a, b, d in got}
    final = compute(M, M)
    assert len(final) == maxn and len(compute(0, 0)) == minn
    assert all((0 <= a < d <= L for a, b, d in final))
    if k >= 5:
        print('endpoints only', k, i, minn, maxn, flush=True)
        return

    def pos(x, y):
        return 1 << x * (M + 1) + y
    profiles = {u: 0 for u in final}
    sizes = {}
    prev = {}
    for x in range(M + 1):
        now = {}
        for y in range(M + 1):
            got = compute(x, y)
            if x:
                assert prev[y] <= got
            if y:
                assert now[y - 1] <= got
            now[y] = got
            sizes[x, y] = len(got)
            assert (len(got) == maxn) == (x == y == M)
            assert (len(got) == minn) == (x == y == 0)
            for u in got:
                profiles[u] |= pos(x, y)
            if not x * y:
                continue
            C = len(got) + minn - sizes[x, 0] - sizes[0, y]
            B = len(got) + sizes[x - 1, y - 1] - sizes[x - 1, y] - sizes[x, y - 1]
            if i in (1, 3):
                assert C == B == 0
            if i == 2:
                assert C == 0 if x + y < M else C > 0
                assert B == 0 if x + y < M else B >= 6 and B % 3 == 0 if x + y == M else B in (0, -3)
            if i == 4:
                assert C <= 0 and B == -int((4 * h - 1 - x, 12 * h, 20 * h + 1 + y) in final)
        prev = now
    single = {sum((pos(x, y) for x in range(t, M + 1) for y in range(M + 1))) for t in range(M + 1)} | {sum((pos(x, y) for y in range(t, M + 1) for x in range(M + 1))) for t in range(M + 1)}
    joint = 0
    for (a, b, d), q in profiles.items():
        z = L - d
        if q not in single:
            joint += 1
        if i == 2 and b in (4 * h, 8 * h, 12 * h) and (max(a, z) <= h and min(a, z) < h or (min(a, z) == 0 and max(a, z) < 2 * h)):
            assert q == sum((pos(x, y) for x in range(M + 1) for y in range(M + 1) if a and x >= 2 * h - 1 - a and (y >= a - 1) or (z and x >= z - 1 and (y >= 2 * h - 1 - z)))), (k, i, a, b, z)
        elif i == 4 and b == 12 * h and (min(a, z) > 2 * h) and (max(a, z) < 4 * h - 1):
            assert q == sum((pos(x, y) for x in range(M + 1) for y in range(M + 1) if x >= 4 * h - 1 - a or y >= 4 * h - 1 - z))
        else:
            assert q in single
    assert expected == joint
    if i == 2 and k:
        from peaks import verify
        verify(k, sizes)
    print('all flanks', k, i, minn, maxn, joint, flush=True)
# Only compare peak predictions after obtaining the counts independently.
if __name__ == '__main__':
    for k in range(7):
        for i in range(1, 5):
            check(k, i)
