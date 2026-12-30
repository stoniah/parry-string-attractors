"""Independent literal BBWT, signed cuts, eliminated relation and parity cases."""
from functools import cmp_to_key
from random import Random


def literal(s):
    rows = []
    while s:
        i = min(range(len(s)), key=lambda j: s[j:])
        f, s = s[i:], s[:i]
        rows.extend(f[j:]+f[:j] for j in range(len(f)))
    rows.sort(key=cmp_to_key(lambda a, b: (a+b > b+a) - (a+b < b+a)))
    out = "".join(r[-1] for r in rows)
    i = out.index("a")
    return out[i:] + out[:i]


def word(e, x, y, z):
    u, v = "dc" if e else "cd"
    return "a"+"b"*x+u+"b"*y+v+"b"*z


def table(s, mutate=False):
    e, x, y, z = s
    k = x+y+z
    bit = 0 if mutate else e
    d = x-y-bit
    for j in range(z+1):
        yield (j-z) % (k+3), ((e, d, k-d-z+j, z-j) if d >= 0 else
                             (1-e, k-z+j+d+1, z-j, -d-1))
    for j in range(x+1):
        d = j-y-bit
        r = max(d, -d-1)
        yield x+1-j, (1-e, z, r, k-z-r)
    for j in range(y+1):
        d = x-j-bit
        yield x+y+2-j, ((1-e, d, k-z-d, z) if d >= 0 else (e, k-z+d+1, z, -d-1))


def move(s, t):
    # Independently check the seven alternatives used by Lean.
    e, x, y, z = s
    f, a, b, c = t
    assert min(a, b, c) >= 0 and x+y+z == a+b+c
    return (s == t or
            f == e and a == x-y-e and c <= z or
            f == 1-e and c == y+e-x-1 and b <= z or
            f == 1-e and a == z and b+y+e <= x or
            f == 1-e and a == z and b <= y+e-1 <= x+b or
            f == 1-e and c == z and a <= x-e <= a+y or
            f == e and b == z and c+x+1-e <= y)


def check(s):
    a = word(*s)
    targets = {s}
    dead = 0
    cuts = set()
    for (i, t), (_, mutant) in zip(table(s), table(s, True), strict=True):
        assert literal(a[i:]+a[:i]) == word(*t), (s, i, t)
        cuts.add(i)
        targets.add(t)
        dead += t != mutant
    assert cuts == set(range(len(a)))
    return targets, dead


def family(k):
    for x in range((k+3)//4, k//3):
        for d in range(1, k//3-x):
            y = x+d+1
            for u in range(d+1, 2*d+1):
                for v in range(2*d-u+1):
                    yield (0, x, y, k-x-y), (1, u, v, k-u-v), (u-d) % 2


def parity(k):
    count = [0, 0]
    prev = None
    for s, t, odd in family(k):
        count[odd] += 1
        if prev != s:
            prev = s
            one = {s} | {r for _, r in table(s)}
            two = one | {b for a in one for _, b in table(a)}
            three = two | {b for a in two for _, b in table(a)}
        assert t not in two and (t in three) == bool(odd)
        _, x, y, z = s
        _, u, v, w = t
        p = (x+y-u)//2
        path = ([(1, p, x+y-p, z), (0, k-u, 0, u)] if odd else
                [(0, x+y-1, z, 1), (1, 1, 0, k-1), (1, 0, k-v, v)])
        for a, b in zip([s]+path, path+[t]):
            i = next(i for i, out in table(a) if out == b)
            text = word(*a)
            assert literal(text[i:]+text[:i]) == word(*b)
    j = k//3 - (k+3)//4
    assert count[0] == sum((j-d)*(d*d//4) for d in range(2, j))
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    n = cuts = pairs = killed = 0
    for k in range(21):
        states = [(e, x, y, k-x-y) for e in range(2)
                  for x in range(k+1) for y in range(k+1-x)]
        for s in states:
            found, bad = check(s)
            assert found == {t for t in states if move(s, t)}
            n += 1
            cuts += k+3
            pairs += len(states)
            killed += bad
    print("states, cuts, relation pairs, tie mutant differences", n, cuts, pairs, killed)
    assert (n, cuts, pairs, killed) == (3542, 63756, 1027180, 30932)
    rng = Random(22137)
    for _ in range(80):
        check((rng.randrange(2), *(rng.randrange(40) for _ in range(3))))
    for k in (36, 42, 48, 60, 72, 84, 96, 101):
        print(k, "distance four and three", *parity(k))
