"""Independent longest-Lyndon-prefix descent checks. No transform imports."""
from collections import Counter, defaultdict
from itertools import product, combinations


def cuts(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def forward(w):
    # Compare periodic rows through twice the whole length.
    bound = 2*len(w)
    rows = []
    while w:
        for i in range(len(w), 0, -1):
            t = w[:i]
            if all(t < t[j:] for j in range(1, i)):
                break
        rows.extend(cuts(t))
        w = w[i:]
    rows.sort(key=lambda t: (t * (1 + bound//len(t)))[:bound])
    return "".join(t[-1] for t in rows)


def inverse(w):
    p = sorted(range(len(w)), key=w.__getitem__)
    seen, out = set(), []
    for j in range(len(w)):
        if j in seen:
            continue
        u = ""
        while j not in seen:
            seen.add(j)
            j = p[j]
            u += w[j]
        out.append(u)
    return "".join(out[::-1])


def edges(w, ops=(forward, inverse)):
    return (min(cuts(f(r))) for r in cuts(w) for f in ops)


def trial(w):
    one = set(edges(w))
    if min(one) < w:
        return 1
    if any(t < w for u in sorted(one) for t in edges(u)):
        return 2
    return 3  # at least


def shen():
    counts = Counter()
    for n in range(4, 14):
        for m in range(1, n-2):
            for t in product("bc", repeat=n-2-m):
                if "c" not in t:
                    continue
                x = "a"*m + "b" + "".join(t) + "b"
                counts[trial(x), min(x.count(c) for c in "abc") == 1] += 1
    print("Shen Table 3", counts, flush=True)
    assert counts == {(1, True): 2027, (1, False): 1220, (2, True): 174, (2, False): 596}


def tagged(w):
    q = len(w.lstrip("a"))
    out = defaultdict(set)
    out[w].add(1)
    for r in cuts(w):
        out[min(cuts(forward(r)))].add(1)
        d = r.index("a")
        out[min(cuts(inverse(r)))].add(q if d == 0 else d)
    return out


def earlier(z):
    for ids in combinations(range(len(z)), z.count("b")):
        t = "".join("b" if i in ids else "c" for i in range(len(z)))
        if t < z:
            yield t


def periods(z):
    residues = defaultdict(set)
    assert len(list(earlier(z))) == 47
    for m in range(14, 26):
        v = tagged("a"*m + z)
        for t in earlier(z):
            u = tagged("a"*m + t)
            for w in v.keys() & u.keys():
                for i in v[w]:
                    for j in u[w]:
                        if i == j:
                            d = i
                        elif {i, j} == {1, 2}:
                            d = 2
                        else:
                            assert {i, j} == {1, 12}
                            d = 1
                        residues[d].add(m % d)
    assert residues == {6: {4}, 8: set(range(5)), 9: {0, 3, 4, 7, 8}, 10: {0, 6, 8},
                        11: {2, 5, 6, 9}, 12: {0, 3, 5, 7}}
    fails = {i for i in range(3960) if all(i%d not in r for d, r in residues.items())}
    assert len(fails) == 182
    for p, r in [(2, 14), (3, 37), (5, 14), (11, 23)]:
        assert r in fails and r + 3960//p not in fails
    print("least eventual period 3960, failing residues", len(fails), flush=True)


def boundary():
    for m in (5, 17):
        x, y = ("a"*m + t for t in ("dbec", "dcbe"))
        common = ({x} | set(edges(x))) & ({y} | set(edges(y)))
        assert bool(common) == (m == 5)
    assert forward("aaadbecaa") == "aacaadeab"
    assert inverse("cbeaaaaad") == "aadeabaac"


def close(seed, radius, op):
    level = set(seed)
    for _ in range(radius):
        level |= {v for x in level for v in edges(x, (op,))}
    return level


def several_targets():
    for x, k, s in [("aaaaaaabbbbbcccb", 2, 3), ("aaabbbbcdddc", 2, 3),
                    ("aaabbbbbcccddddddc", 3, 6)]:
        prefix, run, end = x[:-s-1], x[-2], x[-1]
        assert prefix + end + run*s == "".join(sorted(x))
        assert x == prefix + run*s + end
        targets = {prefix + run*i + end + run*(s-i) for i in range(s)}
        left, right = close([x], k, forward), close(targets, k, inverse)
        assert not left & right
        assert any(t in right for w in sorted(left) for t in edges(w, (forward,)))
        print(x, "closed", len(left), len(right), "exact forward", 2*k+1, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    z = "bbbcbccccbcb"
    x = "a"*14 + z
    a = set(edges(x))
    b = {v for u in a for v in edges(u)}
    assert (len(a), len(b), min(a), min(b), min((a | b)-{x})) == (
        52, 2629, "a"*14+"bbccbccccbbb", x, "a"*14+"bbbccbbcbccc")
    for step in ("bcbcbcbcbccb", "bccccccbbbbb", "bbbbbccccccb"):
        x = forward(x[14:] + x[:14])
        assert x == "a"*14 + step
    print("exact levels", len(a), len(b), flush=True)
    boundary()
    periods(z)
    several_targets()
    shen()
