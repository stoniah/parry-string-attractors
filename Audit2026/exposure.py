"""Independent finite oracle for Zheng's auxiliary graph (Zenodo 25117531, pp. 3-10).

Run with Python 3.11+ and assertions enabled. Inputs use b as minimum and
a as marker. No project imports. Use --thin 13 to reproduce the additional
search for at most two exposing slots through length 13. All transforms rebuild their rows or cycles.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import product
from random import Random
from string import ascii_lowercase

P = "a"
LOW = "b"


def lyndon_factors(w):
    # Longest Lyndon prefix, found by its defining proper-suffix test.
    while w:
        for j in range(len(w), 0, -1):
            t = w[:j]
            if all(t < t[i:] for i in range(1, j)):
                yield t
                w = w[j:]
                break


@lru_cache(maxsize=32768)
def B(w):
    # A mismatch between primitive periods r and s occurs before r+s
    # by Fine-Wilf. Take a common comparison length twice the whole input.
    n = 2 * len(w)
    rows = []
    for t in lyndon_factors(w):
        for j in range(len(t)):
            u = t[j:] + t[:j]
            rows.append(((u * (n // len(u) + 1))[:n], u[-1]))
    rows.sort()
    return "".join(last for _, last in rows)


def inverse_factors(w):
    # Stable sorting yields inverse LF, so each cycle reads left to right.
    psi = sorted(range(len(w)), key=w.__getitem__)
    seen = set()
    for i in range(len(w)):
        if i not in seen:
            j = i
            pieces = []
            while j not in seen:
                seen.add(j)
                j = psi[j]
                pieces.append(w[j])
            assert j == i
            yield "".join(pieces)


@lru_cache(maxsize=32768)
def I(w):
    return "".join(reversed(list(inverse_factors(w))))


def R(w):
    return w[-1:] + w[:-1]


def J(z):
    first, *rest = inverse_factors(R(z))
    return first + "".join(reversed(rest))


def S(w):
    d, c = I(R(w)).split(P)
    return c + d


def marked(z, j):
    u = B(z[j:] + P + z[:j])
    return u[1:] + u[:1]


def exposed(z):
    return z[0] != LOW or z[-1] != LOW


def slots(z):
    """Yield every slot at a nonexposed vertex, with repeated targets."""
    assert not exposed(z)
    v = z[1:-1]
    yield "J", LOW + I(v) + LOW
    yield "-J", LOW + B(v) + LOW
    for j in range(len(z) + 1):
        w = marked(z, j)
        yield f"I{j}", S(I(w))
        yield f"B{j}", S(B(w))


def full_graph(words):
    """Undirected incidence from all directed generators, including exposed tails.

    Independently insert the marker in every position of each word. No
    cut-to-marked-word map or reverse-edge formula is used in this traversal.
    A directed loop gives two incidences, as it does in the slot model.
    """
    g = defaultdict(Counter)
    count = Counter()
    witnesses = set()

    def arc(x, y, kind):
        assert sorted(x) == sorted(y)
        g[x][y] += 1
        g[y][x] += 1
        count[kind] += 1
        if x == y:
            count["loop_arcs"] += 1

    for z in words:
        assert B(I(z)) == I(B(z)) == z
        assert exposed(z) == exposed(J(z))
        arc(z, J(z), "J_arcs")
        for i in range(len(z) + 1):
            w = z[:i] + P + z[i:]
            assert B(I(w)) == I(B(w)) == w
            x = S(w)
            d, c = I(R(w)).split(P)
            assert x == c + d and marked(x, len(c)) == w
            assert (x, len(c)) not in witnesses
            witnesses.add((x, len(c)))
            arc(x, S(I(w)), "marked_arcs")
    assert set(g) == set(words)
    assert len(witnesses) == sum(len(z) + 1 for z in words)
    assert sum(c.total() for c in g.values()) == 2 * (len(words) + len(witnesses))
    assert all(g[y][x] == n for x, row in g.items() for y, n in row.items())
    return g, count


def distances(g):
    dist = {z: 0 for z in g if exposed(z)}
    queue = deque(dist)
    while queue:
        z = queue.popleft()
        for y in g[z]:
            if y not in dist:
                dist[y] = dist[z] + 1
                queue.append(y)
    assert len(dist) == len(g)
    return dist


def local_check(z):
    row = list(slots(z))
    assert len(row) == 2 * len(z) + 4
    assert row[0][1] == J(z) and J(row[1][1]) == z
    assert not any(exposed(v) for _, v in row[:2])
    cuts = [marked(z, j) for j in range(len(z) + 1)]
    assert len(set(cuts)) == len(cuts)
    h = len(z) - z.count(LOW)
    pairs = sum(a > LOW and b > LOW for a, b in zip(z, z[1:]))
    assert sum(w[-1] > LOW for w in cuts) == h
    assert sum(w[0] > LOW for w in cuts) == h - pairs
    for j, w in enumerate(cuts):
        assert S(w) == z and B(I(w)) == I(B(w)) == w
        if not pairs and w[-1] > LOW:
            assert w[-h-1:-1] == LOW * h
        assert row[2*j + 2][1] == S(I(w)) and row[2*j + 3][1] == S(B(w))
    if z.startswith("bb"):
        assert exposed(row[6][1])
    return row


def mutation_guards(z, row, expected, detected):
    # Compare complete target multisets. Some faulty variants preserve degree.
    def check(name, mutant):
        if name not in detected and Counter(mutant) != expected:
            detected[name] = z

    check("drop_loops", (v for _, v in row if v != z))
    check("deduplicate", set(v for _, v in row))
    check("replace_B_by_I", (v for _, v in row[:2] + row[2::2] * 2))
    check("replace_full_by_empty", (v for _, v in row[:-2] + row[2:4]))
    if "rotate_right_in_cut" not in detected:
        bad = [v for _, v in row[:2]]
        for j in range(len(z) + 1):
            w = R(B(z[j:] + P + z[:j]))
            bad.extend((S(I(w)), S(B(w))))
        check("rotate_right_in_cut", bad)


def find_sparse(limit, thin):
    """Stop once the third exposing slot is seen, replay sparse rows in full."""
    for n in range(limit + 1, thin + 1):
        totals = Counter()
        for interior in product("bcd", repeat=n-2):
            z = LOW + "".join(interior) + LOW
            if z.count(LOW) == n:
                continue
            hits = []
            for label, y in slots(z):
                if exposed(y):
                    hits.append((label, y))
                    if len(hits) == 3:
                        break
            totals[len(hits)] += 1
            if len(hits) <= 2:
                assert [(a, v) for a, v in local_check(z) if exposed(v)] == hits
                print("sparse", z, hits, flush=True)
        assert totals.total() == 3**(n-2) - 1
        print("length", n, "hits 0,1,2,>=3", [totals[i] for i in range(4)], flush=True)


def run(limit=8, samples=300, seed=25117531, thin=0):
    assert limit >= 8
    rng = Random(seed)
    detected = {}
    totals = Counter()
    baseline = Counter()
    hist = Counter()
    diam = Counter()
    minima = {}
    one = []
    failures = []

    def record(z, row, group):
        hits = [label for label, y in row if exposed(y)]
        hist[group, len(hits)] += 1
        key = (len(hits), len(z), z, hits)
        minima[group] = min(minima.get(group, key), key)
        if not hits:
            failures.append(z)
        elif len(hits) == 1 and len(one) < 6:
            one.append((z, hits[0]))

    for n in range(2, limit + 1):
        words = ["".join(w) for w in product("bcd", repeat=n)
                 if LOW in w and w.count(LOW) < n]
        g, count = full_graph(words)
        dist = distances(g)
        diam.update(dist.values())
        count["vertices"] = len(words)
        for z in words:
            if exposed(z):
                continue
            row = local_check(z)
            assert Counter(y for _, y in row) == g[z], z
            assert (dist[z] == 1) == any(exposed(v) for _, v in row)
            mutation_guards(z, row, g[z], detected)
            count["nonexposed"] += 1
            count["marked_slots"] += len(row) - 2
            record(z, row, "exhaustive")
        if n <= 8:
            baseline.update(count)
        totals.update(count)
    assert [baseline[x] for x in ("vertices", "marked_arcs", "nonexposed",
                                   "marked_slots")] == [9322, 79512, 1086, 18504]
    assert len(detected) == 5
    print("exhaustive 2..", limit, dict(totals), "distances", dict(diam), flush=True)
    print("mutant witnesses", detected, flush=True)
    for z, expected in {
        "bcbbbddbb": [("I0", "bbbbcbbdd"), ("B5", "cbbdbbdbb")],
        "bbdbbbccbb": [("I2", "dbbbcbbbbc"), ("B5", "dcbbbbbcbb")],
        "bbcbdbbbbbdbb": [("I2", "dbdbbcbbbbbbb")],
    }.items():
        hits = [(a, v) for a, v in local_check(z) if exposed(v)]
        assert hits == expected, (z, hits)
        print("regression", z, hits)
    max_symbols = 0
    for trial in range(samples):
        n = rng.randint(9, 32)
        sigma = rng.randint(2, min(n-1, 16))
        alphabet = ascii_lowercase[1:sigma+1]
        interior = list(alphabet[1:])
        interior += rng.choices(alphabet + LOW * (sigma if trial % 2 else 0),
                                k=n-2-len(interior))
        rng.shuffle(interior)
        z = LOW + "".join(interior) + LOW
        assert len(z) == n and len(set(z)) == sigma
        max_symbols = max(max_symbols, sigma)
        row = local_check(z)
        record(z, row, "random")
        # A strictly increasing renaming commutes with every labeled edge.
        if trial % 10 == 0:
            rename = str.maketrans(alphabet[1:], ascii_lowercase[-(sigma-1):])
            assert list(slots(z.translate(rename))) == [
                (label, y.translate(rename)) for label, y in row]
    print("random", samples, "seed", seed, "largest realized alphabet", max_symbols)
    print("minimum exposing slots", minima, "single witnesses", one)
    print("zero-hit vertices", len(failures), sorted(failures, key=lambda z: (len(z), z))[:5])
    find_sparse(limit, thin)
    for group in minima:
        print(group, "slot histogram", sorted((k, v) for (a, k), v in hist.items() if a == group))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so validation assertions stay enabled.")
    args = argparse.ArgumentParser()
    args.add_argument("--limit", type=int, default=8)
    args.add_argument("--samples", type=int, default=300)
    args.add_argument("--seed", type=int, default=25117531)
    args.add_argument("--thin", type=int, default=0,
                      help="extend only the sparse-slot search from limit+1 through this length")
    run(**vars(args.parse_args()))
