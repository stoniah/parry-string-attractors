"""Audit the two-step obstruction by meeting closed one-step neighborhoods."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from math import lcm
from descent import X, rotations, forward, inverse

Z = X.lstrip("a")
Q = len(Z)


def targets(z):
    for ids in combinations(range(len(z)), z.count("b")):
        t = "".join("b" if i in ids else "c" for i in range(len(z)))
        if t < z:
            yield t


def ball(z, m):
    # Tag a flexible template with 1, a fixed d-chain cut with d, and
    # every inverse cut inside or at the ends of the a-run with q.
    w, q = "a"*m + z, len(z)
    yield w, 1
    for i, cut in enumerate(rotations(w)):
        yield min(rotations(forward(cut))), 1
        yield min(rotations(inverse(cut))), q if i <= m else m+q-i


def successful_moduli(z, m):
    chosen = defaultdict(set)
    for v, d in ball(z, m):
        chosen[v].add(d)
    success = set()
    q = len(z)
    for t in targets(z):
        for v, e in ball(t, m):
            for d in chosen.get(v, ()):
                a, b = sorted((d, e))
                if a == b:
                    success.add(a)
                elif (a, b) == (1, 2):
                    success.add(2)
                elif (a, b) == (1, q):
                    success.add(1)
                else:
                    raise AssertionError((z, m, t, v, d, e))
    return success


def direct(m):
    """Second test by direct path enumeration, ignoring gap types and periods."""
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from transform import inverse as inv, bbwt, rotate

    prefix = "a"*m
    initial = prefix + Z

    def smaller(w):
        # With exactly m copies of a there can be at most one start of a^m.
        i = (w+w).find(prefix)
        return i >= 0 and w[i:]+w[:i] < initial

    # Try productive rotations first. Both loops include every cut.
    n = len(initial)
    for i in (2, 1, 0, n-1, *range(3, n-1)):
        for f, g in ((inv, bbwt), (bbwt, inv)):
            w = f(rotate(initial, i))
            if smaller(w):
                return True
            for second in (g, f):
                if any(smaller(second(v)) for v in rotations(w)):
                    return True
    return False


def check(limit):
    q = len(Z)
    assert q == 12
    print("Earlier targets", len(list(targets(Z))))
    by_d = defaultdict(set)
    samples = {}
    for m in range(q+2, 2*q+2):
        mods = successful_moduli(Z, m)
        samples[m] = mods
        for d in mods:
            by_d[d].add(m % d)
    for m, mods in samples.items():
        assert mods == {d for d, residues in by_d.items() if m%d in residues}
    print("Successful residues", {d: sorted(by_d[d]) for d in sorted(by_d)})
    assert dict(by_d) == {
        6: {4}, 8: {0, 1, 2, 3, 4}, 9: {0, 3, 4, 7, 8},
        10: {0, 6, 8}, 11: {2, 5, 6, 9}, 12: {0, 3, 5, 7},
    }
    period = lcm(*by_d)
    fail = [m for m in range(period) if all(m%d not in s for d,s in by_d.items())]
    print("Period", period, "failures", len(fail), "first residues", fail[:25])
    print("First failures", [m for m in range(q+2, 151) if m%period in fail])
    assert period == 3960 and len(fail) == 182 and 14 in fail
    for m in range(q+2, limit+1):
        assert direct(m) == (m%period not in fail), m
    if limit >= q+2:
        print("Independent path checks passed for m =", q+2, "through", limit)
    assert forward(forward(forward(Z))) == "bbbbbccccccb" < Z


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the overlap check")
    parser = ArgumentParser()
    parser.add_argument("--direct", type=int, default=0, metavar="MAX_M")
    check(parser.parse_args().direct)
