"""Replay the bounded routes with the independent labeled-edge oracle."""
from collections import Counter
from itertools import product
from random import Random
from exposure import B, I, J, S, marked, exposed, slots


def route(z):
    """High minimum b, marker a, maximum d. Stop at exposure. Return None outside covered cases."""
    if exposed(z):
        return []
    v, d = z[1:-1], max(z)
    if v.startswith("b"):
        return ["I2"]
    if v.endswith("b"):
        return ["-J", "I2"]
    def bracket(i):
        first = ["B" + str(i)]
        return first if exposed(S(B(marked(z, i)))) else first + ["-J", "I2"]

    if set(z) == {"b", d}:
        return bracket(len(z))
    if d * z.count(d) not in z:
        return None
    if B(z)[-1] > "b":
        return ["B0"]
    if v[0] != d:
        return ["-J", "-J", "I2"]
    end = z.rindex(d) + 2
    if z[end-1] == "b":
        return bracket(end)
    if v.count(d) == 1:
        return ["J", "B0"]
    if B("b" + B(v) + "b")[-1] > "b":
        return ["-J", "B0"]
    return ["-J", "-J", "-J", "I2"]


def check(z):
    path = route(z)
    cap = 3 if len(set(z)) == 2 or z.count(max(z)) == 1 else 4
    assert path is not None and len(path) <= cap
    origin = z
    for label in path:
        assert not exposed(z), (origin, path, z)
        if label == "J":
            target = J(z)
        elif label == "-J":
            target = "b" + B(z[1:-1]) + "b"
            assert J(target) == z
        else:
            w = marked(z, int(label[1:]))
            assert S(w) == z
            x = I(w) if label.startswith("I") else B(w)
            assert I(x) == w if label.startswith("B") else B(x) == w
            target = S(x)
        assert sorted(z) == sorted(target)
        assert next(y for k, y in slots(z) if k == label) == target
        z = target
    assert exposed(z), (origin, path, z)
    return len(path)


if __name__ == "__main__":
    counts = Counter()
    for alphabet, limit in [("bc", 13), ("bcd", 10), ("bcde", 9)]:
        for i in range(1, limit - 1):
            for x in product(alphabet, repeat=i):
                z = "b" + "".join(x) + "b"
                if max(z) != "b" and route(z) is not None:
                    counts[check(z)] += 1
    print("short witnesses", counts)
    rng = Random(41077)
    for _ in range(250):
        alphabet = "bcdefghijklmnop"[:rng.randrange(1,16)]
        interior = "".join(rng.choices(alphabet, k=rng.randrange(0,60)))
        pos = rng.randrange(len(interior)+1)
        check("b"+interior[:pos]+"z"*rng.randrange(1,14)+interior[pos:]+"b")
    print("250 longer single-run checks")

    # Finite observation only, no extrapolation to all equal gap lengths.
    for q in range(5, 61):
        z = "bbcbd" + "b"*q + "d" + "b"*q
        hits = [label for label, y in slots(z) if exposed(y)]
        assert hits == (["I2", "I3"] if q % 3 == 1 else ["I2"]), (q, hits)
    print("equal gaps 5..60")
