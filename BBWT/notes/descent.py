"""Reproduce the 26-letter obstruction using only Python's standard library."""
from itertools import product

X = "a" * 14 + "bbbcbccccbcb"


def rotations(w):
    for i in range(len(w)):
        yield w[i:] + w[:i]


def forward(w):
    # Repeatedly split off the least suffix, the last Lyndon factor.
    # Compare periodic rows u and v after |u|*|v| symbols, an entire
    # common period. We can instead compare uv with vu as below.
    from functools import cmp_to_key
    rows = []
    while w:
        f = min(w[i:] for i in range(len(w)))
        rows.extend(rotations(f))
        w = w[:-len(f)]

    def compare(u, v):
        return (u + v > v + u) - (u + v < v + u)

    rows.sort(key=cmp_to_key(compare))
    return "".join(row[-1] for row in rows)


def inverse(last):
    # The output is always checked by applying forward.
    psi = sorted(range(len(last)), key=last.__getitem__)
    seen, cycles = set(), []
    for i in range(len(last)):
        if i not in seen:
            j, letters = i, []
            while j not in seen:
                seen.add(j)
                j = psi[j]
                letters.append(last[j])
            assert j == i
            cycles.append("".join(letters))
    w = "".join(reversed(cycles))
    assert forward(w) == last
    return w


def apply(w, op):
    if op == "B":
        return forward(w)
    if op == "I":
        return inverse(w)
    return w[-op:] + w[:-op]


def neighbors(w):
    for cut, op in product(rotations(w), ("B", "I")):
        yield min(rotations(apply(cut, op)))


def check():
    assert X == min(rotations(X)) and X != "".join(sorted(X))
    assert X == "a"*14 + "b"*3 + "c" + "bccccbc" + "b"
    first = set(neighbors(X))
    second = {z for y in first for z in neighbors(y)}
    assert len(first) == 52 and len(second) == 2629
    assert min(first) > X and min(second) == X
    print("Distinct rotation classes at exact costs 1 and 2", len(first), len(second))
    print("Least other class within two transforms", min((first | second) - {X}))
    w = X
    print("Start", w)
    for op in (12, "B") * 3:
        w = apply(w, op)
        print(op, w)
    assert w == "a"*14 + "bbbbbccccccb" and w < X


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the exhaustive check")
    check()
