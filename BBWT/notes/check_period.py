"""Predict every cut at a larger m from the low-gap formulas in descent.md."""
from itertools import product
from random import Random
from descent import forward, inverse
from period import Z


def grow(word, extra, threshold):
    # Add extra copies to each run of length at least threshold.
    # An inverse ending in a high letter has no run across the boundary.
    assert word[-1] != "a"
    out = ""
    size = 0
    for ch in word:
        if ch == "a":
            size += 1
        else:
            out += "a" * (size + (extra if size >= threshold else 0)) + ch
            size = 0
    return out


def check(z, m):
    q = len(z)
    assert m >= q + 2 and "a" not in z
    run = "a"*m
    for d in range(1, q):
        c, tail = z[:-d], z[-d:]
        # Predict type D by adding the same amount to each positive gap.
        small = q + (m-q) % d
        base = inverse(tail + "a"*small + c)
        up = grow(base, (m-small)//d, 1)
        assert up == inverse(tail + run + c), (z, m, d)
        # Type F for a cut among the high letters.
        old = forward(tail + "a" + c)
        assert old[0] == c[-1] and old.count("a") == 1
        assert forward(tail + run + c) == old[0] + run[1:] + old[1:]
    old = forward("a" + z)
    assert old[0] == z[-1] and old.count("a") == 1
    for r in range(m+1):
        # Type F for a cut in the a-run.
        l = m-r
        expected = ("a"*l + old[0] + "a"*(r-1) + old[1:]) if r else run + forward(z)
        assert expected == forward("a"*r + z + "a"*l)
        # Type Q adds h before each high letter, including gaps of size 0.
        h, s = divmod(r, q)
        base = inverse(z + "a"*s)
        assert "aa" not in base
        assert inverse("a"*l + z + "a"*r) == grow(base, h, 0) + "a"*l
    return 2*(m+q)


def main():
    rng = Random(31)
    tests = [(Z, m) for m in (14, 23, 37, 47, 69, 95, 109)]
    for q in range(4, 8):
        for suffix in product("bc", repeat=q):
            tests.append(("".join(suffix), rng.randrange(q+2, 4*q+1)))
    for _ in range(300):
        q = rng.randrange(4, 18)
        tests.append(("".join(rng.choices("bcdef", k=q)), rng.randrange(q+2, 4*q+1)))
    print(len(tests), "words,", sum(check(z, m) for z, m in tests), "directed cut checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to test the gap predictions")
    main()
