"""Finite models for the Presburger argument. Python 3.10+, no dependencies."""
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transform import inverse, lyndon_factors
from verify import reference


def lyndon(s):
    return bool(s) and all(s < s[i:] for i in range(1, len(s)))


def intervals(w):
    candidates = [(i, j) for i in range(len(w)) for j in range(i+1, len(w)+1)
                  if lyndon(w[i:j])]
    return [(i, j) for i, j in candidates
            if not any(a <= i and j <= b and (a, b) != (i, j)
                       for a, b in candidates)]


def by_rank(w):
    factors = intervals(w)
    assert [w[a:b] for a, b in factors] == list(lyndon_factors(w))
    rows = {i: w[i:b] + w[a:i] for a, b in factors for i in range(a, b)}
    assert sorted(rows) == list(range(len(w)))
    result = [None] * len(w)
    for i, u in rows.items():
        rank = sum((v + u, j) < (u + v, i) for j, v in rows.items())
        assert result[rank] is None
        result[rank] = u[-1]
    return "".join(result)


def check():
    count = 0
    for n in range(10):
        for letters in product("abc", repeat=n):
            w = "".join(letters)
            assert by_rank(w) == reference(w), w
            count += 1
    print(count, "ternary words including the empty word")
    for x, y in product(range(1, 65), repeat=2):
        last = "b"*x + "a"*y
        psi = sorted(range(x+y), key=last.__getitem__)
        assert psi == [(i+x) % (x+y) for i in range(x+y)]
        recovered = inverse(last)
        assert reference(recovered) == last
        assert len(list(lyndon_factors(recovered))) == gcd(x, y)
        assert lyndon(recovered) == (gcd(x, y) == 1)
    print(64**2, "two-run inverse examples")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the examples")
    check()
