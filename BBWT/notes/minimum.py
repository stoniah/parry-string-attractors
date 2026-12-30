"""Reach the clustered classes in <=3 inverse calls when p is least.

Represent a circle by the order starting at a and four bits for positive gaps
after the letters. The representative values 0..9 suffice by extreme.md.
"""
from collections import defaultdict
from itertools import permutations, product

from exception_code import decode


def state(order, gaps):
    i = order.index(0)
    return order[i:] + order[:i], tuple(x > 0 for x in gaps[i:] + gaps[:i])


def choices(order, gaps):
    for j in range(4):
        word = order[j+1:] + order[:j+1]
        for t in range(min(gaps[j], 3) + 1):
            linear = (gaps[j]-t, *gaps[j+1:], *gaps[:j], t)
            letters, g = decode(word, linear, 0)
            yield state(letters, g[1:4] + (g[0]+g[-1],))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    families = defaultdict(set)
    good = set()
    count = 0
    for tail in permutations((1, 2, 3)):
        order = (0,) + tail
        for g in product(range(10), repeat=4):
            u = state(order, g)
            if sum(u[1]) <= 1:
                good.add(u)
                continue
            options = list(choices(order, g))
            count += len(options)
            families[u].add(frozenset(options))
    print("cuts", count, "families", sum(map(len, families.values())))
    assert count == 814536 and len(good) == 30
    for expected in [12, 24, 30]:
        # All representatives must have a successful cut. It can vary.
        new = {u for u, f in families.items()
               if all(options & good for options in f)} - good
        print("new states", len(new))
        assert len(new) == expected
        good |= new
    assert len(good) == 96


if __name__ == "__main__":
    main()
