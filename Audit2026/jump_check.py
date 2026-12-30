"""Independent checks for descending suffix jumps. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import log
from pathlib import Path
from random import Random
import sys


@lru_cache(maxsize=30000)
def oracle(w):
    # Repeated least nonempty suffix and literal periodic rotations.
    rows = []
    n = len(w)
    while w:
        f = min(w[j:] for j in range(len(w)))
        for j in range(len(f)):
            x = f[j:]+f[:j]
            rows.append(((x*(n//len(f)+1))[:n], x[-1]))
        w = w[:-len(f)]
    return ''.join(v for _, v in sorted(rows))


def run_count(w):
    return sum(x == 'a' and w[j-1] != 'a' for j, x in enumerate(w))


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "BBWT"))
import jumps
import linear

stats = Counter()


def replay(w, moves):
    for op in moves:
        if isinstance(op, int):
            q = -op % len(w)
            w = w[q:]+w[:q]
        elif op == "B":
            w = oracle(w)
        else:
            assert op == "I"
            old, w = w, jumps.invert_at_last(w)[0]
            assert oracle(w) == old
    return w


def audit(w, old=False):
    goal = ''.join(sorted(w))
    assert jumps.column(w) == oracle(w)
    t = paid = 0
    z = w
    for moves, new, size in jumps.steps(w):
        assert replay(z, moves) == new and new[0] == goal[0]
        if len(moves) > 1:
            paid += 1
            r = len(w)-t
            x = goal[r-1]
            m = sum(c < x for c in w)
            assert m > 0 and goal[r-1] > goal[0]
            assert (size-t)*m >= r-m
            assert goal[len(w)-size:r] == x*(size-t)
            assert new.endswith(goal[len(w)-size:])
            stats["rounds"] += 1
            stats["batch"] += size-t > 1
        z, t = new, size
    assert z == goal
    assert paid <= jumps.bound(w)
    if w:
        assert jumps.bound(w) <= len(w)-w.count(min(w))
    if old:
        assert replay(w, linear.sort_path(w)) == goal
    stats["words"] += 1


def main():
    for alphabet, limit in [('ab', 11), ('abc', 7), ('abcd', 5)]:
        for n in range(limit+1):
            for parts in product(alphabet, repeat=n):
                w = ''.join(parts)
                audit(w, True)
                if alphabet == 'ab':
                    assert run_count(oracle(w)) <= 2*run_count(w)
    rng = Random(213705)
    for _ in range(125):
        alphabet = rng.choice(['ab', 'abc', 'abcde', 'abcdefghi'])
        letters = alphabet+rng.choice(alphabet)*rng.randrange(20)
        w = ''.join(rng.choices(letters,k=rng.randrange(2,80)))
        audit(w)
        y = ''.join(rng.sample(w,len(w)))
        path = jumps.between(w,y)
        assert replay(w,path) == y
        assert sum(isinstance(m, str) for m in path) <= 4*jumps.bound(w)
        assert jumps.sort_path(w) == jumps.sort_path(''.join(chr(ord(c)*7) for c in w))
        stats["pairs"] += 1
    # Mutations. A short occurrence need not be the one through row n.
    u = 'abaaabbb'
    assert oracle(u) == 'babababa' and run_count(oracle(u)) > run_count(u)+1
    y, i = jumps.invert_at_last('b'*5+'a'+'b'*8+'a')
    assert y.index("ab")+1 != i
    assert not y[y.index("ab")+1:].startswith("b"*7) and y[i:].startswith("b"*7)
    assert 'abc' not in jumps.invert_at_last('cba')[0]
    # The unique-a family stays unsorted for logarithmically many phases.
    for m in range(2,10):
        r = m**4
        w = "a"+"c"*r+"b"*(m-1)
        assert jumps.column(w[1:]+w[:1]) == ''.join(sorted(w))
        d, rounds = m**3, 0
        floor_rounds = 0
        test = d
        while test:
            test = test*(m-1)//m
            floor_rounds += 1
        for moves, new, t in jumps.steps(w):
            rounds += 1
            if d > 0:
                assert new[0] == "a"
                z = new[1:len(new)-t]
                assert "b" in z and z.startswith("c"*((m-1)*d))
                d = (m-1)*d//m
                stats["tight prefix"] += 1
        assert rounds >= floor_rounds and rounds > int(m*log(r/m)/4)
        assert new == ''.join(sorted(w)) and rounds <= jumps.bound(w)
    print("multiplicity jumps", dict(stats))


if __name__ == "__main__":
    main()
