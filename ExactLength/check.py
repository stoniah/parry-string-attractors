"""Literal absence, independent extension tests and clipped range traversal."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.index import LengthIndex, _Ranges
from Transversals.basis_check import words


def literal(w):
    result = {}
    factors = {w[i:j] for i in range(len(w)+1) for j in range(i, len(w)+1)}
    for t in factors:
        if len(t) < 2:
            continue
        if any(c != t[0] and (c,)+t[1:-1] in factors for c in set(w)) and any(
                c != t[-1] and t[1:-1]+(c,) in factors for c in set(w)):
            result.setdefault((len(t), False), set()).add(t)
    for p in factors:
        if p:
            for c in set(w):
                t = p+(c,)
                if t not in factors and t[1:] in factors:
                    result.setdefault((len(t), True), set()).add(t)
    return result


def check(w):
    expected = literal(w)
    for reverse in [False, True]:
        idx = LengthIndex(w, reverse)
        assert set(idx.table) == set(expected), (w, idx.table, expected)
        for length in range(2, len(w)+3):
            for absent in (False, True):
                got = [(a,)+w[i:j]+(b,) for a, i, j, b in idx.report(length, absent=absent)]
                assert len(got) == len(set(got))
                assert set(got) == expected.get((length, absent), set()), (w, length, absent, got)


def main(extended):
    rng = Random(9574)
    cases = 0
    for length in range(1, 7):
        for v in product(range(3), repeat=length):
            r = _Ranges(v)
            for i in range(length):
                for j in range(i+1, length+1):
                    for threshold in (-1, 0, 1, 2):
                        assert sorted(r.report(i, j, threshold)) == [
                            a for a in range(i, j) if v[a] <= threshold]
                        cases += 1
    for _ in range(2000):
        v = [rng.randrange(80) for _ in range(rng.randrange(1, 300))]
        i = rng.randrange(len(v))
        j = rng.randrange(i+1, len(v)+1)
        t = rng.randrange(80)
        assert sorted(_Ranges(v).report(i, j, t)) == [k for k in range(i, j) if v[k] <= t]
    print(cases, 'small ranges and 2000 random ranges passed', flush=True)
    total = 0
    for n in range(11 if extended else 8):
        for w in words(n):
            check(w)
            total += 1
    print(total, 'words, both orientations and both reporting modes passed', flush=True)
    for _ in range(200 if extended else 20):
        w = tuple(rng.randrange(4) for _ in range(rng.randrange(8, 28)))
        check(w)
    for k in range(2, 14):
        check(sum(((a, 0, 0, 0, 0, a, 0) for a in range(1, k)), ()))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
