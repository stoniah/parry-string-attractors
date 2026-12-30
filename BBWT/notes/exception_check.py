"""Independent tests of the mixed-radix BBWT formulas."""
from argparse import ArgumentParser
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exception_code import encode, decode, _pack, _unpack
from transform import inverse
from verify import reference


def expand(order, gaps, low):
    p = chr(97+low)
    return ''.join(p*g+chr(97+x+(x >= low)) for x, g in zip(order, gaps))+p*gaps[-1]


def check(order, gaps, low):
    w = expand(order, gaps, low)
    for f, g, direct in ((encode, decode, reference), (decode, encode, inverse)):
        o, counts = f(order, gaps, low)
        assert sum(counts) == sum(gaps)
        assert expand(o, counts, low) == direct(w), (f, order, gaps, low, w, o, counts)
        assert g(o, counts, low) == (order, gaps)


def codes(limit):
    count = 0
    for m in range(1, limit+1):
        for perm in permutations(range(m)):
            lengths = [m-1-perm.index(x) for x in range(m)]
            order, gaps = _pack(lengths)
            assert tuple(order) == perm
            assert _unpack(gaps) == (order, lengths)
            major = sum(i for i in range(1, m) if perm[i-1] > perm[i])
            assert sum(v % i for i, v in enumerate(gaps, 1)) == major
            count += 1
    print('permutation codes', count, flush=True)


def main(extended):
    rng = Random(2317)
    codes(8 if extended else 6)
    count = 0
    for q in range(6 if extended else 5):
        limit = (3 if q < 5 else 2) if extended else 2
        for g in product(range(limit), repeat=q+1):
            for xs in permutations(range(q)):
                for low in range(q+1):
                    check(xs, g, low)
                    count += 1
    print('exhaustive words', count, flush=True)
    for _ in range(5000 if extended else 150):
        q = rng.randrange(1, 15)
        check(tuple(rng.sample(range(q), q)), tuple(rng.randrange(9) for _ in range(q+1)),
              rng.randrange(q+1))
    for q in ((16, 512, 20000) if extended else (16, 512)):
        xs = tuple(rng.sample(range(q), q))
        gaps = tuple(rng.getrandbits(110) for _ in range(q+1))
        for low in (0, 1, q//2, q-1, q):
            for f, g in ((encode, decode), (decode, encode)):
                assert g(*f(xs, gaps, low), low) == (xs, gaps)
        print('large gaps', q, sum(gaps), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
