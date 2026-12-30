"""Exploratory count of minimum triples for one family. No proof of the fit."""
from argparse import ArgumentParser
from itertools import combinations
from factors import SEEDS, bit, minimum, requirements, signatures


def triple_count(w):
    # A hit on a smaller support implies a hit on any superset.
    masks = []
    for r in sorted(requirements(w, 0, 0), key=int.bit_count):
        if not any((t & r) == t for t in masks):
            masks.append(r)
    count = 0
    for i in range(len(w)-2):
        bad = [r for r in masks if not (r >> i) & 1]
        for j in range(i+1, len(w)-1):
            t = (1 << len(w)) - (2 << j)
            for r in bad:
                if not (r >> j) & 1:
                    t &= r
                    if t == 0:
                        break
            count += t.bit_count()
    return count, len(masks)


def experiment(k):
    h = 2**k
    start, n = 46*h+2, 20*h-3
    w = ''.join(str(bit(i)) for i in range(start, start+n))
    assert w[2*h-2:2*h-1+16*h:h] == ''.join(str(int(c) ^ (k % 2)) for c in SEEDS[0])
    assert minimum(start, n) == 3
    count, constraints = triple_count(w)
    if k <= 3:
        pos, full = signatures(w, 0, 0)
        assert count == sum((a | b | c) == full for a, b, c in combinations(pos, 3))
    predicted = h*(6*k*k+36*k+44)+2
    print(k, n, constraints, count, predicted, flush=True)
    assert count == predicted, 'conjecture failed'


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--max-k', type=int, default=6)
    args = parser.parse_args()
    print('k length minimal_supports triples conjecture')
    for k in range(args.max_k+1):
        experiment(k)
