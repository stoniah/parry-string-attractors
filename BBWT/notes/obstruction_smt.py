"""Recheck the infinite four-call lower bound without isl or three.py."""
from itertools import permutations, product
from pathlib import Path
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import reference


def rotate(seq, i):
    return seq[i:] + seq[:i]


def evaluate(order, lengths):
    w = 'b'*lengths[0] + ''.join(c+'b'*t for c, t in zip(order, lengths[1:]))
    v = reference(w)
    v = rotate(v, v.index('a'))
    pos = [i for i, c in enumerate(v) if c != 'b'] + [len(v)]
    assert len(pos) == 4
    return int(v[pos[1]] == 'd'), [j-i-1 for i, j in zip(pos, pos[1:])]


def cells():
    # Order tag 0 means acd, tag 1 means adc. Gap triples start at a.
    for order in permutations('acd'):
        offset = order.index('a')
        src_tag = int(rotate(order, offset)[1] == 'd')
        for q in product(range(5), repeat=4):
            if max(q) == 0 or set(q) | {0} != set(range(max(q)+1)):
                continue
            dst_tag, base = evaluate(order, q)
            slopes = []
            for j in range(1, max(q)+1):
                tag, image = evaluate(order, [i + int(i >= j) for i in q])
                assert tag == dst_tag
                slopes.append([v-b for v, b in zip(image, base)])
            yield src_tag, dst_tag, q, offset, base, slopes


def step(rules, v, w, t):
    # The spacing parameters are fresh for each step. Only the active
    # disjunct constrains them beyond nonnegativity.
    h = z3.IntVector('h'+str(t), 4)
    choices = [z3.And([a == b for a, b in zip(v, w)])]
    for src, dst, q, offset, base, slopes in rules:
        g = [x + sum(h[:x]) for x in q]
        before = rotate([g[1], g[2], g[3]+g[0]], offset)
        after = [base[j] + sum(h[i]*s[j] for i, s in enumerate(slopes) if s[j])
                 for j in range(3)]
        choices.append(z3.And(v[0] == src, w[0] == dst,
                              *[a == b for a, b in zip(v[1:], before)],
                              *[a == b for a, b in zip(w[1:], after)]))
    return z3.And(*[x >= 0 for x in h], z3.Or(choices))


def main():
    rules = list(cells())
    assert len(rules) == 6*149
    m, r = z3.Ints('m r')
    words = [[0, m-3, m, m+3+r], list(z3.IntVector('u', 4)), list(z3.IntVector('v', 4)),
             [1, 4, 0, 3*m+r-4]]
    path = [step(rules, words[i], words[i+1], i) for i in range(3)]
    for label, condition, expected in [
            ('k = 41', z3.And(m == 13, r == 2), z3.sat),
            ('k >= 42', z3.And(m >= 14, r >= 0, r <= 2), z3.unsat)]:
        solver = z3.SolverFor('QF_LIA')
        solver.add(condition, *path)
        result = solver.check()
        print(label, 'path of at most three calls', result)
        assert result == expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    main()
