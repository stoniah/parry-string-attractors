"""Finite part of the proof in partners.md and independent regression checks."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))


# Canonical reduced matrices and explicit balanced witnesses.
WITNESSES = {
    '1': '01',
    '01 11': '0101',
    '01 10': '0110',
    '011 101': '0100010',
    '001 011 101': '0110110',
    '001 011 111': '01001001',
    '001 010 111': '0100010001',
    '0011 0101 1111': '01000100010',
    '01 10 11': '0100101010010',
    '0001 0011 0111 1111': '001010010100101',
    '001 011 101 111': '01001010100101010010',
}


def shape(edges):
    """Delete isolates, merge equal rows and columns, minimize over both orders."""
    rows = defaultdict(set)
    for x, y in edges:
        rows[x].add(y)
    rows = set(map(frozenset, rows.values()))
    assert 0 < len(rows) <= 5
    cols = set().union(*rows)
    return min(' '.join(sorted({''.join('1' if c in r else '0' for r in order)
                               for c in cols})) for order in permutations(rows))


def supports(w, L, R):
    """Every actual occurrence in every allowed trim. No gap reduction."""
    masks = {(i, l, r): 0 for i in range(len(w))
             for l in range(1+L) for r in range(1+R)}
    bit = 1
    for a, b in product(range(1+L), range(1+R)):
        tests = defaultdict(list)
        for i in range(a, len(w)-b):
            for j in range(i, len(w)-b):
                tests[w[i:j+1]].append((i, j))
        for copies in tests.values():
            for x, l, r in masks:
                if any(i-a*l <= x <= j+b*r for i, j in copies):
                    masks[x, l, r] |= bit
            bit *= 2
    return masks, bit-1


def direct(w):
    masks, full = supports(w, False, False)
    return {(i+1, j+1) for i in range(len(w)) for j in range(len(w))
            if w[i] < w[j] and masks[i, 0, 0] | masks[j, 0, 0] == full}


def balanced(w):
    for k in range(1, len(w)):
        s = {w[i:i+k].count('1') for i in range(len(w)-k+1)}
        if max(s)-min(s) > 1:
            return False
    return True


def finite_proof():
    seen = set()
    cases = 0
    for n in range(2, 8):
        for start in range(2):
            w = ''.join(str((i+start) % 2) for i in range(n))
            for L, R in product(range(2), repeat=2):
                masks, full = supports(w, L, R)
                tags = list(product(range(1+L), range(1+R)))
                choices = [{t for i, t in enumerate(tags) if k >> i & 1}
                           for k in range(1, 1 << len(tags))]
                for zeros, ones in product(choices, repeat=2):
                    edges = [(x, y) for x in masks if w[x[0]] == '0' and x[1:] in zeros
                             for y in masks if w[y[0]] == '1' and y[1:] in ones
                             and masks[x] | masks[y] == full]
                    if edges:
                        seen.add(shape(edges))
                    cases += 1
    assert cases == 2928 and seen == set(WITNESSES), seen
    for matrix, w in WITNESSES.items():
        assert balanced(w) and shape(direct(w)) == matrix
        columns = matrix.split()
        assert shape([(j, i) for j, c in enumerate(columns)
                      for i, digit in enumerate(c) if digit == '1']) in WITNESSES
    assert shape(direct('000101000101000')) == '00011 00101 01011 10101'
    print('Alternating finite cases', cases, 'realized shapes', len(seen), flush=True)


def checks(big):
    from Sturmian.pairs import standard
    from Sturmian.partners import enumerate_pairs, rectangles
    from Sturmian.complete import count
    from PeriodDoubling.factors import attracting_pairs

    def compare(w):
        p = list(enumerate_pairs(w))
        assert all(w[x-1] == '0' and w[y-1] == '1' for x, y in p)
        expected = attracting_pairs(w, 0, 0)
        assert len(p) == len(expected) and {tuple(sorted(t)) for t in p} == expected, w
        assert shape(p) in WITNESSES and len(rectangles(w)) <= 4
        return len(p)

    old = ['0', '1']
    total = 0
    for n in range(2, 21 if big else 11):
        old = [w+x for w in old for x in '01' if balanced(w+x)]
        for w in old:
            if len(set(w)) == 2:
                compare(w)
                total += 1
    print('Balanced nonunary words', total, flush=True)
    total = small = 0
    for k in range(1, 9 if big else 6):
        for ds in product(range(1, 4), repeat=k):
            answer = count(ds)
            assert answer == standard(ds).count, ds
            total += 1
            prev, w = '1', '0'
            for d in ds:
                prev, w = w, w*d+prev
                if len(w) > (120 if big else 40):
                    break
            else:
                assert compare(w) == answer, ds
                small += 1
    rng = Random(77423)
    for _ in range(750 if big else 40):
        ds = [rng.choice([1, 2, 3, 10**9, rng.randrange(1, 100)])
              for _ in range(rng.randrange(1, 80))]
        assert count(ds) == standard(ds).count, ds
        total += 1
    print('Complete word counts', total, 'directly enumerated', small)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--proof-only', action='store_true')
    args = parser.parse_args()
    finite_proof()
    if not args.proof_only:
        checks(args.extended)
