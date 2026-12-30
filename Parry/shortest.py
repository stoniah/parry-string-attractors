"""Exact shortest three-mark factors for outer p >= q+2. See shortest.md."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Parry.factors import marks, substitute
from PeriodDoubling.factors import attracting_pairs, requirements


def encode(p, q, code, left=0, right=0):
    return '0'*left+'1'+substitute(code, p, q)+'0'*right


def shortest(p, q, next_p, next_q):
    if not (p >= q+2 and q >= 1 and next_p > next_q >= 1):
        raise ValueError('require p >= q+2, next_p > next_q and positive q, next_q')
    if p >= 2*q+3:
        w = encode(p, q, '01', 0, q+1)
        return {w, w[::-1]}
    if 2 in (next_p, next_q):
        return {encode(p, q, '1001')}
    return {encode(p, q, '010', q+1, q+1)}


def witnesses(p, q, code, a, b):
    """Chosen marks in the nonconstant cases of the proof. A None return
    indicates a lower-bound word or a case outside the required domain.
    """
    if code not in ('01', '001', '0001', '101', '010', '0101', '0010'):
        if code[::-1] == code:
            return None
        pair = witnesses(p, q, code[::-1], b, a)
        n = len(encode(p, q, code, a, b))
        return {n+1-i for i in pair} if pair else None
    u = [i for i, c in enumerate(encode(p, q, code, a, b), 1) if c == '1']
    if code == '01':
        if a >= q or b <= q:
            return {u[1], u[0]+1}
        if p <= 2*q+2:
            return {u[2], u[0]+p-q}
        return None
    if code in ('001', '0001'):
        return {u[-2], u[-3]+1}
    if code == '101':
        return {u[1], u[2]-1}
    if code == '010' and b > q:
        if a > q:
            return None
        pair = witnesses(p, q, code, b, a)
        return {u[-1]+b+1-i for i in pair}
    if code == '0010':
        return {u[2], u[1]+1}
    return {u[1], u[0]+1 if a >= q else u[2]+1}


def attracts(w, positions):
    mask = sum(1 << (i-1) for i in positions)
    return all(r & mask for r in requirements(w, 0, 0))


def symbolic_cases(p, q):
    """Include every allowable internal gap code through length four,
    ignoring directive restrictions apart from no adjacent short gaps.
    """
    total = 0
    for length in (2, 3, 4):
        for code in map(''.join, product('01', repeat=length)):
            if '11' in code or '1' not in code:
                continue
            bound = (p+2*q+4 if p >= 2*q+3 else
                     2*p+2*q+5 if code == '1001' else 2*p+3*q+6)
            for a, b in product(range(p+1), repeat=2):
                w = encode(p, q, code, a, b)
                if len(w) > bound:
                    continue
                total += 1
                pair = witnesses(p, q, code, a, b)
                if pair:
                    assert len(pair) == 2 and attracts(w, pair), (p, q, code, a, b, pair)
                else:
                    assert len(w) == bound and not attracting_pairs(w, 0, 0)
                    assert w in shortest(p, q, 4, 2 if code == '1001' else 3)
    return total


def direct(p, q, r, s):
    """Exhaust full factor languages of actual periodic directives up to
    the proposed minimum. Stop at a depth where even the shorter image
    covers that length. All adjacent pairs occur in 0010 at every level.
    """
    expected = shortest(p, q, r, s)
    cap = len(next(iter(expected)))
    images = ['0', '1']
    depth = 0
    while min(map(len, images)) < cap:
        h, k = ((p, q), (r, s))[depth % 2]
        x, y = images
        images = [x*h+y, x*k+y]
        depth += 1
    text = ''.join(images[int(c)] for c in '0010')
    total = 0
    for n in range(3, cap+1):
        words = {text[i:i+n] for i in range(len(text)-n+1)}
        found = {w for w in words if not attracting_pairs(w, 0, 0)}
        assert found == (expected if n == cap else set()), (p, q, r, s, n, found, expected)
        for w in found:
            assert len(marks(w)) == 3 and attracts(w, marks(w))
        total += len(words)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    cases = words = runs = 0
    for p in range(3, 13 if big else 7):
        for q in range(1, p-1):
            cases += symbolic_cases(p, q)
            if p <= (9 if big else 5):
                for r, s in sorted({(p, q), (2, 1), (4, 2), (4, 3)}):
                    words += direct(p, q, r, s)
                    runs += 1
    print('Gap and flank cases', cases)
    print('Parameter and factor cases', words, 'across', runs, 'directives')
