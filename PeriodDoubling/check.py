"""Six-row formula, direct checks and optional comparison with Walnut pdfa2.

Usage and provenance in README.md. Only the standard library is needed.
"""
from argparse import ArgumentParser
from collections import deque
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'research' / 'experiments'))
from period_doubling import direct, predicted

# One-based marks i*k, j*k, active when lo*k <= 2*(n+1) <= hi*k.
# k runs over positive powers of two, including 1.
ROWS = ((3, 6, 14, 24), (2, 3, 8, 12), (1, 2, 5, 8),
        (2, 5, 12, 16), (5, 10, 26, 32), (6, 11, 28, 32))
PDFA2 = '85241b4821c4e55baab7208d8116c0fd429629d56dad893a0d55246cf77585d7'


def pairs(n):
    """List all smallest pairs in constant word operations for n >= 2."""
    if n < 2:
        raise ValueError('the prefix must contain both symbols')
    # For each row the upper endpoint is less than twice the lower.
    # Only the largest power of two satisfying the lower inequality can work.
    t = 2*(n+1)
    result = set()
    for i, j, lo, hi in ROWS:
        if t >= lo:
            k = 1 << ((t//lo).bit_length()-1)
            if t <= hi*k:
                result.add((i*k, j*k))
    return result


def finite(end):
    word = '0'
    while len(word) < end:
        word = ''.join('01' if c == '0' else '00' for c in word)
    for n in range(2, end+1):
        values = pairs(n)
        assert values and values == direct(word[:n]), n
        if n >= 8:
            assert values == predicted(n), n
        if n >= 16:
            reduced = pairs(n//2) & pairs((n-1)//2)
            assert values == {(2*i, 2*j) for i, j in reduced}
    print('All pairs agree with direct search for n = 2 through', end)


def internal_example():
    """A finite limitation of the prefix statement, with one-based marks."""
    w = ''.join(str(((i & -i).bit_length()-1) % 2) for i in range(48, 65))
    assert w == '00100010101000100' and not direct(w)

    def works(marks):
        all_factors, covered = set(), set()
        for i in range(len(w)):
            for j in range(i+1, len(w)+1):
                all_factors.add(w[i:j])
                if any(i < z <= j for z in marks):
                    covered.add(w[i:j])
        return covered == all_factors

    assert not any(works(pair) for pair in combinations(range(1, len(w)+1), 2))
    assert works((1, 7, 12))
    print('Internal factor D[48..64] needs three marks')


SYMBOLS = tuple(product(range(2), repeat=3))


def read_walnut(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != PDFA2:
        raise ValueError('expected the pinned pdfa2.txt, see README.md')
    lines = data.decode().splitlines()
    assert lines[0].split() == ['msd_2']*3
    edges = {s: [] for s in SYMBOLS}
    accepting = set()
    for line in lines[1:]:
        if not line.strip():
            continue
        if '->' in line:
            x, y, n, _, v = line.split()
            edges[int(x), int(y), int(n)].append((u, int(v)))
        else:
            u, flag = map(int, line.split())
            if flag:
                accepting.add(u)
    return edges, frozenset(accepting)


def step(states, symbol):
    # Read low bits first. x,y are zero-based, so add one in each initial
    # carry. Guess one set bit of k. Enforce the equalities bit by bit.
    x, y, n = symbol
    result = set()
    for r, used, a, b, c, d in states:
        i, j, lo, hi = ROWS[r]
        for u in range(2-used):
            f, g = a+x-i*u, b+y-j*u
            if f % 2 or g % 2:
                continue
            result.add((r, used+u, f//2, g//2, (c+2*n-lo*u)//2, (d-2*n+hi*u)//2))
    return frozenset(result)


def compare(path):
    edges, accepting = read_walnut(path)
    initial = (accepting, frozenset((r, 0, 1, 1, 2, -2) for r in range(len(ROWS))))
    seen = {initial}
    todo = deque([initial])
    while todo:
        old, new = todo.popleft()
        accept = any(used and a == b == 0 and c >= 0 and d >= 0
                     for _, used, a, b, c, d in new)
        assert (0 in old) == accept, (old, new)
        for letter in SYMBOLS:
            # Traverse the published MSB-first automaton in reverse.
            prev = frozenset(u for u, v in edges[letter] if v in old)
            nxt = (prev, step(new, letter))
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    print('Walnut language equality verified on', len(seen), 'reachable product states')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--through', type=int, default=257)
    parser.add_argument('--walnut', type=Path, help='published pdfa2.txt')
    args = parser.parse_args()
    assert args.through >= 2
    finite(args.through)
    internal_example()
    if args.walnut:
        compare(args.walnut)
