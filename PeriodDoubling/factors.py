"""Minimum attractor sizes of all period-doubling factors. See factors.md.

All public positions are one-based. The finite proof and tests require
only the Python standard library. Run without -O.
"""
from argparse import ArgumentParser
from itertools import combinations, product

SEEDS = ('00100010101000100', '10100010001000101',
         '101010001000100010101', '0010001000101010001000100')
MOST = '0100010101000101010001010100010'
FLAGS = tuple(product(range(2), repeat=2))


def count_three(n):
    """Number of distinct length-n factors requiring three marks."""
    if n < 16:
        return 0
    h = 1 << (n.bit_length()-5)
    result = 0
    for size, copies in ((17, 2), (21, 1), (25, 1)):
        t = n - ((size-1)*h+1)
        result += copies * max(0, min(t+1, 4*h-3-t))
    return result


def bit(i):
    """D[i] at a positive integer index."""
    return ((i & -i).bit_length()-1) % 2


def reduced(start, n):
    """The projected word and its two optional endpoint deletions."""
    h = 1 << (n.bit_length()-5)
    stop = start+n-1
    left, right = (start+h-1)//h, stop//h
    a, b = int((start-1) % h != 0), int((stop+1) % h != 0)
    q = ''.join(str(bit(i)) for i in range(left, right+1))
    return q, a, b, h, left


def minimum(start, n):
    """Return gamma(D[start..start+n-1]) without constructing the word."""
    if start < 1 or n < 1:
        raise ValueError('positive start and length required')
    if n <= 3 and all(bit(i) == bit(start) for i in range(start, start+n)):
        return 1
    if n < 16:
        return 2
    q, a, b, _, _ = reduced(start, n)
    return 3 if has_seed(q, a, b) else 2


def has_seed(w, a, b):
    return any(w[i:len(w)-j] in SEEDS for i in range(a+1) for j in range(b+1))


def expand(w, h):
    # h is the block length, a power of two.
    while h > 1:
        w = ''.join('01' if c == '0' else '00' for c in w)
        h //= 2
    return w


def exceptional_words(n):
    """Generate the actual exceptional factors, once each."""
    if n < 16:
        return
    h = 1 << (n.bit_length()-5)
    for seed in SEEDS:
        extra = n - ((len(seed)-1)*h+1)
        if not 0 <= extra <= 4*h-4:
            continue
        # The last block is used only up to its common prefix.
        template = expand('0'+seed+'00', h)
        for left in range(max(0, extra-(2*h-2)), min(extra, 2*h-2)+1):
            start = 2*h-1-left
            yield template[start:start+n]


def factors(n):
    """All length-n words, with one absolute start for each. D begins 0100."""
    h = 1 << (n-1).bit_length()
    result = {}
    for pair, pos in [('01', 1), ('10', 2), ('00', 3)]:
        w = expand(pair, h)
        for i in range(h):
            result.setdefault(w[i:i+n], (pos-1)*h+i+1)
    return result


def requirements(w, left, right):
    """For each distinct factor, union the positions of all its occurrences."""
    out = {}
    for i in range(left, len(w)-right):
        mask = 0
        for j in range(i, len(w)-right):
            mask |= 1 << j
            v = w[i:j+1]
            out[v] = out.get(v, 0) | mask
    return set(out.values())


def attracting_pairs(w, a, b):
    """Bit-set intersection of allowed second marks for each first mark."""
    needed = set().union(*(requirements(w, i, j)
                           for i in range(a+1) for j in range(b+1)))
    needed = sorted(needed, key=int.bit_count)
    result = set()
    for i in range(len(w)-1):
        choices = (1 << len(w)) - (1 << (i+1))
        for mask in needed:
            if not (mask >> i) & 1:
                choices &= mask
                if not choices:
                    break
        while choices:
            low = choices & -choices
            result.add((i+1, low.bit_length()))
            choices -= low
    return result


def smallest_pairs(start, n):
    """All minimum TWO-mark sets, relative to the given factor. Empty for
    minimum size one or three. No word longer than 32 letters is constructed.
    """
    if minimum(start, n) != 2:
        return set()
    if n < 16:
        return attracting_pairs(''.join(str(bit(i)) for i in range(start, start+n)), 0, 0)
    q, a, b, h, left = reduced(start, n)
    offset = h*(left-1)-start+1
    return {(h*i+offset, h*j+offset) for i, j in attracting_pairs(q, a, b)}


def signatures(w, a, b):
    # Independent check. Assign a bit to each (trim, substring) obligation,
    # then compare pairwise unions of position signatures.
    positions = [0]*len(w)
    labels = {}
    for u in range(a+1):
        for v in range(b+1):
            for i in range(u, len(w)-v):
                for j in range(i+1, len(w)-v+1):
                    label = labels.setdefault((u, v, w[i:j]), len(labels))
                    for p in range(i, j):
                        positions[p] |= 1 << label
    return positions, (1 << len(labels))-1


def transposed(w, a, b):
    positions, full = signatures(w, a, b)
    return {(i+1, j+1) for i in range(len(w)) for j in range(i+1, len(w))
            if positions[i] | positions[j] == full}


def minimum_marks(start, n):
    """One minimum attractor, with positions relative to the given factor."""
    size = minimum(start, n)
    if size == 1:
        return (1,)
    if size == 2:
        return min(smallest_pairs(start, n))
    q, a, b, h, left = reduced(start, n)
    pos, full = signatures(q, a, b)
    for i, j, k in combinations(range(len(q)), 3):
        if pos[i] | pos[j] | pos[k] == full:
            return tuple(h*(left+t)-start+1 for t in (i, j, k))
    raise AssertionError((start, n, q))


def finite_proof(independent=False):
    # The seven local factors used in the parity argument.
    local = ('000', '001', '100', '10101', '10100', '00101', '00100')
    assert all(all(v in w for v in local) for w in factors(32))
    for seed in SEEDS:
        assert seed in factors(len(seed))
        assert {w for w in factors(len(seed)+2) if w[1:-1] == seed} == {'0'+seed+'0'}
    words = tests = failures = 0
    records = []
    for n in range(2, 33):
        for w in factors(n):
            words += 1
            for a, b in (FLAGS if n >= 16 else [(0, 0)]):
                tests += 1
                pairs = attracting_pairs(w, a, b)
                if independent:
                    assert pairs == transposed(w, a, b)
                if len(pairs) >= 44:
                    records.append((w, a, b, len(pairs)))
                possible = bool(pairs)
                assert possible == (not has_seed(w, a, b)), (w, a, b)
                failures += not possible
    assert records == [(MOST, 0, 0, 44)]
    print('Finite proof:', words, 'words,', tests, 'endpoint tests,', failures, 'failures of two marks')


def test_pairs(n):
    # Directly compare every pair before and after projection, all four flags.
    cases = 0
    for w, start in factors(n).items():
        stop = start+n-1
        first, last = (start+1)//2, stop//2
        q = ''.join(str(bit(i)) for i in range(first, last+1))
        for a, b in FLAGS:
            left, right = int(a or start%2 == 0), int(b or stop%2 == 0)
            parent = attracting_pairs(q, left, right)
            offset = 2*(first-1)-start+1
            expected = {(2*i+offset, 2*j+offset) for i, j in parent}
            assert expected == attracting_pairs(w, a, b), (n, w, a, b)
            cases += 1
    return cases


def check(through, independent=False):
    finite_proof(independent)
    total = 0
    for n in range(1, through+1):
        generated = list(exceptional_words(n))
        assert len(set(generated)) == len(generated) == count_three(n)
        actual = set()
        for w, start in factors(n).items():
            pairs = attracting_pairs(w, 0, 0) if len(set(w)) > 1 else set()
            direct = 1 if len(set(w)) == 1 else 2 if pairs else 3
            assert pairs == smallest_pairs(start, n), (start, n)
            if direct == 3:
                actual.add(w)
                marks = minimum_marks(start, n)
                assert len(set(marks)) == 3
                mask = sum(1 << (i-1) for i in marks)
                assert all(mask & hit for hit in requirements(w, 0, 0))
            assert direct == minimum(start, n), (start, n)
            total += 1
        assert set(generated) == actual, n
    print('Direct enumeration:', total, 'distinct words through length', through)
    print('Projection checks:', sum(test_pairs(n) for n in range(32, min(through, 65)+1)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--through', type=int, default=32)
    parser.add_argument('--independent', action='store_true', help='also test position signatures')
    args = parser.parse_args()
    assert args.through >= 32
    check(args.through, args.independent)
