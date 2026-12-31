"""Minimum-pair counts of length-n factors for n >= 16.

histogram(n) returns two dicts indexed by the number of minimum pairs.
The first counts distinct words. Divide the second by 96*h for the
distribution at a uniformly sampled starting position in the limit.
The bin for zero counts words requiring three marks.
"""
from collections import Counter
from functools import cache
from fractions import Fraction

if __package__:
    from .factors import attracting_pairs, expand
else:
    from factors import attracting_pairs, expand


@cache
def _base(q, a, b):
    # Every occurrence starts at one of 32 offsets in an ordered block pair.
    freq = Counter()
    for pair in ('00', '01', '10'):
        s = expand(pair, 32)
        freq.update(s[i:i+q] for i in range(32))
    distinct = Counter()
    weights = Counter()
    for w, occurrences in freq.items():
        j = len(attracting_pairs(w, a, b))
        distinct[j] += 1
        weights[j] += occurrences
    return distinct, weights


def _parts(m, t, h):
    # r initial letters lie before the first sampled position.
    if t:
        yield 0, t-1, m+1, 1, 1           # 0 <= r < t
    if t == h-1:
        yield t, t, m, 0, 0             # r = t = h-1
    else:
        yield t, t, m, 1, 0             # r = t
        yield h-1, h-1, m, 0, 1             # r = h-1
        if h-t > 2:
            yield t+1, h-2, m, 1, 1     # t < r < h-1


def histogram(n):
    if n < 16:
        raise ValueError('require n >= 16')
    h = 1 << (n.bit_length()-5)
    result = (Counter(), Counter())
    for lo, hi, q, a, b in _parts(*divmod(n, h), h):
        for out, row in zip(result, _base(q, a, b)):
            for j, value in row.items():
                out[j] += value*(hi-lo+1)
    return tuple(map(dict, result))


def three_density(n):
    """Natural density of starts at which a length-n factor needs three marks."""
    if n < 1:
        raise ValueError('require n >= 1')
    if n < 16:
        return Fraction(0)
    h = 1 << (n.bit_length()-5)

    def tent(t):
        return max(0, min(t+1, 4*h-3-t))

    return Fraction(sum(c*tent(n-m*h-1) for c, m in ((3, 16), (2, 20), (1, 24))),
                    48*h)


@cache
def _sampled(letter, q, a, b):
    # The next block is immaterial. At most its first 31 letters are read.
    text = expand(str(letter)+'0', 32)
    return tuple(len(attracting_pairs(text[i:i+q], a, b)) for i in range(32))


def runs(n, letter):
    """Start intervals in a block of type letter. Inclusive, one-based, relative."""
    if n < 16 or letter not in (0, 1):
        raise ValueError('require n >= 16 and block type 0 or 1')
    h = 1 << (n.bit_length()-5)
    segments = []
    for lo, hi, q, a, b in _parts(*divmod(n, h), h):
        for p, j in enumerate(_sampled(letter, q, a, b), 1):
            segments.append((p*h-hi, p*h-lo, j))
    result = []
    for i, t, j in sorted(segments):
        if result and result[-1][2] == j:
            result[-1] = (result[-1][0], t, j)
        else:
            result.append((i, t, j))
    return result


def block_counts(n, letter):
    """Number of starts in one full block in each bin."""
    out = Counter()
    for i, t, j in runs(n, letter):
        out[j] += t-i+1
    return out


def _ones(x):
    # 3 times the number of ones minus x is an alternating binary digit sum.
    odd = 0
    z = x
    while z:
        odd += (z >> 1) & 1
        z >>= 2
    return (x + 2*odd - x.bit_count()) // 3


def starts(n, x):
    """Histogram on the first x starts, including windows crossing position x."""
    if n < 16 or x < 0:
        raise ValueError('require n >= 16 and x >= 0')
    h = 1 << (n.bit_length()-5)
    blocks, rem = divmod(x, 32*h)
    ones = _ones(blocks)
    out = Counter()
    for letter, count in enumerate((blocks-ones, ones)):
        if count:
            for j, v in block_counts(n, letter).items():
                out[j] += count*v
    letter = ((blocks+1) & -(blocks+1)).bit_length()-1
    for i, t, j in runs(n, letter % 2):
        if rem < i:
            break
        out[j] += min(t, rem)-i+1
    return dict(out)


def check():
    full = set(range(16)) | {18, 21, 24, 27, 30, 32, 34, 36, 38, 40, 44}
    rare = {36, 40, 44}
    union = set()
    observed = {0: {}, 1: {}, 2: {}}
    for q in range(16, 33):
        for a in range(2):
            for b in range(2):
                d, f = _base(q, a, b)
                union.update(d)
                for j in rare & d.keys():
                    assert f[j] == 2*d[j]
                    observed[a+b][q, j, a] = d[j]
    assert observed[0] == {(28, 36, 0): 2, (29, 40, 0): 2,
                           (30, 40, 0): 2, (31, 44, 0): 1}
    assert observed[1] == {(q, j, a): 1 for a in range(2)
                           for q, j in ((29, 36), (30, 40), (31, 40))}
    assert not observed[2]
    positive = set().union(*(_base(m, 1, 1)[0] for m in range(16, 33)))
    assert union == full and union - positive == rare
    assert set().union(*(_base(m, 0, 0)[0] for m in range(16, 32))) == full
    for s in range(5):
        h = 1 << s
        for n in range(16*h, 32*h):
            d, f = histogram(n)
            c, e = (block_counts(n, v) for v in (0, 1))
            assert sum(f.values()) == 96*h and f == c+c+e
            assert f.get(0, 0) == 96*h * three_density(n)
            assert d.keys() == f.keys()
            assert d.get(36, 0) == 2*int(29*h-1 <= n < 30*h-1)
            assert d.get(40, 0) == 2*int(30*h-1 <= n < 32*h-1)
            assert d.get(44, 0) == int(n == 32*h-1)
            for letter in (0, 1):
                expected = []
                for m, offsets in ((16, ((8,), (8, 16, 24, 32))),
                                   (20, ((6,), (6, 22))), (24, ((), (12, 28)))):
                    t = n-m*h-1
                    lo, hi = max(0, t-2*h+2), min(t, 2*h-2)
                    if lo <= hi:
                        expected.extend((p*h-hi, p*h-lo, 0) for p in offsets[letter])
                assert [r for r in runs(n, letter) if r[2] == 0] == expected
    print('Pair counts', sorted(full), 'vanishing proportions', sorted(rare))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check()
