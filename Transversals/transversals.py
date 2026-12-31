"""Attractors with one mark per letter. Inputs are sequences of hashable letters."""
from collections import Counter
from math import isqrt


def maximum(n, k):
    """Largest number of size-k attractors in a length-n word using k letters."""
    if not 1 <= k <= n:
        raise ValueError('require 1 <= k <= n')
    m, r = divmod(n, k)
    result = (m+1)**r * m**(k-r)
    if m > 1 and k-r >= 2:
        result -= 2**r * m**(k-r-2)
    return result


def all_work(word):
    """Decide if every choice of one occurrence per letter is an attractor.

    Direct implementation of the distinct-block reduction. An empty input
    is accepted vacuously. No ordering of the input alphabet is required.
    """
    # Use the same dictionary equality as the other recognizers even for
    # nonreflexive values (e.g. repeated references to a single NaN).
    w = canonical(word)
    blocks = {w} if w else set()
    while blocks:
        freq = Counter(c for w in blocks for c in w)
        x = min(freq, key=freq.get)
        containing = [w for w in blocks if x in w]
        if len(containing) != 1:
            return False
        w, = containing
        blocks.remove(w)
        cuts = [-1] + [i for i, c in enumerate(w) if c == x] + [len(w)]
        parts = {w[a+1:b] for a, b in zip(cuts, cuts[1:])}
        if freq[x] > 1 and len(parts) != 1:
            return False
        blocks.update(parts - {()})
    return True


def canonical(word):
    """Rename symbols in order of first appearance."""
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in word)


def is_maximizer(word):
    """Classify every nonempty input, up to arbitrary alphabet renaming."""
    w = canonical(word)
    if not w:
        raise ValueError('expected a nonempty word')
    k = max(w)+1
    m, r = divmod(len(w), k)
    if m == 1:
        return max(Counter(w).values()) <= 2 and all_work(w)
    if all(x == i % k for i, x in enumerate(w)):
        return True
    if m != 2 or r or k > 4:
        return False
    return ''.join(map(str, w)) in {
        '0001', '0011', '0111', '000122', '001222',
        '010102', '012121', '00123232', '01010233',
    }


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if not n % d:
            yield d
            if d*d < n:
                yield n//d


def binary(n):
    """Binary words where all choices work, using both letters, up to renaming."""
    return 0 if n < 2 else 1 if n == 2 else sum(1 for _ in divisors(n+1))


def ternary(n):
    """Ternary words where all choices work, using all letters, up to renaming."""
    if n < 4:
        return int(n == 3)
    two_singles = 3 + 3*int(n % 2 == 0) + int(n % 3 == 2)
    copies = sum(binary((n+1)//d-1) for d in divisors(n+1) if d >= 2)
    mixed = sum(3 <= d < n for d in divisors(n))
    mixed += sum(4 <= d < n+1 for d in divisors(n+1))
    return two_singles + copies + n-4 + 2*mixed
