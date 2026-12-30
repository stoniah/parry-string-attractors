"""Worst directed diameter over all three-exception contents through k=24.
Pure Python with direct word operations, independent of the symbolic relation.
"""
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import reference
from four_finite import extend


def contents():
    # Independently generate all multisets in lexicographic ranks. Each
    # letter of the chosen alphabet must occur in the word.
    from itertools import combinations_with_replacement
    for size in (2, 3, 4):
        alphabet = 'abcd'[:size]
        for p in alphabet:
            rest = alphabet.replace(p, '')
            for letters in combinations_with_replacement(rest, 3):
                if set(letters) == set(rest):
                    yield p, ''.join(letters)


def rotations(w):
    for i in range(len(w)):
        yield w[i:]+w[:i]


def diameter(p, letters, k):
    # Enumerate necklaces by cuts just before an exceptional letter.
    # Canonicalize the whole word, including the periodic cases.
    vertices = sorted({min(rotations(a+p*i+b+p*j+c+p*(k-i-j)))
                       for a, b, c in set(permutations(letters))
                       for i in range(k+1) for j in range(k-i+1)})
    index = {w: i for i, w in enumerate(vertices)}
    edges = [{i} | {index[min(rotations(reference(v)))] for v in rotations(w)}
             for i, w in enumerate(vertices)]
    reference.cache_clear()
    size = len(vertices)
    layer = [1 << i for i in range(size)]
    for depth in range(5):
        if all(x == (1 << size)-1 for x in layer):
            return depth, size**2
        layer = extend(edges, layer)
    raise AssertionError((p, letters, k))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    types = list(contents())
    assert len(types) == 12
    total = 0
    worst = [0]*24
    for p, letters in types:
        values = []
        for k in range(1, 25):
            d, pairs = diameter(p, letters, k)
            total += pairs
            worst[k-1] = max(worst[k-1], d)
            values.append(d)
        print(p, letters, *values, flush=True)
    print(total, 'ordered pairs, maximum diameters', *worst)
    assert worst == [2] + [3]*19 + [4, 4, 3, 3]
