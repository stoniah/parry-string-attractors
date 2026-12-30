"""Independent factor sets for the mask reduction and the scan example."""
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.collection_check import check


def maws(s, alphabet):
    factors = {s[i:j] for i in range(len(s)+1) for j in range(i, len(s)+1)}
    return {p+(b,) for p in factors for b in alphabet
            if p+(b,) not in factors and (p+(b,))[1:] in factors}


def accepted(docs):
    alphabet = set().union(*map(set, docs))
    result = maws(docs[0], alphabet)
    for s in docs[1:]:
        result -= maws(s, alphabet)
    return result


def reduction(x, y, d, pad):
    m = len(x)
    a, b = tuple(range(m)), tuple(range(m, 2*m))
    z = 2*m
    docs = [a+b, a, b]
    for t in range(d):
        column = tuple(c for i, v in enumerate(x+y) if v >> t & 1 for c in (i, z))
        docs.append((z,)*(t+1)+column)
    docs.extend((z,)*(d+1+i) for i in range(pad))
    assert len(set(docs)) == len(docs)
    pairs = {(j, i) for i in a for j in b if not x[i] & y[j-m]}
    want = pairs | {(i, j) for j, i in pairs if i != m-1 or j != m}
    assert accepted(docs) == want


def scan(m):
    pos = tuple(range(m))
    neg = tuple(c for b in pos for c in (b, m))
    docs = [pos, neg, (m-1,)]
    assert not accepted(docs)
    # First comparison block before the first matching outgoing edge.
    rejected = 0
    for i in pos[:-1]:
        out = {s[j+1] for s in docs for j in range(len(s)-1) if s[j] == i}
        assert out == {i+1, m}
        for b in pos:
            if b == min(out):
                break
            assert b in neg and i in neg
            rejected += 1
    assert rejected == m*(m-1)//2
    return rejected


def example():
    docs = [tuple(ord(c)-97 for c in s) for s in ('abaab', 'aacbba')]
    a, b = [maws(s, range(4)) for s in docs]
    for words, expected in zip((a-b, b-a, a & b), ('aaba bab bb c', 'ab baa bac bbb bc ca cba cc', 'aaa d')):
        assert sorted(''.join(chr(c+97) for c in w) for w in words) == expected.split()
    check(docs, Random(45), extra=1)


if __name__ == '__main__':
    example()
    total = 0
    for m, d in ((1, 2), (2, 3), (3, 2)):
        for v in product(range(1 << d), repeat=2*m):
            reduction(v[:m], v[m:], d, total % 3)
            total += 1
    print('OV instances', total, 'rejected comparisons', [scan(m) for m in (8, 16, 32, 64)])
