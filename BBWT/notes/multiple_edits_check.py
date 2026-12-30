"""Finite checks for multiple-edits.md. Python 3, no dependencies."""
from itertools import product

from substring_runs_check import cyclic
from optimal_check import words


def lcs(a, b):
    row = [0]*(len(b)+1)
    for x in a:
        last = 0
        for j, y in enumerate(b, 1):
            old = row[j]
            row[j] = last+1 if x == y else max(row[j-1], old)
            last = old
    return row[-1]


def matches(a, b):
    # A maximum matching in order gives a pure insertion/deletion script.
    if not a or not b:
        return []
    if a[0] == b[0]:
        return [(0, 0)]+[(i+1, j+1) for i, j in matches(a[1:], b[1:])]
    if lcs(a[1:], b) >= lcs(a, b[1:]):
        return [(i+1, j) for i, j in matches(a[1:], b)]
    return [(i, j+1) for i, j in matches(a, b[1:])]


def witness(a, b, d):
    pairs = matches(a, b)
    keep = []
    for p in range(1, len(pairs)-d+1):
        i, j = pairs[p]
        if pairs[p-1] != (i-1, j-1) or pairs[p+d-1] != (i+d-1, j+d-1):
            continue
        assert (a[i-1:i+d] == b[j-1:j+d])
        keep.append((i, j))

    def filtered(w, side):
        rows = sorted(z[side] for z in keep)
        predictions = {}
        for i in rows:
            key = w[i:i+d]
            labels = predictions.setdefault(key, {})
            labels[w[i-1]] = labels.get(w[i-1], 0)+1
        modes = {k: min(labels, key=lambda x: (-labels[x], x))
                 for k, labels in predictions.items()}
        selected = [i for i in rows if w[i-1] == modes[w[i:i+d]]]
        return ''.join(w[i-1] for i in sorted(selected, key=lambda i: w[i:]+w[:i]))
    u = filtered(a, 0)
    assert u == filtered(b, 1)
    n = max(len(a), len(b))
    k = len(a)+len(b)-2*len(pairs)
    assert len(keep) >= len(pairs)-(k+1)*d
    assert (len(keep)-len(u))*(d+1) <= n*(n.bit_length()-1)
    return u


def main():
    count = 0
    for a, b in product(words(2, 4), repeat=2):
        x, y = cyclic(a), cyclic(b)
        for q in (2, 3):
            u, v = cyclic(a*q), cyclic(b*q)
            assert u == ''.join(c*q for c in x)
            assert lcs(u, v) == q*lcs(x, y)
            count += 1
    print('power and LCS checks:', count)
    count = 0
    for a, b in product(words(2, 5), repeat=2):
        for end in ('', '$'):
            u, v = a+end, b+end
            for d in (1, 2, 3):
                z = witness(u, v, d)
                assert len(z) <= lcs(cyclic(u), cyclic(v))
                count += 1
    print('filtered subsequences:', count)
    for n in range(1, 257):
        a, b = 'a'*n+'$', 'a'*n+'b$'
        def starts(w):
            return [i for i in sorted(range(len(w)), key=lambda p: w[p:]) if w[i-1] == 'a']
        assert starts(a) == list(range(n, 0, -1))
        assert starts(b) == list(range(1, n+1))
        assert cyclic(a) == 'a'*n+'$'
        assert cyclic(b) == 'b$'+'a'*n
    print('opposite source orders through 256')


if __name__ == '__main__':
    main()
