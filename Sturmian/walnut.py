"""Cross-check with the prior Fibonacci prefix automaton. See README.md."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys

from pairs import fibonacci

DIGEST = '784adb880ded7357a9191058cda278dd191ba6eb62d672f37253100bf060dd4e'


def read(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError('expected fibfa2.txt from the pinned revision')
    edges = defaultdict(list)
    final = set()
    for line in data.decode().splitlines()[1:]:
        if not line.strip():
            continue
        if '->' in line:
            a, b, d, dest = map(int, line.replace('->', '').split())
            edges[s, d].append((a, b, dest))
        else:
            s, hit = map(int, line.split())
            if hit:
                final.add(s)
    return edges, final


def digits(n):
    f = [1, 2]
    while f[-1] < n:
        f.append(sum(f[-2:]))
    for x in reversed(f):
        yield int(x <= n)
        if x <= n:
            n -= x


def check(path):
    edges, final = read(path)
    ns = list(range(2, 1001))+[10**k+i for k in (6, 12, 18, 30, 60) for i in (-1, 0, 1)]
    for n in ns:
        tree = fibonacci(0, n)
        active = Counter({0: 1})
        for d in digits(n):
            new = Counter()
            for s, m in active.items():
                for _, _, t in edges[s, d]:
                    new[t] += m
            active = new
        assert tree.count == sum(active[s] for s in final), (n, tree.count, active)
        indices = range(tree.count) if n <= 200 else {0, tree.count//2, tree.count-1}
        for i in indices:
            a, b = sorted(tree.select(i))
            ds = list(digits(n))
            A, B = list(digits(a-1)), list(digits(b-1))
            s = 0
            for x, y, d in zip([0]*(len(ds)-len(A))+A, [0]*(len(ds)-len(B))+B, ds):
                s, = [t for u, v, t in edges[s, d] if (x, y) == (u, v)]
            assert s in final
    print('Independent Walnut comparisons', len(ns))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check(Path(sys.argv[1]))
