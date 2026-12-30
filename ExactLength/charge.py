"""Audit the soft path bound against an independently built compact suffix graph."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.index import LengthIndex
from Transversals.basis_check import words
from Transversals.rare_check import graph


def verify(w):
    k = len(set(w))
    e, _ = graph(w, lengths=True)
    by_initial = [{b: (v, width) for b, v, width in row} for row in e]
    rows = defaultdict(lambda: defaultdict(set))
    for i in range(len(w)+1):
        for j in range(i, len(w)+1):
            rows[w[i:j]][w[i-1] if i else k].add(w[j] if j < len(w) else k+1)
    centers = {x for x, r in rows.items() if len(r) >= 2 and len(set().union(*r.values())) >= 2}
    paths, charges = set(), {}
    explicit = set()
    for x in centers:
        for a, right in rows[x].items():
            if a == k:
                continue
            spelling = (a,)+x
            u, i = 0, 0
            while i < len(spelling):
                edge = u, spelling[i]
                u, width = by_initial[u][spelling[i]]
                i += width
            if len(right) >= 2:
                assert i == len(spelling) and u not in explicit
                explicit.add(u)
            elif k+1 not in right:
                assert i > len(spelling)
                top = x
                for length in reversed(range(len(x))):
                    z = x[:length]
                    if z in centers:
                        if len(rows[z][a]) != 1:
                            break
                        top = z
                path = (a, top)
                paths.add(path)
                assert charges.setdefault(edge, path) == path
    assert len(LengthIndex(w).records) == len(paths) <= sum(map(len, e))


if __name__ == '__main__':
    total = 0
    for n in range(10):
        for word in words(n):
            verify(word)
            total += 1
    print(total, 'independent path charge checks passed')
