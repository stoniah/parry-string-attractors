"""Literal shortest failures vs two public algorithms. No trie or basis oracle."""
from collections import Counter
from itertools import product, combinations
from random import Random
import sys
from tails import build
from Transversals.compact import shortest_cdawg
from Transversals.four import witnesses


def words(n, w=(), k=0):
    yield w
    if n:
        for x in range(k+1):
            yield from words(n-1, w+(x,), max(k, x+1))


def minimal(w):
    result = []
    letters = set(w)
    for d in range(1, len(w)+1):
        groups = {}
        for i in range(len(w)-d+1):
            groups.setdefault(w[i:i+d], []).append(i)
        for t, starts in groups.items():
            if any(len(u) < d and any(t[i:i+len(u)] == u for i in range(d-len(u)+1))
                   for u, _, _ in result):
                continue
            free = {j for j in range(len(w)) if all(j < i or j >= i+d for i in starts)}
            if {w[p] for p in free} == letters:
                result.append((t, starts, free))
    return result


def shortest(w):
    all_bad = minimal(w)
    return [r for r in all_bad if len(r[0]) == len(all_bad[0][0])]


def check(w, compressed=True):
    all_bad = minimal(w)
    bad = [r for r in all_bad if len(r[0]) == len(all_bad[0][0])]
    letters = sorted(set(w))
    rows = witnesses(w)
    assert bool(bad) == bool(rows) and len(rows) <= 4
    for row in rows:
        assert [w[p] for p in row] == letters
    for _, _, free in all_bad:
        assert any(set(row) <= free for row in rows)
    if compressed:
        _, edges, _, _ = build(w)
        cert = shortest_cdawg(edges)
        assert bool(cert) == bool(bad)
        if bad:
            t, starts, free = bad[0]
            assert (cert.start, cert.stop) == (starts[0], starts[0]+len(t))
            assert sorted(cert.shortest) == [(s[0], len(s)) for _, s, _ in bad]
            assert [w[p] for p in cert.marks] == letters and set(cert.marks) <= free
            f = Counter(w[i] for i in free)
            assert cert.choices == tuple(f[a] for a in letters)
    return len(rows), len(bad)



def main(full):
    rng = Random(13913)
    w = tuple(map(int, "01213230"))
    pairs = shortest(w)
    miss = [{i for i, (_, _, free) in enumerate(pairs) if set(row) <= free}
            for row in product(*[[j for j in range(8) if w[j] == a] for a in range(4)])]
    assert len(pairs) == 7 and len(miss) == 16
    assert [max(len(set.union(*c)) for c in combinations(miss, k))
            for k in range(1, 5)] == [2, 4, 6, 7]
    n = 10 if full else 7
    hist = Counter()
    for w in words(n):
        hist[check(w, len(w) <= (9 if full else 7))[0]] += 1
    print(sum(hist.values()), sorted(hist.items()), flush=True)
    for _ in range(500 if full else 50):
        k = rng.randrange(1, 9)
        w = list(range(k)) + [rng.randrange(k) for _ in range(rng.randrange(21))]
        rng.shuffle(w)
        w = tuple(w)
        a = check(w)
        b = check(tuple(k-1-x for x in reversed(w)))
        assert a[1] == b[1]
        z = (k,) + sum(((x,k) for x in w), ())
        assert check(z, False)[1] == a[1]
    for h in range(1, 9):
        for d in range(1, 5):
            u = tuple(range(1, d))
            w = u+((0,)+u)*h+(d,)+u+((0,)+u)*(h+3)
            check(w, len(w)<30)
    print("sharp example, random reversal, relabeling, padding and 32 chains passed")


if __name__ == '__main__':
    main('--extended' in sys.argv)
