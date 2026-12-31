"""Check the real append state against literal factor masks."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.online import PrefixFailures
from Transversals.rare import from_records, from_cdawg, with_frequencies
from Transversals.rare_check import graph


def check(w, cdawg=False):
    index = PrefixFailures()
    assert index.shortest() is None and index.marks() is None
    for x in w:
        answer = index.append(x)
    rows, counts = {}, {}
    for i in range(len(w)):
        for j in range(i+1, len(w)+1):
            t = w[i:j]
            old = rows.get(t, (i, j, 0))
            rows[t] = (old[0], old[1], old[2] | ((1 << j)-(1 << i)))
            counts[t] = counts.get(t, 0)+1
    masks = [rows[(x,)][2] for x in set(w)]
    bad = {t for t, (_, _, mask) in rows.items() if all(m & ~mask for m in masks)}
    rare = [(t[0], t[-1], counts[t[:-1]], n) for t, n in counts.items()
            if len(t) > 1 and n < min(counts[t[:-1]], counts[t[1:]])]
    assert from_records(len(set(w)), rare+rare[::-1]) == (not bad)
    assert with_frequencies([w.count(a) for a in range(len(set(w)))], rare) == (not bad)
    if cdawg:
        assert from_cdawg(*graph(w)) == (not bad)
    marks = index.marks()
    if not bad:
        assert answer is None and marks is None
        return
    t = min(bad, key=lambda a: (len(a), rows[a][0]))
    i, j, mask = rows[t]
    assert answer == (i, j, counts[t]) == index.shortest(), (w, t, answer)
    assert all(0 <= i < len(w) and not (1 << i & mask) for i in marks), (w, marks)
    assert tuple(w[i] for i in marks) == tuple(dict.fromkeys(w))


def visit(w, k, limit):
    if len(w) == limit:
        return 0
    total = 0
    for a in range(k+1):
        v = w+(a,)
        check(v, len(v) <= 8)
        total += 1+visit(v, max(k, a+1), limit)
    return total


def toggles(p):
    # Euler tour of all p^2 ordered pairs, loops included.
    nxt = [0]*p
    stack, path = [0], []
    while stack:
        x = stack[-1]
        if nxt[x] < p:
            stack.append(nxt[x])
            nxt[x] += 1
        else:
            path.append(stack.pop())
    assert len(set(zip(path, path[1:]))) == p*p
    a, b = p, p+1
    w = (b, a, b)+sum(((x, a, b) for x in path), ())
    index = PrefixFailures()
    for x in w:
        index.append(x)
    for i in range(6):
        hit = {}
        for j in range(len(w)):
            for h in range(j+1, min(len(w), j+4)+1):
                t = w[j:h]
                hit[t] = hit.get(t, 0) | ((1 << h)-(1 << j))
        bad = {t for t, m in hit.items() if all(hit[(x,)] & ~m for x in set(w))}
        for x, y in product(range(p), repeat=2):
            t = (x, a, b, y)
            assert t in bad
            assert any(t[j:h] in bad for j in range(4) for h in range(j+1, 5)
                       if h-j < 4) == bool(i % 2)
        assert index.shortest()[1]-index.shortest()[0] == min(map(len, bad))
        w += (a if not i % 2 else b,)
        index.append(w[-1])


def main(extended):
    print('prefixes', visit((), 0, 10 if extended else 7), flush=True)
    rng = Random(61129)
    for _ in range(1000 if extended else 100):
        k = rng.randrange(1, 9)
        v = tuple(rng.randrange(k) for _ in range(rng.randrange(1, 65)))
        for w in (v, v[::-1]):
            ren = {}
            check(tuple(ren.setdefault(x, len(ren)) for x in w))
    for p in range(3, 14 if extended else 6):
        toggles(p)
    for w in ('a'*90+'b'+'a'*45, 'abac'*20+'babc', 'aaba', 'aaaba', 'aaaaabaaba',
              'abc'*30+'ac'+'bc'*10, 'aaabaaaa', 'aaaabacada', 'aaaaaaaa'+'ba'):
        labels = {}
        w = tuple(labels.setdefault(x, len(labels)) for x in w)
        for t in range(1, len(w)+1):
            check(w[:t])
    n = 40000 if extended else 1000
    index = PrefixFailures()
    for j in range(n):
        assert index.append(j) is None
    for j in range(n):
        r = index.append(j)
        assert r == (None if j < n-1 else (n-1, n+1, 1))
    print('random, reversals, toggles, chains, long contexts passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
