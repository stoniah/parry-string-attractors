"""Direct tests of minimal missed factors, independent of the row reduction."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis import basis, basis_dense, shortest, shortest_dense, _suffix_array
from Transversals.basis_extrema import count_bound, most, longest
from Transversals.linear import Grammar, certify


def words(n, w=(), k=0):
    if len(w) == n:
        yield w
        return
    for a in range(k+1):
        yield from words(n, w+(a,), max(k, a+1))


def rare_test(w, copies, groups):
    """Use only the frequencies of occurring minimal rare words and their prefixes."""
    losses = defaultdict(list)
    rare = set()
    for t, starts in copies.items():
        if len(t) == 1:
            continue
        left = len(copies[t[:-1]])
        right = len(copies[t[1:]])
        if len(starts) < min(left, right):
            rare.add(t)
            losses[t[0]].append(left-len(starts))
    assert all(w[i:j] in rare for (i, j), *_ in groups)
    diagonal = all(t[0] == t[-1] for t in rare)
    balanced = all((len(row)+1)*max(row) <= len(copies[(a,)])
                   for a, row in losses.items())
    assert (diagonal and balanced) == (not groups), w
    if not groups:
        for a, row in losses.items():
            assert len(set(row)) == 1 and (len(row)+1)*row[0] == len(copies[(a,)])
        grammar = certify(w)
        assert isinstance(grammar, Grammar)
        assert len(rare) == sum(p-1 for _, _, p in grammar.rules)


def oracle(w, direct):
    letters = defaultdict(int)
    copies = defaultdict(list)
    cover = defaultdict(int)
    for i, x in enumerate(w):
        letters[x] |= 1 << i
        for j in range(i+1, len(w)+1):
            t = w[i:j]
            copies[t].append((i, j))
            cover[t] |= (1 << j)-(1 << i)
    bad = {t for t, m in cover.items() if all(m & c != c for c in letters.values())}
    if direct:
        choices = product(*([i for i, x in enumerate(w) if x == a] for a in letters))
        missed = set()
        for marks in choices:
            missed.update(t for t, intervals in copies.items()
                          if all(not (i <= p < j) for i, j in intervals for p in marks))
        assert missed == bad
    groups = sorted(tuple(copies[t]) for t in bad if not any(
        t[i:j] in bad for i in range(len(t)) for j in range(i+1, len(t)+1)
        if j-i < len(t)))
    rare_test(w, copies, groups)
    return groups


def structure(w, groups):
    f = Counter(w)
    pairs = set()
    seen = []
    for g in groups:
        a, b = g[0]
        t = w[a:b]
        x, y = t[0], t[-1]
        assert (x, y) not in pairs and 2*len(t) <= len(w)-len(f)+2
        assert min(f[x], f[y]) >= 2 and (x != y or f[x] >= 3)
        pairs.add((x, y))
        if x != y:
            assert all(f[z] > max(f[x], f[y]) for z in t[1:-1])
            assert all(w[i:i+len(t)-1] == t[:-1] for i, c in enumerate(w) if c == x)
            assert all(i+2 >= len(t) and w[i+2-len(t):i+1] == t[1:]
                       for i, c in enumerate(w) if c == y)
        for i, j in g:
            assert w[i:j] == t
            assert all(min(j, v)-max(i, u) <= 1 for u, v in seen)
        seen.extend(g)
    assert len(groups) <= count_bound(len(w), len(f))
    assert len(seen) <= max(0, len(w)-1)
    assert sum(j-i for (i, j), *_ in groups) <= max(0, 2*len(w)-2)


def test(w, direct=False):
    for v in (w, w[::-1]):
        s = [x+1 for x in v]
        assert _suffix_array(s) == sorted(range(len(v)), key=lambda i: v[i:])
    groups = basis_dense(w)
    assert groups == oracle(w, direct), (w, groups)
    structure(w, groups)
    proof = shortest_dense(w)
    if not groups:
        assert proof is None
        return
    g = min(groups, key=lambda a: a[0][1]-a[0][0])
    assert (proof.start, proof.stop) == g[0]
    assert [w[i] for i in proof.marks] == sorted(set(w))
    assert all(not (i <= p < j) for i, j in g for p in proof.marks)


def main(extended):
    nwords = 0
    for n in range(11 if extended else 8):
        for w in words(n):
            test(w, n <= 7)
            nwords += 1
    print(f'{nwords} words up to renaming, explicit transversals through length 7', flush=True)
    rng = Random(4589)
    count = 2000 if extended else 150
    for _ in range(count):
        n = rng.randrange(2, 45)
        k = rng.randrange(1, n+1)
        alphabet = rng.sample(range(n), k)
        w = tuple(rng.choice(alphabet) for _ in range(n))
        test(w)
        assert basis(w) == basis_dense(w)
    for n in range(1, 101 if extended else 28):
        for k in range(1, n+1):
            w = most(n, k)
            assert len(w) == n and len(set(w)) == k
            groups = basis_dense(w)
            assert len(groups) == count_bound(n, k), (n, k, w)
            if groups:
                w = longest(n, k)
                assert len(w) == n and len(set(w)) == k
                h = (n-k+2)//2
                assert basis_dense(w) == [tuple((i, i+h) for i in range(1+(n-k) % 2))]
    for k in (3, 4, 5, 25, 50):
        for n in (k*k, k*k+1, 2*k*k):
            assert len(basis_dense(most(n, k))) == min(n-1, k*k)
    size = 20000 if extended else 1500
    for w in ('a'*size, 'ab'*size, list(range(size))*2, 'ab'*size+'cab'*(size//3),
              'a'*size+'ba'*size, 'a'*size+'b'+'a'*(size//2)):
        groups = basis(w)
        assert bool(groups) != isinstance(certify(w), Grammar)
        proof = shortest(w)
        if proof:
            assert {w[p] for p in proof.marks} == set(w)
            g = min(groups, key=lambda a: a[0][1]-a[0][0])
            assert all(not (i <= p < j) for i, j in g for p in proof.marks)
    print(f'{count} random words, sharp examples and six long inputs passed')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
