"""Independent finite tests for linear recognition and the grammar enumeration."""
from argparse import ArgumentParser
from collections import Counter
from itertools import groupby, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Sturmian.extrema import words
from Transversals.check import grammar
from Transversals.fast import recognize
from Transversals.linear import Failure, Grammar, certify, certify_dense
from Transversals.runs import recognize_runs, inflation_counts
from Transversals.shapes import counts, shapes, table, quaternary, normalized
from Transversals.transversals import all_work, canonical, binary, ternary


def verify(w, cert):
    if isinstance(cert, Grammar):
        ids = canonical(w)
        freq = Counter(ids)
        assert len(cert.rules) == len(freq)
        assert 0 <= cert.root < len(freq) if ids else cert.root == -1
        for x, (left, right, power) in enumerate(cert.rules):
            assert 1 <= power <= len(w) and (power == 1 or left == right)
            for y in (left, right):
                assert y == -1 or (0 <= y < len(freq) and (freq[x], x) < (freq[y], y))
        # Strict rank makes expansion acyclic. Equality ensures reachability.
        assert tuple(cert.expand()) == ids
        return True
    assert 0 <= cert.start < cert.stop <= len(w)
    assert len(cert.marks) == len(set(w))
    assert all(0 <= p < len(w) for p in cert.marks)
    assert tuple(w[p] for p in cert.marks) == tuple(dict.fromkeys(w))
    t = w[cert.start:cert.stop]
    for i in range(len(w)-len(t)+1):
        if w[i:i+len(t)] == t:
            assert not any(i <= p < i+len(t) for p in cert.marks), (w, cert)
    return False


def direct(w):
    """Literal test. Check that each factor covers a whole letter class."""
    occ = Counter(w)
    cover = {}
    for i in range(len(w)):
        for j in range(i+1, len(w)+1):
            cover.setdefault(w[i:j], set()).update(range(i, j))
    for group in cover.values():
        hits = Counter(w[i] for i in group)
        if not any(hits[x] == occ[x] for x in hits):
            return False
    return True


def postorder(rules, root):
    """Assign reference numbers independently of the shape generator."""
    order = {-1: -1}
    out = []

    def visit(i):
        if i not in order:
            l, r, p = rules[i]
            row = (visit(l),) if p > 1 else (visit(l), visit(r))
            order[i] = len(out)
            out.append(row)
        return order[i]
    visit(root)
    return tuple(out)


def brute_shapes(k):
    """Generate all topological labelings, then identify equal ordered DAGs."""
    def visit(rows):
        if len(rows) == k:
            key = postorder(rows, k-1)
            if len(key) == k and normalized(key):
                yield key
            return
        prev = range(-1, len(rows))
        for x in prev:
            yield from visit(rows+[(x, x, 2)])
        for x, y in product(prev, repeat=2):
            yield from visit(rows+[(x, y, 1)])

    return set(visit([]))


def roundtrip(row, ds):
    """Check that the canonical parser recovers a given shape AND parameters."""
    rules = []
    it = iter(ds)
    for r in row:
        if len(r) == 1:
            rules.append((r[0], r[0], next(it)-1))
        else:
            rules.append((*r, 1))
    w = tuple(Grammar(tuple(rules), len(rules)-1).expand())
    c = certify(w)
    assert isinstance(c, Grammar)
    assert postorder(c.rules, c.root) == row
    lab = {}
    for x in w:
        lab.setdefault(x, len(lab))
    for i, (l, r, p) in enumerate(rules):
        assert c.rules[lab[i]] == (lab.get(l, -1), lab.get(r, -1), p)


def run(extended):
    total = valid = 0
    assert all_work((float('nan'),))
    for w, bad in [('abab', Failure(0, 1, (-2, -1))),
                   ('ab', Grammar(((-1, -1, 1), (0, -1, 1)), 1))]:
        try:
            verify(w, bad)
        except AssertionError:
            continue
        raise AssertionError('malformed certificate accepted')
    assert certify_dense(()) == Grammar((), -1)
    for k, lim in [(1, 15), (2, 15), (3, 11), (4, 10), (5, 9)]:
        for n in range(k, (lim if extended else min(lim, 7))+1):
            for w in words(n, k):
                yes = verify(w, certify_dense(w))
                runs = [(x, len(list(g))) for x, g in groupby(w)]
                assert yes == direct(w) == recognize_runs(runs), w
                total += 1
                valid += yes
    print('Literal word checks', total, 'accepted', valid, flush=True)

    for k, limit in [(1, 10), (2, 120), (3, 64), (4, 60), (5, 18), (6, 12)]:
        if not extended and k > 4:
            continue
        if not extended:
            limit = 9
        hist = counts(k, limit)
        other = grammar(k, limit)
        assert hist == Counter({n: len(v) for n, v in other.items()})
        for n in range(k, limit+1):
            if k in (2, 3, 4):
                assert hist[n] == {2: binary, 3: ternary, 4: quaternary}[k](n)
        print('Grammar counts', k, limit, sum(hist.values()), flush=True)

    inflated = 0
    for s in ('a', 'ab', 'abc', 'abcd', 'abac', 'abcab', 'abacaba', 'aba', 'abab'):
        symbols = sorted(set(s))
        bound = 7 if extended else 3
        hist = [0]*(bound+1)
        for sizes in product(range(1, bound+2), repeat=len(symbols)):
            scale = dict(zip(symbols, sizes))
            w = ''.join(c*scale[c] for c in s)
            if len(w)-len(s) <= bound:
                hist[len(w)-len(s)] += direct(w)
                inflated += 1
        assert hist == inflation_counts(s, bound)
    assert recognize_runs([('a', 10**80), ('b', 1), ('a', 10**80)])
    print('Inflation counts', inflated, flush=True)
    rng = Random(621894)
    rounds = 0
    for k in range(1, 6 if extended else 5):
        rows = list(shapes(k))
        assert len(rows) == len(set(rows))
        assert set(rows) == brute_shapes(k)
        for row in rows:
            t = sum(len(r) == 1 for r in row)
            for _ in range(2 if extended else 1):
                roundtrip(row, [rng.randrange(3, 7) for _ in range(t)])
                rounds += 1
    assert len(table()) == 44 and sum(c for _, c in table()) == 232
    print('Shape round trips', rounds, flush=True)
    if extended:
        freq = counts(4, 500)
        for n in range(1, 501):
            assert freq[n] == quaternary(n), n
        for _ in range(5000):
            k = rng.randrange(1, 80)
            w = tuple(rng.randrange(k) for _ in range(rng.randrange(200)))
            assert verify(w, certify(w)) == recognize(w)
        for w in (range(100000), [1]*100000, [0, 1]*50000+[0]):
            assert verify(w, certify(w))
        bad = tuple(range(50000))+tuple(range(49999, -1, -1))
        assert not verify(bad, certify_dense(bad))
        print('Quaternary formula through 500 and additional certificate checks', 5004)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    run(parser.parse_args().extended)
