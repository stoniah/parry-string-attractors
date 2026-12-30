"""Independent finite checks for the all-rotation run profile and rank oracle."""
from argparse import ArgumentParser
from bisect import bisect_left
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cycle_rank import Index
from optimal import optimal, partition_profile, profile
from transform import bbwt
from verify import reference


def words(sigma, limit):
    for n in range(1, limit+1):
        for letters in product('abcd'[:sigma], repeat=n):
            yield ''.join(letters)


def runs(w):
    return int(bool(w))+sum(x != y for x, y in zip(w, w[1:]))


def explicit(w, f):
    return [runs(f(w[i:]+w[:i])) for i in range(len(w))]


def ranks(w, rng=None):
    idx = Index(w)
    n = len(w)

    def literal(i, l, r):
        return ((w[i:r]+w[l:i])*(2*n//(r-l)+1))[:2*n]

    intervals = [(l, r) for l in range(n) for r in range(l+1, n+1)]
    if rng is None:
        queries = [(i, l, r) for l, r in intervals for i in range(l, r)]
    else:
        queries = [(rng.randrange(l, r), l, r) for l, r in rng.choices(intervals, k=15)]
        intervals = rng.choices(intervals, k=12)+[(0, n)]
    targets = [sorted(literal(i, l, r) for i in range(l, r)) for l, r in intervals]
    for q in queries:
        query, key = idx.prepare(q), literal(*q)
        for t, ordered in zip(intervals, targets):
            expected = bisect_left(ordered, key)
            actual = idx.rank(t, query)
            assert actual == expected, (w, q, t, actual, expected)
    return len(queries)*len(targets)


def check(w, small=True, stress=False):
    expected = explicit(w, reference if small else bbwt)
    actual = profile(w)
    assert expected == actual, (w, expected, actual)
    if small:
        assert expected == explicit(w, bbwt)
    if stress:
        for budget, depth in [(4*len(w)+1, 1), (3, 2), (1, len(w)+1)]:
            actual = profile(w, budget, depth)
            assert expected == actual, (w, budget, depth, expected, actual)
    return len(w)


def challenges():
    for m in [5, 13, 30, 67, 110]:
        yield 'a'*m+'b'+'a'*(m-1)+'c'
        yield 'ab'*m+'ac'
        yield 'a'+'ba'*m+'b'
        yield 'c'*m+'a'*m+'b'*m
        yield 'a'+'b'*m+'c'
        yield 'z'+''.join(chr(1000+i) for i in reversed(range(m)))+chr(3000)
        yield ('b'+'a'*m+'c')*3
        yield 'a'*m
    a, b = 'a', 'ab'
    for _ in range(11):
        yield b
        a, b = b, b+a


def partitions(trials):
    """Arbitrary interval replacements. Include imprimitive and equal cycles."""
    rng = Random(391480)
    checked = 0
    for _ in range(trials):
        n = rng.randint(2, 55)
        motif = ''.join(rng.choices('abc'[:rng.randint(1, 3)], k=rng.randint(1, n)))
        text = (motif*n)[:n]
        idx = Index(text)

        def score(parts):
            rows = []
            for l, r in parts:
                for i in range(l, r):
                    word = text[i:r]+text[l:i]
                    rows.append(((word*(2*n//len(word)+1))[:2*n], word[-1]))
            return runs(''.join(x for _, x in sorted(rows)))

        def intervals(l, r):
            cuts = [l]+[i for i in range(l+1, r) if rng.random() < 0.18]+[r]
            return list(zip(cuts, cuts[1:]))

        parts = initial = intervals(0, n)
        edits = []
        expected = [score(parts)]
        for t in range(24):
            removed, added = [], []
            if t % 8:
                for j, (l, r) in enumerate(parts):
                    if rng.random() < 0.35:
                        removed.append((l, r))
                        added.extend(intervals(l, r))
                parts = sorted([p for p in parts if p not in removed]+added)
            else:
                removed = parts
                parts = added = intervals(0, n)
            edits.append((removed, added))
            expected.append(score(parts))
        for budget, depth in [(None, None), (10000, 2)]:
            actual = partition_profile(idx, initial, edits, budget, depth)
            assert actual == expected, (text, initial, edits, actual, expected)
        checked += len(expected)
    print('arbitrary partition states', checked, flush=True)


def main(extended):
    rng = Random(860312)
    assert optimal('') == (0, 0)
    assert profile('banana') == [4, 3, 5, 4, 5, 3] and optimal('banana') == (1, 3)
    example = 'aaabaabaaabaabb'
    assert profile(example) == explicit(example, reference)
    assert optimal(example) == (14, 3)
    # Regression cases for stale full keys, boundary updates and tied ranks.
    for w in ('aababb', 'aaab', 'aab', 'aabbab', 'aaaabaab'):
        assert profile(w, budget=100, depth=2) == explicit(w, reference)
    partitions(120 if extended else 8)
    count = sum(ranks(w) for w in words(2, 6 if extended else 4))
    print('exhaustive strict ranks', count, flush=True)
    total = shifts = 0
    limits = [(2, 11), (3, 8), (4, 6)] if extended else [(2, 7), (3, 4)]
    for sigma, limit in limits:
        for w in words(sigma, limit):
            shifts += check(w, stress=extended or len(w) <= 5)
            total += 1
        print('exhaustive profiles cumulative', total, shifts, flush=True)
    trials = 0
    for _ in range(250 if extended else 12):
        n = rng.randint(8, 130 if extended else 35)
        s = ''.join(rng.choices('abcd'[:rng.randint(1, 4)], k=rng.randint(1, n)))
        w = (s*n)[:n]
        trials += ranks(w, rng)
        check(w, small=n <= 50, stress=n <= 27)
    print('seeded ranks', trials, flush=True)
    if extended:
        tests = list(challenges())
        for w in tests:
            check(w, small=False)
        print('families', len(tests), 'maximum length', max(map(len, tests)), flush=True)
        for w in ('a'*2048, 'ab'*1024, 'aba'*512):
            # Check one representative for each input rotation in the short period.
            step = len(w)//512
            truth = [runs(bbwt(w[j:]+w[:j])) for j in range(step)]
            assert profile(w) == truth*512
            print('long power', len(w), truth, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p = ArgumentParser()
    p.add_argument('--extended', action='store_true')
    main(p.parse_args().extended)
