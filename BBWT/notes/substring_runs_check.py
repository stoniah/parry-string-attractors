"""Independent expansion and structural tests for substring-runs.md."""
from argparse import ArgumentParser
from itertools import chain
from random import Random

from optimal_check import bbwt, reference, runs, words
from substring_runs import RunIndex, Window, batch, delta, finite_rank


def cyclic(w):
    return ''.join(v[-1] for v in sorted(w[i:]+w[:i] for i in range(len(w))))


def audit(x):
    """Expand each sampled rectangle without the persistent trees."""
    for s, (counts, exceptions) in zip(x.cuts, x.samples):
        assert len(exceptions)*(x.depth+1) <= 4*x.n*(2*x.n).bit_length()
        for j, r in enumerate(x.ends):
            if s >= r:
                assert counts[j] == 0
                continue
            slots = sorted(x._slot(s, i) for i in range(s, r))
            view = x._slice(s, r)
            assert all(view.rank(p) == i and view.select(i) == p
                       for i, p in enumerate(slots))
            assert counts[j] == runs(''.join(x.keys[p][1] for p in slots))


def check(w, queries, rng, stress):
    n = len(w)
    queries = list(queries)
    rng.shuffle(queries)
    for mode in ('bbwt', 'circular', 'sentinel'):
        idx = RunIndex(w, mode)
        direct = Window(w, mode)
        if stress:
            audit(direct)
        probes = [idx, direct]
        if stress:
            probes.extend(Window(w, mode, step, depth) for step, depth in
                          [(2*n*n+1, 1), (2*n, 2), (1, 2*n+1)])
        answers = batch(w, queries+[queries[0]], mode)
        assert answers[0] == answers.pop()
        for (l, r), answer in zip(queries, answers):
            v = w[l:r]
            expected = reference(v) if mode == 'bbwt' else cyclic(
                v+('\0' if mode == 'sentinel' else ''))
            if mode == 'sentinel' and stress:
                suffixes = sorted(v[i:] for i in range(len(v)))
                for i in range(l, r):
                    assert finite_rank(direct.parent.idx, l, r, i) == suffixes.index(w[i:r])
            if mode == 'bbwt':
                assert expected == bbwt(v)
            results = [answer]+[x.count(l, r) for x in probes]
            assert all(z == runs(expected) for z in results), (
                w, mode, l, r, expected, results)
    return len(queries)


def faults():
    assert batch('', []) == []
    for f in (lambda: Window(''), lambda: Window('a', depth=0),
              lambda: Window('x', step=0), lambda: Window('x', 'bad'), lambda: RunIndex('').count(0, 1),
              lambda: RunIndex('ab').count(-1, 1), lambda: batch('ab', [(1, 1)]),
              lambda: Window('abc').count(1, 4)):
        try:
            f()
        except (ValueError, IndexError):
            continue
        raise AssertionError('invalid query accepted')


def deltas(n):
    tested = 0
    for w in words(2, n):
        for mask in range(1 << len(w)):
            residual, edges = [], []
            for j, c in enumerate(w):
                if mask >> j & 1:
                    edges.append((len(residual), c))
                else:
                    residual.append(c)
            assert runs(w) == runs(residual)+delta(len(residual), edges, residual.__getitem__)
            tested += 1
    return tested


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    rng = Random(230179)
    faults()
    total = inputs = 0
    for w in chain(words(2, 8 if big else 5), words(3, 5 if big else 3)):
        pairs = [(l, r) for l in range(len(w)) for r in range(l+1, len(w)+1)]
        total += check(w, pairs, rng, True)
        inputs += 1
    print('exhaustive words, intervals per transform, insertion masks:',
          inputs, total, deltas(9 if big else 6))
    cases = ['aaab', 'baabaab', 'aaaabab', 'ababbbabaaba', 'banana', 'mississippi']
    for p in (4, 17, 61) if big else (4, 9):
        cases.extend(['a'*p, 'ab'*p+'ac', 'aaab'*p+'aaac', 'z'+'ab'*p+'a',
                      'a'+'b'*p+'c'+'b'*(p-1)+'a', 'z'*p+'y'*p+'x'*p,
                      ''.join(chr(1000+i) for i in reversed(range(p)))])
    for _ in range(90 if big else 6):
        alphabet = 'abcdefg'[:rng.randint(2, 7)]
        p = rng.randint(1, 32 if big else 7)
        w = list(''.join(rng.choices(alphabet, k=p))*rng.randint(1, 5))
        for _ in range(rng.randint(0, len(w))):
            w[rng.randrange(len(w))] = rng.choice(alphabet)
        cases.append(''.join(w))
    total = 0
    for w in cases:
        n = len(w)
        pairs = [(0, n), (n-1, n), (0, max(1, n-1)), (min(1, n-1), n)]
        for _ in range(18 if big else 4):
            l = rng.randrange(n)
            pairs.append((l, rng.randrange(l+1, n+1)))
        total += check(w, pairs, rng, n <= 35)
        assert batch(w, [(0, n)]) == [runs(reference(w))]
    print('structured and seeded words, queries per transform:', len(cases), total)


if __name__ == '__main__':
    main()
