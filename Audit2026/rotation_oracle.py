"""Independent finite tests for both rotation sweeps and the substring index.

Argument: path to the BBWT/notes under test. Run with assertions enabled.
The oracle uses finite suffix peeling, explicit common periods, and direct
sorting. It never consults index data to form an expected answer.
"""
from collections import Counter
from functools import cmp_to_key
from itertools import product, groupby
from math import lcm
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch


def factors(w, offset=0):
    out = []
    end = len(w)
    while end:
        i = min(range(end), key=lambda k: w[k:end])
        out.append((offset+i, offset+end))
        end = i
    return out[::-1]


def key(w, row):
    i, l, r = row
    return w[i:r]+w[l:i]


def compare(a, b):
    d = lcm(len(a), len(b))
    x, y = a*(d//len(a)), b*(d//len(b))
    return (x > y)-(x < y)


def rows(w, blocks):
    a = [(key(w, (i, l, r)), i) for l, r in blocks for i in range(l, r)]
    return sorted(a, key=cmp_to_key(lambda x, y: compare(x[0], y[0])))


def runs(a):
    return sum(1 for _ in groupby(p[-1] for p, _ in a))


def below(a, q):
    return sum(compare(p, q) < 0 for p, _ in a)


def direct(w):
    return [runs(rows(t, factors(t))) for i in range(len(w)) if (t := w[i:]+w[:i])]


seed = 20261231
rng = Random(seed)
stats = Counter()


def examples():
    for alphabet, stop in [('ab', 7), ('abc', 4)]:
        for n in range(1, stop+1):
            for letters in product(alphabet, repeat=n):
                yield ''.join(letters), True
    for w in ['aaabaaac', 'aaabaabaaabaabb', 'aababb', 'a'*90+'b',
              'ab'*36+'ac'+'ab'*17, 'abc'*29, 'baaba'*13, 'a'*81,
              ''.join(chr(900+i) for i in range(75)),
              ''.join(chr(100+(i & -i).bit_length()) for i in range(1, 129))]:
        yield w, False
    for _ in range(36):
        n = rng.randrange(18, 83)
        yield ''.join(rng.choices('abcaβΩ'[:rng.randrange(2, 7)], k=n)), False


def check_word(w, small):
    n = len(w)
    want = direct(w)
    for f in (slow.profile, fast.profile):
        for kwargs in [{}, dict(budget=1, depth=n+7), dict(budget=5*n, depth=2)]:
            assert f(w, **kwargs) == want, (w, f, kwargs, want)
        cut = rng.randrange(n)
        assert f(w[cut:]+w[:cut]) == want[cut:]+want[:cut]
        assert f(tuple(3*ord(x)+17 for x in w)) == want
    stats['words'] += 1
    stats['rotations'] += n
    idx = fast.TextIndex(w)
    by_cut = [factors(w[t:], t) for t in range(n)]
    actual = list(fast.lifetimes(idx.idx))
    assert len(actual) == n
    for t, a in enumerate(by_cut):
        assert sorted((l, r) for b, e, l, r in actual if b <= t < e) == a
        for l, r in a:
            assert idx._owner(t, r-1) == (r-1, l, r)
    assert idx.cost <= sum(i.bit_count() for i in range(n+1))
    stats['lifetimes'] += n
    intervals = [(l, r) for l in range(n) for r in range(l+1, n+1)]
    for l, r in intervals if small else [(0, n), (0, n-1)]+rng.choices(intervals, k=5):
        a = rows(w, factors(w[l:r], l))
        emit = [p[-1] for p, i in a]
        view = idx.fragment(l, r)
        for j in range(len(a)) if small else sorted({0, r-l-1, rng.randrange(r-l)}):
            p, i = a[j]
            assert compare(key(w, view.key_at(j)), p) == 0
            assert view.row_rank(i) == below(a, p)
            assert view.access(j) == p[-1]
            assert view.select(p[-1], emit[:j].count(p[-1])) == j
            assert view.rank(p[-1], j+1) == emit[:j+1].count(p[-1])
            stats['slots'] += 1
        assert view.rank('!', r-l) == 0
        stats['views'] += 1
    queries = [(i, l, r) for l, r in intervals for i in range(l, r)] if small else [
        (rng.randrange(l, r), l, r) for l, r in rng.choices(intervals, k=16)]
    targets = intervals if small else rng.choices(intervals, k=16)+[(0, n)]
    for q in queries:
        prep = idx.idx.prepare(q)
        p = key(w, q)
        for l, r in targets:
            want = sum(compare(key(w, (i, l, r)), p) < 0 for i in range(l, r))
            assert idx.idx.rank((l, r), prep) == want, (w, q, l, r)
            stats['interval ranks'] += 1


def arbitrary():
    for n in range(4, 80):
        w = ''.join(rng.choices('aaab', k=n))
        blocks = [(i, i+1) for i in range(n)]
        init = blocks[:]
        edits = []
        want = [runs(rows(w, blocks))]
        for step in range(14):
            # Oversized joins/splits, empty edits and disconnected replacements.
            if step == 0:
                old, new = blocks[:], [(0, n)]
            elif step == 1:
                old, new = blocks[:], init[:]
            else:
                old = [x for x in blocks if rng.randrange(3) == 0]
                new = []
                for l, r in old:
                    if new and new[-1][1] == l and rng.randrange(2):
                        l = new.pop()[0]
                    if r-l > 1 and rng.randrange(2):
                        k = rng.randrange(l+1, r)
                        new.append((l, k))
                        l = k
                    new.append((l, r))
            blocks = sorted(set(blocks).difference(old).union(new))
            rng.shuffle(old)
            rng.shuffle(new)
            edits.append((old, new))
            want.append(runs(rows(w, blocks)))
        for b, d in [(1, n+1), (12, 1), (100*n, 2)]:
            assert slow.partition_profile(slow.Index(w), init, edits, b, d) == want
        stats['partition states'] += len(want)


def mutants():
    # A strict comparison mutated to include ties.
    def weak_rank(v, q):
        a = rows(v.idx.text, factors(v.idx.text[v.l:v.r], v.l))
        return sum(compare(p, key(v.idx.text, q)) <= 0 for p, _ in a)
    with patch.object(fast.Fragment, 'less', weak_rank):
        assert fast.TextIndex('a').fragment(0, 1).row_rank(0) != 0
    # Dropping the tie offset when transferring from F to L.
    def no_offset(v, j):
        i, l, r = v.key_at(j)
        return v.less((l+(i+1-l) % (r-l), l, r))
    with patch.object(fast.Fragment, '_psi', no_offset):
        assert fast.TextIndex('aa').fragment(0, 2).select('a', 1) != 1
    # At cut five wrongly reuse position one's descriptor from cut four.
    w = 'aababb'
    idx = slow.Index(w)
    init, edits = slow.transitions(idx)

    def stale(t, i):
        blocks = factors(w[:t])+factors(w[t:], t)
        q = next((i, l, r) for l, r in blocks if l <= i < r)
        if t == 5 and i == 1:
            q = (1, 0, 3)
        return below(rows(w, blocks), key(w, q))
    assert slow.partition_profile(idx, init, edits, 100, 2, rank_at=stale)[5] == 5
    assert direct(w)[5] == 3
    stats['mutants caught'] = 3


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/'BBWT/notes'
    sys.path.insert(0, str(source.resolve()))
    import optimal as slow
    import rotation_index as fast
    print(sys.version.split()[0], 'seed', seed, flush=True)
    for word, small in examples():
        check_word(word, small)
    arbitrary()
    print('before mutations', dict(stats), flush=True)
    mutants()
    print(dict(stats))
