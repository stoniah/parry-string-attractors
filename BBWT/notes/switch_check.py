"""Exhaustive matrix/vector tests and a direct audit of the probe argument."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

from bijective_check import duval, runs
from edit_window_check import cyclic_rows
from switch import encode, marker, MARK, HEAD

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import reference


def col(factors):
    return ''.join(c for _, c in cyclic_rows(factors))


def audit_probe(k, i, factors, changed, expected):
    """Classify every added rotation, independently of the predicted counts."""
    p = marker(k, i)
    dummy = marker(k, i, True)
    at = 2*(k-i)-1
    assert factors[at-1:at+1] == [dummy]*2
    assert changed == factors[:at]+[p]+factors[at+1:]
    start = sum(map(len, changed[:at]))
    guard = sum(map(len, changed[:-1]))
    first = guard+7+i*(1+2*len(p))+1
    assert ''.join(changed)[first:first+2*len(p)] == p*2
    rows = cyclic_rows(changed)
    rank = {j: t for t, (j, _) in enumerate(rows)}
    for d in range(len(p)):
        j = rank[start+d]
        assert 0 < j < len(rows)-1
        left, right = rows[j-1], rows[j+1]
        assert left[0] == first+d
        assert left[1] == (p[d-1] if d else '0')
        assert rows[j][1] == p[d-1]
        if d == 0:
            assert right[1] == str(1-expected)
    # Deleting just one copy of a repeated Lyndon factor preserves runs.
    assert runs(col(factors)) == runs(col(factors[:at]+factors[at+1:]))


def verify(m, vectors, stats, exact=False, inspect=False):
    k, h = len(m), len(m[0])
    a, b = encode(m), encode(m, True)
    assert a.text.count(HEAD) == a.before-sum(map(sum, m))
    cur = [list(a.text), list(b.text)]
    old = [0]*h
    counts = [sum(row) for row in m]
    for v in vectors:
        prod = [sum(x*y for x, y in zip(v, row)) for row in m]
        yes = [int(x > 0) for x in prod]
        for j, encoding in enumerate((a, b)):
            for pos, c in encoding.changes(old, v):
                assert cur[j][pos] != c
                cur[j][pos] = c
            assert ''.join(cur[j]) == encoding.state(v)
        old = v
        s, t = map(''.join, cur)
        factors = duval(s)
        assert len(factors) == sum(1 if bit else k+1 for bit in v)+k
        rows = cyclic_rows(factors)
        out = ''.join(c for _, c in rows)
        slots = {i: z for z, (i, _) in enumerate(rows)}
        ones = [i for i, c in enumerate(out) if c == '1']
        assert a.read(out.__getitem__) == yes
        assert a.read_rank(lambda c, end: out[:end].count(c)) == yes
        assert a.read_select(lambda c, z: ones[z]) == prod
        for i in range(k):
            off = a.starts[i]
            assert slots[a.queries[i]] == off+prod[i]
            assert bisect_left(ones, off) == a.before+i
            assert out[off:off+counts[i]+1] == '0'*prod[i]+'1'+'0'*(counts[i]-prod[i])
            assert all(s.startswith(marker(k, i), j) for j, _ in rows[off:off+counts[i]+1])
        assert sum(s.startswith(MARK, j) for j in range(len(s))) == k+sum(counts)
        base = duval(t)
        assert base[2*k:-1] == factors
        seen = []

        def substitute(pos, c):
            assert cur[1][pos] != c
            cur[1][pos] = c

        def read():
            state = ''.join(cur[1])
            f = duval(state)
            r = col(f)
            if seen:
                i = len(seen)-1
                assert state == b.state(v, i)
                if inspect:
                    audit_probe(k, i, base, f, yes[i])
                    stats['probes with neighbors checked'] += 1
            if exact:
                assert reference(state) == r
                stats['independent outputs'] += 1
            seen.append(runs(r))
            return seen[-1]

        if exact:
            assert reference(s) == out
            stats['independent outputs'] += 1
        assert b.read_runs(substitute, read) == yes
        assert ''.join(cur[1]) == t
        stats['matrix-vector pairs'] += 1
        stats['probes'] += k
        stats['max length'] = max(stats['max length'], len(t))
    stats['matrices'] += 1


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    big = parser.parse_args().extended
    stats = Counter()
    for k in range(1, 4):
        for h in range(1, 4):
            if k*h > (9 if big else 6):
                continue
            for z in product((0, 1), repeat=k*h):
                m = [z[i:i+h] for i in range(0, k*h, h)]
                verify(m, product((0, 1), repeat=h), stats,
                       exact=k*h <= 4, inspect=k*h <= 4 or (big and k*h <= 6))
    rng = Random(8801)
    for k, h in [(1, 8), (9, 1), (4, 5), (5, 4)]+([(10, 9), (3, 17)] if big else []):
        for style in [0, 1, None]:
            m = [[rng.randrange(2) if style is None else style for _ in range(h)]
                 for _ in range(k)]
            vectors = [[0]*h, [1]*h, [rng.randrange(2) for _ in range(h)]]
            verify(m, vectors, stats, inspect=k+h < 11)
    print('BBWT switches', dict(stats))


if __name__ == '__main__':
    main()
