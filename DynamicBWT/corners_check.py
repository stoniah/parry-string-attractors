"""Independent suffix sorting and explicit factor sets for corners.md."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from random import Random

from corners import (curvature, join_changes, minimum_length, predicted,
                     rectangles, witness, word_profile)
from check import family


def sorted_profile(s):
    """Prefix doubling followed by Kasai. No marker or tree assumptions."""
    n = len(s)
    order = list(range(n))
    rank = [int(c) for c in s]
    step = 1
    while step < n:
        def key(i):
            return rank[i], rank[i+step] if i+step < n else -1
        order.sort(key=key)
        new = [0]*n
        for r in range(1, n):
            i, j = order[r-1], order[r]
            new[j] = new[i]+(key(i) != key(j))
        rank = new
        if rank[order[-1]] == n-1:
            break
        step *= 2
    hist = [0]*(n+1)
    deep = set()
    k = 0
    for i in range(n):
        pos = rank[i] if n > 1 else 0
        if not pos:
            k = 0
            continue
        j = order[pos-1]
        while i+k < n and j+k < n and s[i+k] == s[j+k]:
            k += 1
        hist[k] += 1
        if not i or not j or s[i-1] != s[j-1]:
            deep.add(k)
        k = max(0, k-1)
    out = [0]*(n+3)
    duplicates = 0
    for j in range(n, 0, -1):
        duplicates += hist[j]
        out[j] = n-j+1-duplicates
    return out, deep


def static(extra):
    for b in range(3, 7 if extra else 6):
        base = minimum_length(b)
        for size in ([base, minimum_length(b+1)-3] if b < 5 else [base]):
            s = witness(b, size)
            assert len(s) == size
            profile, depths = sorted_profile(s)
            start, expected = predicted(b, size)
            actual = {j: t for j, t in curvature(profile).items() if start <= j <= size}
            assert actual == expected, (b, size, list((actual.items()-expected.items()))[:4])
            neg = {j-1 for j, t in actual.items() if t == -1}
            assert neg <= depths and 3*len(neg) >= b*(1 << b)
            print('static', b, size, 'long changes', len(actual), 'negative', len(neg))


def join(a, b, others, stats, thresholds):
    before = word_profile([a, b, *others])
    after = word_profile([a+b, *others])
    before += [0]*(len(after)-len(before))
    delta = curvature([x-y for x, y in zip(after, before)])
    f = rectangles(a, b, others, direct=True)
    for h in thresholds:
        actual = rectangles(a, b, others, h)
        assert f == actual, (a, b, others, h, f, actual)
        change = join_changes(a, b, others, h, stats)
        assert delta == change, (a, b, others, h, delta, change)
        assert sum(map(abs, delta.values())) <= 4*(len(f)+1)
        stats['scales'] += 1
    stats['joins'] += 1


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    extra = parser.parse_args().extended
    stats = Counter()
    static(extra)
    for alphabet, limit in [('01', 10 if extra else 7), ('012', 6 if extra else 4)]:
        for n in range(1, limit+1):
            for chars in product(alphabet, repeat=n):
                w = ''.join(chars)
                assert word_profile([w]) == sorted_profile(w)[0]
                for i in range(1, n):
                    join(w[:i], w[i:], [], stats, [None, 1, n//2+1])
    rng = Random(878)
    for _ in range(1300 if extra else 250):
        def word():
            s = ''.join(rng.choices('ab', k=rng.randrange(1, 6)))
            return s*rng.randrange(1, 5)+rng.choice(['', 'a', 'c'])
        join(word(), word(), [word(), word()], stats, [None, 2, 4, 7])
    for period in ('a', 'ab', 'aba', 'bcbd'):
        s = period*15
        join('b'+s, s+'c', [s+s, s+'d'], stats, [2, 7, 13, len(s)])
    for h in range(4, 14):
        s, t = family(h)
        i = 3*h+2
        a, b = s[:i], s[i+1:]
        actual = Counter()
        for sign, c in [(-1, '1'), (1, '0')]:
            for changes in (join_changes(a, c, [b]), join_changes(a+c, b)):
                for j, v in changes.items():
                    actual[j] += sign*v
        old, new = word_profile([s]), word_profile([t])
        diff = curvature([v-u for u, v in zip(old, new)])
        assert {k: v for k, v in actual.items() if v} == diff
        assert all(abs(diff[k]) == 1 for k in range(h+4, 3*h))
        # Substitution, deletion and moving that same 1 to the end.
        pad = '1'*(3*h)
        baseline = word_profile([s+pad])
        split = word_profile([a, '1'+b+pad])
        assert all(split[k]-baseline[k] == new[k]-old[k]
                   for k in range(h+3, 3*h+1))
        jump = join_changes(a, '1'+b+pad)
        assert all(jump[k] == -diff[k] for k in range(h+4, 3*h))
        for z in [t+pad, a+b+pad, a+b+pad+'1']:
            values = word_profile([z])
            assert all(values[k]-baseline[k] == new[k]-old[k]
                       for k in range(h+3, 3*h+1))
    print('join corners', dict(stats))


if __name__ == '__main__':
    main()
