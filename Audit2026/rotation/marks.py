"""Literal tests of short-key initialization and compressed mark extraction.
The mock index stores suffix arrays explicitly. Costs here are not index bounds.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import product
from random import Random

stats = Counter()


def majority(votes):
    return min(votes, key=lambda a: (-votes[a], a))


def check(raw):
    t = raw + '$'
    n = len(t)
    doubled = t + t
    sa = sorted(range(n), key=lambda i: t[i:])
    assert sa == sorted(range(n), key=lambda i: doubled[i:i+n])
    isa = [0] * n
    for j, p in enumerate(sa):
        isa[p] = j
    colors = ''.join(t[p-1] for p in sa)
    lf = [isa[p-1] for p in sa]
    stats['texts'] += 1

    # CompSA, §8.5.1. Retain the cyclic lookup keys, truncate occurrence requests.
    if n >= 16:
        keys = sorted({doubled[p:p+16] for p in range(n)})
        start = 0
        for key in keys:
            finite = key[:key.index('$')+1] if '$' in key else key
            occ = [i for i in range(n) if t.startswith(finite, i)]
            assert occ
            if len(finite) < 16:
                assert len(occ) == 1 and key not in t
                stats['empty_literal_requests'] += 1
            ranks = range(start, start + len(occ))
            assert min(sa[i] for i in ranks) == min(occ)
            for i in ranks:
                assert doubled[sa[i]:sa[i]+16] == key
            start += len(occ)
        assert start == n
        stats['tables'] += 1

    runs = []

    def bisect_runs(lo, hi):
        stats['nodes'] += 1
        if colors[lo] == colors[hi]:
            if lf[hi] - lf[lo] == hi - lo:
                if runs and runs[-1][2] == colors[lo]:
                    lo = runs.pop()[0]
                runs.append((lo, hi + 1, colors[hi]))
                return
            stats['endpoint_only_failures'] += 1
        mid = (lo + hi) // 2
        bisect_runs(lo, mid)
        bisect_runs(mid + 1, hi)

    before = stats['nodes']
    bisect_runs(0, n-1)
    assert stats['nodes'] - before <= 1 + 2 * (len(runs)-1) * (n-1).bit_length()
    assert ''.join(a*(r-l) for l, r, a in runs) == colors
    assert len(runs) == 1 + sum(a != b for a, b in zip(colors, colors[1:]))
    for k in sorted(set(range(1, min(n, 12))) | {n//2, n-1}):
        stats['levels'] += 1
        # Reference uses all cyclic starts, even those crossing the endmarker.
        votes = defaultdict(Counter)
        keys = [doubled[i:i+k] for i in range(n)]
        for p, key in enumerate(keys):
            votes[key][t[p-1]] += 1
        truth = {key: majority(counts) for key, counts in votes.items()}
        expected = {p for p, key in enumerate(keys) if t[p-1] != truth[key]}

        # Index side only examines internal changes, counting by intersections.
        ordinary = [t[p:p+k] for p in sa]
        mixed = set()
        for i, _, _ in runs[1:]:
            w = ordinary[i]
            if ordinary[i-1] == w:
                assert len(w) == k and '$' not in w
                mixed.add((bisect_left(ordinary, w), bisect_right(ordinary, w)))
        reported, table = set(), {}
        cursor = cross = 0
        for l, r in sorted(mixed):
            while runs[cursor][1] <= l:
                cursor += 1
            pieces, counts = [], Counter()
            while cursor < len(runs) and runs[cursor][0] < r:
                u, v, col = runs[cursor]
                i, j = max(l, u), min(r, v)
                pieces.append((i, j, col))
                counts[col] += j-i
                cross += 1
                if v >= r:
                    break
                cursor += 1
            default = majority(counts)
            table[ordinary[l]] = default
            for i, j, col in pieces:
                if col != default:
                    reported.update(sa[i:j])
        assert cross <= len(mixed) + len(runs)
        assert reported == expected
        assert all(table.get(keys[p], t[p-1]) == truth[keys[p]] for p in range(n))
        assert len(reported) * k <= n * (n-1).bit_length()
        stats['reports'] += len(reported)
        stats['mixed'] += len(mixed)
    return colors


if __name__ == '__main__':
    for letters, limit in [('ab', 10), ('abc', 6)]:
        for length in range(1, limit + 1):
            for word in product(letters, repeat=length):
                check(''.join(word))
    for motif in ['a', 'ab', 'abb', 'abaacaba', 'bcbdaba', 'aaabaaaa']:
        for length in [15, 16, 17, 64, 129]:
            check((motif * length)[:length])
    rng = Random(7741)
    for _ in range(140):
        letters = 'abcdef'[:rng.randint(2, 6)]
        word = ''.join(rng.choices(letters, k=rng.randint(15, 220)))
        # Increasing relabeling preserves both the ordering and all tie breaks.
        assert check(word).upper() == check(word.upper())
    assert stats['empty_literal_requests'] == 15 * stats['tables']
    assert stats['endpoint_only_failures']
    print(dict(stats))
