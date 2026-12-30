"""Independent check of the direct proof at every depth band.

Group cyclic rows by prefix, erase rows close to cuts and compare the
remaining signed events. This code never plans a BWT edit script.
"""
from collections import Counter, defaultdict
from itertools import product
from math import log2
from random import Random

from corners import curvature, word_profile


def events(entries, h):
    out = Counter()
    seen = {}
    last = None

    def add(x, y, sign):
        i = next((i for i in range(h, 2*h) if x[i] != y[i]), 2*h)
        if i < 2*h:
            out[i+1] += sign

    for w, c, _ in entries:
        if last is not None and last[-1] != c:
            add(last, w, -1)
            if c in seen:
                add(seen[c], w, 1)
        last = w
        seen[c] = w
    return out


def group_data(x, spans, h, stats):
    cycle = x+'$'
    n = len(cycle)
    groups = defaultdict(list)
    far = {i for l, r in spans for i in range(l+1, r-2*h+1)}
    for i in range(n):
        w = cycle[i:]+cycle[:i]
        key = (w*(1+h//n))[:h]
        groups[key].append((w, w[-1], i in far))
    all_events, kept = Counter(), Counter()
    weighted = 0
    for g in groups.values():
        rows = sorted(g)
        old = events(rows, h)
        new = events([row for row in rows if row[-1]], h)
        all_events.update(old)
        kept.update(new)
        a = sum(not flag for _, _, flag in rows)
        b = len(rows)-max(Counter(c for _, c, _ in rows).values())
        cost = sum(abs(old[j]-new[j]) for j in old.keys() | new.keys())
        assert cost <= 20*min(a, b)
        weighted += min(a, b)
        stats['groups'] += 1
        stats['nonzero'] += bool(cost)
    # The extended signed histogram includes no endpoint corrections.
    direct = Counter(curvature(word_profile([x])))
    direct[1] += 1
    direct[n] -= 1
    assert all(all_events[j] == direct[j] for j in range(h+1, 2*h+1))
    # Weighted matching estimate with every near hit charged in its last
    # 2h-letter window. Here spans include only retained pieces.
    pool = min(n, n-len(far)+h*len(spans))
    w = max(1, n//pool)
    assert weighted*h*log2(w+1) <= 2*(n+w*pool)*log2(n)+1e-8
    return {j: v for j, v in kept.items() if v}


def check(x, parts, stats):
    y = ''
    left, right = [], []
    for p in parts:
        if isinstance(p, str):
            y += p
        else:
            l, r = p
            left.append(p)
            right.append((len(y), len(y)+r-l))
            y += x[l:r]
    for h in range(1, 2+max(len(x), len(y))//2):
        assert group_data(x, left, h, stats) == group_data(y, right, h, stats)
        stats['bands'] += 1


def main():
    stats = Counter()
    for n in range(1, 7):
        for letters in product('ab', repeat=n):
            x = ''.join(letters)
            for i in range(n):
                check(x, ([(0, i)] if i else [])+['a' if x[i] == 'b' else 'b']+
                      ([(i+1, n)] if i+1 < n else []), stats)
    rng = Random(231)
    for _ in range(160):
        n = rng.randrange(9, 27)
        x = ''.join(rng.choices('aabc', k=n))
        a, b = sorted(rng.sample(range(1, n), 2))
        check(x, [(a, b), (0, a), 'bb', (b, n)], stats)
    print('depth bands', dict(stats))


if __name__ == '__main__':
    main()
