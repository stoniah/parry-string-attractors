"""Instrument the explicit index. Use PYTHONPATH=. python3 -BP Audit2026/star_cost.py."""
from collections import Counter
from itertools import product
from random import Random

from ExactLength import explicit as index
from ExactLength import stars

stats = Counter()
original_plan = index.plan_rows
original_direct = index._direct
original_sort = index._sorted_events
original_cover = stars._cover
original_merge = stars._combine
original_reduce = stars.reduce_rows
rng = Random(31725)


def mass(rows):
    return sum(len(a)+len(b)+len(f) for a, b, f in rows)


def area(rows):
    return sum(len(a)*len(b)-len(f) for a, b, f in rows)


def cover(edges):
    stats['kernel_calls'] += 1
    stats['kept'] = len(edges)
    stats['kernel_input_sum'] += len(edges)
    return original_cover(edges)


def combine(group, side, *args):
    out = original_merge(group, side, *args)
    assert mass([out]) <= mass(group) and area([out]) <= area(group)
    assert set(out[2]) <= {cell for _, _, f in group for cell in f}
    stats['merge_input'] += mass(group)
    return out


def reduce(rows, l, s, ws):
    stats['kept'] = 0
    k = 4*area(rows).bit_length()
    out = original_reduce(rows, l, s, ws)
    assert stats['kept'] <= k*(k+1)+1
    return out


def plan(rows, l, s, ws):
    before = stats['merge_input']
    out = original_plan(rows, l, s, ws)
    folded, tail, (j, h, k) = out
    assert stats['merge_input']-before <= 5*mass(rows)
    assert len(folded) == 4*j+h+k
    assert mass(folded)+mass(tail) <= mass(rows)
    budget = 3**j*(l * 2**k + s * 2**h)
    assert budget + area(tail) <= l+s+area(rows)
    stats['copy_budget'] += budget
    stats['raw_area'] += area(rows)
    stats['tail_area'] += area(tail)
    stats['exception_budget'] += sum(len(f) for _, _, f in tail)
    return out


def direct(rows, cells, ws):
    stats['direct_products'] += sum(len(a)*len(b) for a, b, _ in rows)
    return original_direct(rows, cells, ws)


def events(records, n):
    stats['headers'] += sum(min(r[-2:]) < 0 for r in records)
    stats['blocked'] += sum(min(r[-2:]) >= 0 for r in records)
    assert all(0 <= r[1] <= n and 0 <= r[2] <= n and 0 <= r[3] < (n+1)**3
               for r in records)
    result = original_sort(records, n)
    assert result == sorted(records)
    return result


index.plan_rows, index._direct = plan, direct
index._sorted_events = events
stars._combine, stars._cover, stars.reduce_rows = combine, cover, reduce
total = Counter()


def build(docs, pos):
    stats.clear()
    idx = index.ExplicitIndex(docs, pos)
    n = sum(len(w)+1 for w in docs)
    assert stats['direct_products'] == stats['tail_area'] + stats['exception_budget']
    assert stats['headers'] <= stats['copy_budget']
    # Each positive pair scans one predecessor on a child. At most 2n local
    # suffix-tree nodes and 2n reverse-tree edges supply such entries.
    assert stats['blocked'] <= 4*n + stats['tail_area']
    stats['n'] = n
    stats['builds'] = 1
    total.update(stats)
    return idx


for _ in range(360):
    size = rng.randrange(3, 35)
    d = rng.randrange(1, 21)
    docs = [tuple(range(size))]
    docs += [tuple(rng.choices(range(size), k=rng.randrange(2*size))) for _ in range(d)]
    build(docs, [0] if d % 2 else [0, 1])

for m in (4, 8, 16, 32, 48):
    def text(i, j):
        head = ([i] if i >= 0 else [])+([m+j] if j >= 0 else [])
        return head+[a for t in range(m)
                     for a in ((t+(t == i)) % m, 2*m, m+(t+(t == j)) % m)]

    docs = [text(-1, -1)]+[text(i, j) for i, j in product(range(m), repeat=2)]
    idx = build(docs, [0])
    assert stats['tail_area'] == 0
    assert stats['copy_budget'] == 3*(3*m+1)
    assert idx.count() == 0
    print(m, dict(stats), flush=True)

print('total', dict(total))
