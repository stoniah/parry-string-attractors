"""An all-length check of the six-forward-transform bound.

Install islpy==2026.2.2. Read three-exceptions.md for the interpolation lemma.
The finite tests (--check) also use the independent implementation in verify.py.
"""
from argparse import ArgumentParser
from collections import defaultdict, deque
from functools import reduce
from itertools import permutations, product
from pathlib import Path
import sys

import islpy as isl

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transform import bbwt
from verify import reference


def cases():
    """Order types (bulk, sorted exceptional letters)."""
    for pattern in ("000", "001", "011", "012"):
        for rank in range(len(set(pattern)) + 1):
            letters = ''.join(chr(97 + int(i) + (int(i) >= rank)) for i in pattern)
            yield chr(97 + rank), letters


def rotations(seq):
    return [seq[i:] + seq[:i] for i in range(len(seq))]


def signs(letters):
    return sorted({min(rotations(''.join(xs))) for xs in permutations(letters)})


def weak_orders():
    # 0 means empty, positive levels are consecutive ranks of distinct lengths.
    for ranks in product(range(5), repeat=4):
        if max(ranks) and set(ranks) | {0} == set(range(max(ranks) + 1)):
            yield ranks


def cut(p, letters, g):
    return p*g[0] + letters[0] + p*g[1] + letters[1] + p*g[2] + letters[2] + p*g[3]


def read(w, p):
    """Record each high or low letter and the gap AFTER it, in output order."""
    pos = [i for i, c in enumerate(w) if c != p]
    assert len(pos) == 3
    return (''.join(w[i] for i in pos),
            tuple(b-a-1 for a, b in zip(pos, pos[1:] + [pos[0]+len(w)])))


def samples(p, letters, levels, transform):
    # Evaluate at the origin and each unit vector of the spacing parameters.
    sig, base = read(transform(cut(p, letters, levels)), p)
    slopes = []
    for j in range(1, max(levels)+1):
        more = tuple(i + (i >= j) for i in levels)
        s, image = read(transform(cut(p, letters, more)), p)
        assert s == sig
        slopes.append(tuple(x-y for x, y in zip(image, base)))
    return sig, base, slopes


def affine(p, letters, levels, transform):
    sig, base, slopes = samples(p, letters, levels, transform)
    names = ['h'+str(i) for i in range(len(slopes))]

    def linear(b, coefficients):
        return str(b) + ''.join(f'{v:+d}*{var}' for v, var in zip(coefficients, names) if v)

    out = [linear(b, [v[i] for v in slopes]) for i, b in enumerate(base)]
    g = [linear(i, [int(i >= j) for j in range(1, len(names)+1)]) for i in levels]
    return sig, [g[1], g[2], g[3]+'+'+g[0]], out, names


def symbolic(p, letters, transform=bbwt):
    """Relations between canonical exceptional orders, before saturating the output."""
    maps = defaultdict(list)
    for cs in sorted(set(''.join(t) for t in permutations(letters))):
        for level in weak_orders():
            sig, gaps, out, names = affine(p, cs, level, transform)
            a, b = min(rotations(cs)), min(rotations(sig))
            v = rotations(out)[rotations(sig).index(b)]
            # Every source representative can choose the same cut.
            for src, order in zip(rotations(gaps), rotations(cs)):
                if order != a:
                    continue
                cond = ' and '.join(f'{h}>=0' for h in names)
                cond += ' and ' + ' and '.join(f'{z}={val}' for z, val in zip('abcdef', src+v))
                txt = '{[a,b,c]->[d,e,f]:exists ' + ','.join(names) + ' : ' + cond + '}'
                maps[a, b].append(isl.Map(txt))
    return {k: reduce(isl.Map.union, v).coalesce() for k, v in maps.items()}


ALL = isl.Set("{[a,b,c]: a>=0 and b>=0 and c>=0 and a+b+c>0}")
EDGE = ALL.intersect(isl.Set("{[a,b,c]: a=0 or b=0 or c=0}"))
EMPTY = isl.Set("{[a,b,c]: false}")
SHIFT = isl.Map("{[a,b,c]->[b,c,a]; [a,b,c]->[c,a,b]}")
# A label for an arbitrary number of identical copies, not a fixed length.
FIRST = isl.Set("{[a,b,c]: a>0 and b=0 and c=0}")
LAST = isl.Set("{[a,b,c]: a=0 and b=0 and c>0}")
USE_FIRST = {("b", "aac"), ("b", "acc"), ("c", "abb")}
SPLIT_EVENLY = ("c", "abd")


def saturate(values, letters):
    # Only the constant order has more than one canonical rotation.
    if len(set(letters)) == 1:
        values = values.union(values.apply(SHIFT))
    return values.coalesce()


def reverse(maps):
    return {(b, a): m.reverse() for (a, b), m in maps.items()}


def advance(letters, maps, old):
    """Increase a radius by at most one. Reverse maps compute predecessors."""
    new = old.copy()
    for (src, dst), rel in maps.items():
        new[dst] = new[dst].union(old[src].apply(rel)).coalesce()
    return {s: saturate(y, letters) for s, y in new.items()}


def cost(poly):
    # A speed heuristic only. Omitting a piece cannot prove false coverage.
    return poly.dim(isl.dim_type.div), poly.n_constraint(), len(str(poly))


def leftover(target, cover, max_divs=1):
    for poly in sorted(cover.get_basic_sets(), key=cost):
        if target.is_empty() or cost(poly)[0] > max_divs:
            break
        piece = isl.Set.from_basic_set(poly)
        if not target.is_disjoint(piece):
            target = target.subtract(piece).coalesce()
    return target


def require_empty(residual, label):
    if not residual.is_empty():
        raise AssertionError((label, 'coverage not certified', residual.sample_point()))


def check_third_step(letters, maps, radius2, target):
    """Cover target by radius2 plus the images of individual pieces of radius2."""
    for dst in signs(letters):
        remainder = target
        short = radius2[dst].intersect(target).coalesce()
        options = [(src, poly) for src, values in radius2.items()
                   if (src, dst) in maps for poly in values.get_basic_sets()]
        options.sort(key=lambda t: cost(t[1]))
        images = {}
        for cap in (0, 1, 6):
            remainder = leftover(remainder, short, cap)
            for i, (src, poly) in enumerate(options):
                if remainder.is_empty():
                    break
                if i not in images:
                    image = isl.Set.from_basic_set(poly).apply(maps[src, dst])
                    images[i] = saturate(image, letters)
                remainder = leftover(remainder, images[i], cap)
            if remainder.is_empty():
                break
        require_empty(remainder, ('step three', dst))


def prove(p, letters, maps):
    # Every edge must preserve the number of copies of p.
    legal = isl.Map("{[a,b,c]->[d,e,f]: a+b+c=d+e+f}").intersect_domain(ALL).intersect_range(ALL)
    for rel in maps.values():
        assert rel.is_subset(legal)
    reps = signs(letters)
    center = FIRST if (p, letters) in USE_FIRST else LAST
    start = {k: saturate(center, letters) if k == letters else EMPTY for k in reps}
    even = (p, letters) == SPLIT_EVENLY
    out2 = advance(letters, maps, advance(letters, maps, start))
    if even:
        check_third_step(letters, maps, out2, ALL)
    else:
        for key in reps:
            require_empty(leftover(ALL, out2[key], 6), ('from center', key))
    back = reverse(maps)
    inc2 = advance(letters, back, advance(letters, back, start))
    if even:
        check_third_step(letters, back, inc2, ALL)
    else:
        # At most one step to a zero gap, then at most three to the center.
        boundary = {k: EDGE for k in reps}
        near = advance(letters, back, boundary)
        for key in reps:
            require_empty(leftover(ALL, near[key], 6), ('to boundary', key))
        restricted = reverse({k: m.intersect_domain(EDGE).coalesce() for k, m in maps.items()})
        check_third_step(letters, restricted, inc2, EDGE)
    print(p, letters, 'center gap', 1 if center is FIRST else 3,
          'to + from', '3 + 3' if even else '4 + 2', flush=True)


def canonical(w, p):
    # Direct orbit enumeration, independent of the order cells.
    sig, gaps = read(w, p)
    return min(zip(rotations(sig), rotations(gaps)))


def finite(p, letters, maps, n, limit=6):
    """Compare every symbolic edge with all literal cuts, then compute exact distances."""
    assert n >= 1
    bounded = isl.Set("{[a,b,c]: a+b+c<=" + str(n) + "}")
    predicted = defaultdict(set)
    observed = defaultdict(set)
    total = 0

    def add(point):
        vals = tuple(point.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(6))
        assert all(x >= 0 for x in vals)
        assert sum(vals[:3]) == sum(vals[3:])
        target = min(zip(rotations(dst), rotations(vals[3:])))
        predicted[src, vals[:3]].add(target)

    for (src, dst), rel in maps.items():
        rel.intersect_domain(bounded).wrap().flatten().foreach_point(add)

    for src in signs(letters):
        for i in range(n+1):
            for j in range(n+1-i):
                for k in range(n+1-i-j):
                    if i+j+k == 0:
                        continue
                    w = cut(p, src, (0, i, j, k))
                    for v in rotations(w):
                        observed[src, (i, j, k)].add(canonical(reference(v), p))
                        total += 1
    for u in set(observed) | set(predicted):
        assert observed[u] == predicted[u], (p, letters, u, observed[u] ^ predicted[u])

    # Work with one vertex per orbit from here on.
    groups = defaultdict(list)
    for sig, g in observed:
        if (sig, g) == min(zip(rotations(sig), rotations(g))):
            groups[sum(g)].append((sig, g))
    diameters = []
    pairs = 0
    for m in range(1, n+1):
        vertices = groups[m]
        assert vertices
        pairs += len(vertices)**2
        diameter = 0
        for start in vertices:
            q, distances = deque([start]), {start: 0}
            while q:
                s = q.popleft()
                for v in observed[s]:
                    if v not in distances:
                        distances[v] = distances[s]+1
                        q.append(v)
            assert distances.keys() == set(vertices)
            diameter = max(diameter, max(distances.values()))
        diameters.append(diameter)
    assert max(diameters) <= limit
    print('  diameters', *diameters, flush=True)
    return total, pairs


def main():
    parser = ArgumentParser()
    parser.add_argument('--check', metavar='K', type=int, default=0,
                        help='also cross-check every edge through K copies of the repeated letter')
    parser.add_argument('--reference', action='store_true',
                        help='use the independent periodic-prefix transform for the symbolic models')
    args = parser.parse_args()
    transform = reference if args.reference else bbwt
    assert len(list(cases())) == 12 and len(list(weak_orders())) == 149
    count = pairs = 0
    for p, letters in cases():
        maps = symbolic(p, letters, transform)
        prove(p, letters, maps)
        if args.check:
            cuts, ordered_pairs = finite(p, letters, maps, args.check)
            count += cuts
            pairs += ordered_pairs
    print('All 12 symbolic checks passed for every positive multiplicity.')
    if args.check:
        print(count, 'labelled cuts and', pairs, 'ordered pairs checked')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    main()
