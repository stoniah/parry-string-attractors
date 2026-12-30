"""Integer-set proof for three exceptions. See four-steps.md and three.py."""
from argparse import ArgumentParser

import islpy as isl
from three import (ALL, EDGE, EMPTY, advance, bbwt, cases, cost, leftover,
                   reference, reverse, saturate, signs, symbolic)


# A star is the unique unspecified gap, determined by the total k.
UNIVERSAL = {
    ('a', 'bbc'): 'bbc00* bbc01* bbc0*0 bbc*10',
    ('a', 'bbb'): 'bbb00* bbb01* bbb10*',
    ('b', 'aaa'): 'aaa00* aaa01* aaa10*',
    ('c', 'aab'): 'aab00* aab0*0 aab10* aab*00 aab1*0',
    ('a', 'bcc'): 'bcc00* bcc0*0 bcc10* bcc*10 bcc*00',
}
CENTERS = {
    ('c', 'abb'): 'abb1*0 abb20* abb*10 abb*20 abb00* abb0*0',
    ('a', 'bcd'): ('bcd11* bdc*00 bdc0*0 bcd*11 bdc20* bdc*10 bdc2*0 bcd02* '
                   'bcd1*0 bdc00* bcd*10 bdc0*2 bdc*11 bcd00* bcd0*0 bcd*00'),
    ('d', 'abc'): ('acb0*0 abc00* acb1*1 acb0*2 acb1*0 abc20* acb*00 acb0*1 '
                   'abc0*2 abc0*0'),
    ('b', 'acd'): 'adc0*0 acd0*1 acd11* adc20* acd1*0 adc10* acd00* adc1*0',
    ('c', 'abd'): 'adb0*0 adb*20 abd0*0 abd*10 abd01* abd1*1 adb*00',
    ('b', 'aac'): 'aac*10 aac00* aac2*0 aac20*',
    ('b', 'acc'): 'acc0*1 acc10*',
}
TOTAL = isl.Map('{[x,y,z] -> [x+y+z]}')
LEGAL = isl.Map('{[x,y,z] -> [u,v,w]: x+y+z=u+v+w}').intersect_domain(ALL).intersect_range(ALL)


def center(letters, code):
    order, gaps = code[:3], code[3:]
    assert order in signs(letters) and len(gaps) == 3 and gaps.count('*') == 1
    constraints = ' and '.join(f'{v}={n}' for v, n in zip('xyz', gaps) if n != '*')
    base = ALL.intersect(isl.Set('{[x,y,z]: ' + constraints + '}'))
    assert TOTAL.intersect_domain(base).reverse().is_single_valued()
    return {s: saturate(base, letters) if s == order else EMPTY for s in signs(letters)}


def twice(letters, maps, start):
    return advance(letters, maps, advance(letters, maps, start))


def universal(letters, maps, codes):
    # Each center can reach every target at its own length.
    assert signs(letters) == [letters]
    family = EMPTY
    for code in codes.split():
        h = center(letters, code)
        out = twice(letters, maps, h)[letters]
        assert leftover(ALL, out, 6).is_empty()
        family = family.union(h[letters])
    # Prove every source reaches some member of the union within two
    # steps. In one case we add a center valid only for larger totals.
    families = [family.coalesce()]
    if letters == 'bbc':
        extra = center(letters, 'bbc1*1')
        large = ALL.intersect(isl.Set('{[x,y,z]: x+y+z>=14}'))
        assert leftover(large, twice(letters, maps, extra)[letters], 6).is_empty()
        families.append(extra[letters].intersect(large))

    back = reverse(maps)
    rest = ALL
    for group in families:
        near = advance(letters, back, {letters: group})[letters]
        # Work with one part of the one-step preimage at a time.
        pieces = sorted(near.get_basic_sets(), key=cost)
        covers = []
        for part in pieces:
            piece = isl.Set.from_basic_set(part)
            cover = piece.union(piece.apply(back[letters, letters]))
            covers.append(saturate(cover, letters))
        for cap in (0, 1, 6):
            for cover in covers:
                rest = leftover(rest, cover, cap)
                if rest.is_empty():
                    return
    raise AssertionError((letters, rest.sample_point()))


def upper(letters, maps, codes, boundary):
    universe = EDGE if boundary else ALL
    back = reverse(maps)
    if boundary:
        near = advance(letters, back, {s: EDGE for s in signs(letters)})
        for values in near.values():
            assert ALL.is_subset(values)
        # Restrict the first call out of the boundary. The intermediate
        # class and the center can have arbitrary gaps.
        first = reverse({k: m.intersect_domain(EDGE).coalesce() for k, m in maps.items()})
    else:
        first = back
    # Each rectangle denotes only pairs whose gap sums agree.
    remaining = [(a, b, universe, ALL) for a in signs(letters) for b in signs(letters)]
    for code in codes.split():
        h = center(letters, code)
        inc = advance(letters, first, advance(letters, back, h))
        out = twice(letters, maps, h)
        updated = []
        for a, b, x, y in remaining:
            # leftover may omit some hard-to-use parts of a cover. This
            # enlarges the remainder, so emptiness still certifies coverage.
            for u, v in [(leftover(x, inc[a], 6), y), (x, leftover(y, out[b], 6))]:
                if u.is_empty() or v.is_empty() or u.apply(TOTAL).is_disjoint(v.apply(TOTAL)):
                    continue
                updated.append((a, b, u, v))
        remaining = updated
    if remaining:
        a, b, x, y = remaining[0]
        raise AssertionError((a, b, x.apply(TOTAL).intersect(y.apply(TOTAL)).sample_point()))


def lower(maps):
    src = isl.Set('{[x,y,z]: y>=14 and x=y-3 and y+3<=z<=y+5}')
    dst = isl.Set('{[x,y,z]: x=4 and y=0 and z>=38}')
    for side in [src, dst]:
        assert side.apply(TOTAL).is_equal(isl.Set('{[k]: k>=42}'))
    forward = twice('acd', maps, {'acd': src, 'adc': EMPTY})
    backward = advance('acd', reverse(maps), {'acd': EMPTY, 'adc': dst})
    for s in signs('acd'):
        # No truncation or complexity cutoff is safe here.
        if not forward[s].is_disjoint(backward[s]):
            raise AssertionError((s, forward[s].intersect(backward[s]).sample_point()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--reference', action='store_true', help='use the least-suffix transform')
    args = parser.parse_args()
    assert set(UNIVERSAL).isdisjoint(CENTERS)
    assert set(UNIVERSAL) | set(CENTERS) == set(cases())
    for p, letters in cases():
        maps = symbolic(p, letters, reference if args.reference else bbwt)
        assert all(m.is_subset(LEGAL) for m in maps.values())
        if (p, letters) in UNIVERSAL:
            boundary = False
            universal(letters, maps, UNIVERSAL[p, letters])
        else:
            boundary = p < min(letters) or p > max(letters)
            upper(letters, maps, CENTERS[p, letters], boundary)
        print(p, letters, 'diameter <=', 5 if boundary else 4, 'for all k >= 1')
        if (p, letters) == ('b', 'acd'):
            lower(maps)
            print(p, letters, 'diameter >= 4 for all k >= 42')
