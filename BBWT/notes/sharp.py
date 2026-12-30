"""Sharp uniform bound with three exceptions. See sharp.md for the argument."""
from argparse import ArgumentParser
from functools import reduce

import islpy as isl
from three import (ALL, EMPTY, advance, bbwt, cost, finite, leftover, reference,
                   reverse, signs, symbolic)
from four_steps import LEGAL, center, twice


CODES = {
    ('c', 'abb'): 'abb*00 abb*01 abb1*0 abb10* abb0*1',
    ('a', 'bcd'): ('bcd00* bcd0*0 bcd*01 bcd01* bcd1*0 bcd02* bcd*10 bcd0*1 '
                   'bcd11* bcd1*1 bcd*20 bdc*00 bdc00* bdc0*0 bdc1*0 bdc0*1 bdc0*2'),
    ('d', 'abc'): ('abc*00 abc00* abc0*0 abc*01 abc1*0 abc0*1 '
                   'acb*00 acb00* acb0*0 acb*01 acb01* acb*10'),
}
LARGE = ALL.intersect(isl.Set('{[x,y,z]: x+y+z>=15}'))


def target_groups(letters, maps, codes):
    """Return a family of center groups. Each target is covered by all
    centers of at least one group, at its own total.
    """
    bad = {}
    for c in codes:
        out = twice(letters, maps, center(letters, c))
        bad[c] = {s: leftover(LARGE, out[s], 6) for s in signs(letters)}

    # Enumerate maximal sets of simultaneously missed centers, over both
    # target orders. Retain the full intersection on the exclusion branch.
    maximal = []

    def search(x, missed, pending):
        possible = missed.union(pending)
        if any(possible <= old for old in maximal):
            return
        if not pending:
            maximal[:] = [old for old in maximal if not old <= missed]
            maximal.append(missed)
            return
        c, *tail = pending
        failure = bad[c][order]
        overlap = x.intersect(failure).coalesce()
        if not overlap.is_empty():
            search(overlap, missed | {c}, tail)
        if not x.is_subset(failure):
            search(x, missed, tail)

    for order in signs(letters):
        ordered = sorted(codes, key=lambda c: bad[c][order].n_basic_set())
        search(LARGE, frozenset(), ordered)
    assert maximal
    return sorted([sorted(set(codes)-m) for m in maximal], key=lambda a: (len(a), a))


def check_sources(letters, maps, group):
    """Every source must reach at least one center of the group."""
    hubs = {s: EMPTY for s in signs(letters)}
    for c in group:
        hubs[c[:3]] = hubs[c[:3]].union(center(letters, c)[c[:3]])
    back = reverse(maps)
    near = advance(letters, back, {s: h.coalesce() for s, h in hubs.items()})
    for s in signs(letters):
        # Split the second preimage by intermediate order and basic set.
        pieces = [(t, part) for t, x in near.items() if (t, s) in back
                  for part in x.get_basic_sets()]
        covers = [near[s]]
        for t, part in sorted(pieces, key=lambda z: cost(z[1])):
            covers.append(isl.Set.from_basic_set(part).apply(back[t, s]).coalesce())
        rest = ALL
        for lo, hi in [(0, 0), (1, 1), (2, 6)]:
            for cover in covers:
                if rest.is_empty():
                    break
                batch = [isl.Set.from_basic_set(p) for p in cover.get_basic_sets()
                         if lo <= p.dim(isl.dim_type.div) <= hi]
                if batch:
                    rest = rest.subtract(reduce(isl.Set.union, batch)).coalesce()
        if not rest.intersect(LARGE).is_empty():
            raise AssertionError((s, group, rest.intersect(LARGE).sample_point()))


def prove(p, letters, transform, check):
    codes = CODES[p, letters].split()
    maps = symbolic(p, letters, transform)
    assert all(m.is_subset(LEGAL) for m in maps.values())
    print(p, letters, flush=True)
    cuts, pairs = finite(p, letters, maps, check, limit=4)
    print(cuts, 'cuts and', pairs, 'ordered pairs', flush=True)
    groups = target_groups(letters, maps, codes)
    print(len(groups), 'groups from', len(codes), 'centers', flush=True)
    for i, group in enumerate(groups, 1):
        assert group
        check_sources(letters, maps, group)
        print('checked group', i, 'of', len(groups), flush=True)
    print(p, letters, 'diameter <= 4 for all k >= 1', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--reference', action='store_true')
    parser.add_argument('--check', type=int, default=14, help='finite test limit, at least 14')
    parser.add_argument('--bulk', choices=['a', 'c', 'd'], help='run just one case')
    args = parser.parse_args()
    assert args.check >= 14
    for p, letters in CODES:
        if args.bulk is None or args.bulk == p:
            prove(p, letters, reference if args.reference else bbwt, args.check)
