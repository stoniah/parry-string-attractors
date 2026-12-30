"""Exact integer-set checks for the four-exception theorem in exception-code.md.

Run without -O. Requires islpy (tested with 2026.2.2).
The labels acde always denote the exceptions in increasing order.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import reduce
from itertools import permutations, product

import islpy as isl
from exception_code import encode
from exception_check import reference

LABELS = 'acde'
ORDERS = ['a'+''.join(t) for t in permutations(LABELS[1:])]
EMPTY = isl.Set('{[a,b,c,d]: false}')
ALL = isl.Set('{[a,b,c,d]: a>=0 and b>=0 and c>=0 and d>=0}')
DOMAIN = ALL.intersect(isl.Set('{[a,b,c,d]: a+b+c+d>=5}'))
HUB = ALL.intersect(isl.Set('{[1,1,3,d]}'))
MISS = isl.Set('{[12,0,1,10]}')
SLICES = [f'{x}=0 and {y}={v}' for x, y in permutations('abcd', 2)
          for v in range(2) if v or x < y]


def rotate(s, i):
    return s[i:]+s[:i]


def circle(o, g):
    i = o.index(0)
    return ''.join(LABELS[j] for j in rotate(o, i)), rotate(list(g[1:4])+[g[0]+g[-1]], i)


def point(low, left, right, cut, par):
    """Chart evaluation at five free coordinates. Low labels are reflected."""
    lengths = [0]*4
    for order in (left, right):
        for j in reversed(range(len(order))):
            x = order[j]
            lengths[x] = par[x]
            if j+1 < len(order):
                y = order[j+1]
                lengths[x] += lengths[y]+int((x < y) if x < low else (x > y))
    # Move the cyclic lengths of low records to the ends of their factors.
    start = 4
    g = []
    for x in cut:
        if x < start and x < low:
            g.append(par[4] if start == 4 else lengths[start])
            start = x
        else:
            g.append(lengths[x])
    g.append(par[4] if start == 4 else lengths[start])
    p, h = encode(cut, g, low)
    a, gg = circle(cut, g)
    b, hh = circle(p, h)
    return (a, b), gg+hh


def relation(low):
    # The affine proof is required here. Samples alone would not justify
    # taking all nonnegative combinations of these five columns.
    pieces = defaultdict(list)
    for left, right, cut in product(permutations(range(low)),
                                    permutations(range(low, 4)), permutations(range(4))):
        key, base = point(low, left, right, cut, [0]*5)
        columns = []
        for j in range(5):
            p = [0]*5
            p[j] = 1
            k, y = point(low, left, right, cut, p)
            assert k == key and all(i >= b for i, b in zip(y, base))
            columns.append([i-b for i, b in zip(y, base)])
        cond = ' and '.join(f'{i}={b}'+''.join(f'+{v}{a}' for a, v in zip('stxyz', co) if v)
                            for i, b, co in zip('abcdefgh', base, zip(*columns)))
        pieces[key].append(isl.Map('{[a,b,c,d]->[e,f,g,h]:exists s,t,x,y,z:'
                                   's>=0 and t>=0 and x>=0 and y>=0 and z>=0 and '+cond+'}'))
    missing = isl.Map('{[a,b,c,d]->[e,f,g,h]:false}')
    return {(a, b): reduce(isl.Map.union, pieces[a,b]).coalesce() if pieces[a,b] else missing
            for a in ORDERS for b in ORDERS}


def advance(rel, old):
    new = old.copy()  # closed ball
    for (a, b), r in rel.items():
        if not old[a].is_empty():
            new[b] = new[b].union(old[a].apply(r))
    return {k: y.coalesce() for k, y in new.items()}


def subtract(rest, pieces):
    # Keep intermediate set descriptions small. No approximation or cutoff.
    for b in sorted(pieces, key=lambda p: (p.dim(isl.dim_type.div), p.n_constraint())):
        y = isl.Set.from_basic_set(b)
        if not rest.is_disjoint(y):
            rest = rest.subtract(y).coalesce()
            if rest.is_empty():
                break
    return rest


def outside_four(rel, three, dst, dom):
    work = []
    for src in ORDERS:
        r = rel[src,dst].intersect_range(dom)
        work.extend(three[src].apply(r).get_basic_sets())
    work.extend(three[dst].intersect(dom).get_basic_sets())
    return subtract(dom, work)


def verify(low, forward):
    for name, rel in [('out', forward), ('in', {(b,a): r.reverse() for (a,b), r in forward.items()})]:
        def exception(o):
            return MISS if low == 1 and name == 'in' and o == 'adec' else EMPTY

        # On the third rank a smaller set suffices on the way in.
        ends = ('acde', 'adce') if low == 3 and name == 'in' else ORDERS
        # In two calls reach the union of slices, avoiding the exception.
        # In the other direction cover the universe from the union.
        z = ALL.intersect(isl.Set('{[a,b,c,d]: '+' or '.join('('+c+')' for c in SLICES)+'}'))
        first = advance(rel, {o: z.subtract(exception(o)) if o in ends else EMPTY for o in ORDERS})
        for dst in ORDERS:
            rest = DOMAIN
            for src in ORDERS:
                rest = subtract(rest, first[src].apply(rel[src,dst]).get_basic_sets())
                if rest.is_empty():
                    break
            assert rest.is_empty(), (low, name, dst, rest.sample_point())
        print(low, name, 'two-call cover OK', flush=True)

        if low == 3:
            hub, order = ALL.intersect(isl.Set('{[0,0,0,d]}')), 'acde'
        else:
            hub, order = HUB, 'aedc'
        three = {o: hub if o == order else EMPTY for o in ORDERS}
        for _ in range(3):
            three = advance(rel, three)
        count = 0
        for cond in SLICES:
            dom = DOMAIN.intersect(isl.Set('{[a,b,c,d]: '+cond+'}'))
            for dst in ends:
                rest = outside_four(rel, three, dst, dom)
                assert rest.is_equal(exception(dst).intersect(dom)), (low, name, dst, cond, rest)
                if not rest.is_empty():
                    print('uncovered', low, name, dst, rest, flush=True)
                count += 1
        print(low, name, count, 'four-call slices OK', flush=True)


def finite(low, rel, limit):
    """Compare every symbolic edge with all rotations of expanded words."""
    chars = 'abcde'
    p = chars[low]
    exc = chars.replace(p, '')
    to_word = str.maketrans(LABELS, exc)

    def word(o, g):
        return ''.join(x+p*n for x, n in zip(o.translate(to_word), g))

    def canonical(w):
        return rotate(w, w.index(exc[0]))

    neighbors = defaultdict(set)
    bound = ALL.intersect(isl.Set('{[a,b,c,d]:a+b+c+d<='+str(limit)+'}'))
    for (a, b), r in rel.items():
        def visit(pt):
            g = [pt.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(8)]
            neighbors[word(a, g[:4])].add(word(b, g[4:]))
        r.intersect_domain(bound).wrap().foreach_point(visit)
    checked = 0
    for k in range(limit+1):
        layer = set()
        for o in ORDERS:
            for a, b, c in product(range(k+1), repeat=3):
                if a+b+c > k:
                    continue
                w = word(o, [a,b,c,k-a-b-c])
                layer.add(w)
                targets = {canonical(reference(rotate(w, i))) for i in range(len(w))}
                assert neighbors[w] == targets, (low, w, neighbors[w] ^ targets)
                checked += 1
        if k <= 4:
            diameter = 0
            for w in layer:
                ball = {w}
                for d in range(13):
                    if ball == layer:
                        diameter = max(diameter, d)
                        break
                    ball |= set().union(*(neighbors[t] for t in ball))
                else:
                    raise AssertionError((low, k, w))
            print(low, 'k', k, 'diameter', diameter, flush=True)
    assert checked == len(neighbors)
    print(low, checked, 'vertices', sum(map(len, neighbors.values())), 'edges OK', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--low', type=int, choices=(1, 2, 3), nargs='+', default=[1, 2, 3])
    parser.add_argument('--limit', type=int, default=7)
    args = parser.parse_args()
    if args.limit < 4:
        parser.error('limit must be at least four')
    for rank in args.low:
        edges = relation(rank)
        finite(rank, edges, args.limit)
        verify(rank, edges)
