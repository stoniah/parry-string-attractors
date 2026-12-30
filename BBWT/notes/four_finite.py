"""Directed BBWT diameter for a b^k c d. Standard library only, no affine maps."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transform import bbwt, inverse
from verify import reference


def word(order, i, j, l):
    return 'a' + 'b'*i + order[1] + 'b'*j + order[2] + 'b'*l


def turn(w, t):
    return w[t:] + w[:t]


def move(w, t):
    out = reference(turn(w, t))
    return turn(out, out.index('a'))


def graph(k):
    # The unique a fixes a representative, even at k = 1.
    vertices = [word(s, i, j, k-i-j) for s in ('acd', 'adc')
                for i in range(k+1) for j in range(k+1-i)]
    index = {w: i for i, w in enumerate(vertices)}
    assert len(index) == (k+1)*(k+2)
    closed = [{i} | {index[move(w, t)] for t in range(k+3)}
              for i, w in enumerate(vertices)]
    reference.cache_clear()
    return vertices, closed


def extend(edges, old):
    new = []
    for row in edges:
        targets = 0
        for j in row:
            targets |= old[j]
        new.append(targets)
    return new


def check(k):
    vertices, edges = graph(k)
    n = len(vertices)
    one = [sum(1 << j for j in row) for row in edges]
    two = extend(edges, one)
    three = extend(edges, two)
    four = extend(edges, three)
    assert all(t == (1 << n)-1 for t in four)
    missing = [sum(n - t.bit_count() for t in layer) for layer in (one, two, three, four)]
    diameter = 1 + sum(count > 0 for count in missing)
    assert diameter == (2 if k == 1 else 3 if k <= 20 or k in (23, 24) else 4)
    if k == 21:
        start, end = word('acd', 8, 6, 7), word('acd', 0, 8, 13)
        i, j = vertices.index(start), vertices.index(end)
        assert missing[2] == 1 and not (three[i] >> j) & 1
        w = start
        print('start', w)
        for layer in [three, two, one, [1 << x for x in range(n)]]:
            for t in range(k+3):
                v = move(w, t)
                if (layer[vertices.index(v)] >> j) & 1:
                    w = v
                    break
            else:
                raise AssertionError('no path to witness')
            print('left shift', t, 'then normalized BBWT', w)
        assert w == end
    if k >= 42:
        m, r = divmod(k, 3)
        i = vertices.index(word('acd', m-3, m, m+3+r))
        j = vertices.index(word('adc', 4, 0, k-4))
        assert not (three[i] >> j) & 1
    print('k', k, 'vertices', n, 'diameter', diameter, 'missing after 3', missing[2])


def misses_three(start, goal):
    # Independent meet-in-the-middle test on words. Inversion enumerates
    # every possible last forward step, with the input cut still fixed.
    def normalized(w):
        return turn(w, w.index('a'))

    def forward(w):
        return {w} | {normalized(bbwt(turn(w, i))) for i in range(len(w))}

    incoming = {goal}
    for t in range(len(goal)):
        cut = turn(goal, t)
        pre = inverse(cut)
        assert reference(pre) == cut
        incoming.add(normalized(pre))
    return all(forward(w).isdisjoint(incoming) for w in forward(start))


def witnesses():
    # The first tempting extrapolation of the obstruction breaks at k=35.
    for u in range(3):
        start = word('acd', 8+3*u, 6+2*u, 7+2*u)
        goal = word('acd', 0, 8+2*u, 13+5*u)
        assert misses_three(start, goal) == (u < 2)
    print('first extrapolation fails at k = 35')
    for k in (42, 43, 44, 60, 61, 62, 99, 100, 101):
        m, r = divmod(k, 3)
        assert misses_three(word('acd', m-3, m, m+3+r), word('adc', 4, 0, k-4))
        print('confirmed lower-bound witness at k =', k)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='only check the first obstruction')
    parser.add_argument('--through', type=int, default=44)
    args = parser.parse_args()
    if not args.quick:
        witnesses()
    for k in ([21] if args.quick else range(1, args.through+1)):
        check(k)
