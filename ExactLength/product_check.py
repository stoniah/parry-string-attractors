"""Audit the CDAWG product argument and count the complementary staircases."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ExactLength.join_check import compact_size
from Transversals.basis_check import words
from Transversals.rare_check import graph


class Tables:
    """All actual contexts and occurrence sets of the nonempty factors."""

    def __init__(self, t, offset):
        self.occ = defaultdict(list)
        self.left = defaultdict(set)
        self.right = defaultdict(set)
        for i in range(len(t)):
            for j in range(i+1, len(t)+1):
                x = t[i:j]
                self.occ[x].append(i)
                self.left[x].add(t[i-1] if i else -1-offset)
                self.right[x].add(t[j] if j < len(t) else -2-offset)
        self.source = len(set(t))+2
        self.nodes = {x for x in self.occ if min(len(self.left[x]), len(self.right[x])) > 1}
        self.edges = self.source+sum(len(self.right[x]) for x in self.nodes)
        self.rev_edges = self.source+sum(len(self.left[x]) for x in self.nodes)
        self.best = min(self.edges, self.rev_edges)
        self.end = {x: tuple(i+len(x) for i in starts) for x, starts in self.occ.items()}
        self.start = {x: tuple(starts) for x, starts in self.occ.items()}
        self.weight = {self.end[x]: len(self.right[x]) for x in self.nodes}
        assert len(self.weight) == len(self.nodes)


def audit(a, b):
    s, t = Tables(a, 0), Tables(b, 1)
    common = set(s.occ) & set(t.occ)
    left_dead = {x for x in common if not s.left[x] & t.left[x]}
    right_dead = {x for x in common if not s.right[x] & t.right[x]}
    # Boundary markers never match on the same side.
    roots = {x for x in left_dead if x[:-1] not in left_dead}
    assert all(not x[:-1] or x[:-1] in s.nodes | t.nodes for x in roots)
    children = defaultdict(int)
    for x in left_dead-roots:
        children[x[:-1]] += 1
    leaves = left_dead & right_dead
    assert {x for x in left_dead if not children[x]} == leaves
    assert len(leaves) == len(roots)+sum(max(0, n-1) for n in children.values())
    assert len(leaves) <= s.edges+t.edges+min(s.edges, t.edges)
    c = len(set(a) & set(b))
    assert len(leaves) <= (1+len(s.nodes)+len(t.nodes)+min(len(s.nodes), len(t.nodes)))*c

    def antichain(u, xs):
        assert not any(x != y and len(x) <= len(y) and y[-len(x):] == x for x in xs for y in xs)
        excess = sum(len(u.right[x])-1 for x in xs)
        assert excess <= u.rev_edges and excess <= u.edges

    for u, v in ((s, t), (t, s)):
        antichain(u, left_dead)
        assert len({u.end[x] for x in left_dead}) == len(left_dead)
        assert len({u.start[x] for x in right_dead}) == len(right_dead)
        cross = [x for x in common if len(u.right[x]) > 1 and len(v.left[x]) > 1]
        assert len({(u.end[x], v.start[x]) for x in cross}) == len(cross)
        for start in {v.start[x] for x in cross}:
            antichain(u, [x for x in cross if v.start[x] == start])
        assert all(u.weight[u.end[x]] == len(u.right[x]) for x in cross)

    together = {x for x in set(s.occ) | set(t.occ)
                if len(s.left[x] | t.left[x]) > 1 and len(s.right[x] | t.right[x]) > 1}
    for u, v in ((s, t), (t, s)):
        fees = defaultdict(int)
        for x in together:
            if len(u.right[x]) > 1:
                fees[u.end[x]] += 1
        assert max(fees.values(), default=0) <= len(v.nodes)+2
    joint = len(set(a+b))+3+sum(len(s.right[x] | t.right[x]) for x in together)
    assert joint == compact_size(a+(-3,)+b)
    new = sum(len((s.right[x] | t.right[x]) -
                  (s.right[x] if x in s.nodes else set()) -
                  (t.right[x] if x in t.nodes else set())) for x in together)
    assert new <= 14*s.best*t.best
    assert joint <= s.edges+t.edges+14*s.best*t.best
    backward = compact_size((a+(-3,)+b)[::-1])
    assert min(joint, backward) <= 16*s.best*t.best
    forward = compact_size(a+b)
    reverse = compact_size((a+b)[::-1])
    assert forward <= 5*joint+4 and reverse <= 5*backward+4
    assert min(forward, reverse) <= 80*s.best*t.best+4
    return len(leaves), len(together-s.nodes-t.nodes)


def runs(*lengths, start=0):
    return tuple((start+k) % 2 for k, n in enumerate(lengths) for _ in range(n))


def staircase(m):
    a = tuple(x for j in range(1, m+1) for x in runs(m, j))
    b = tuple(1-x for x in reversed(a))
    return (a, b, a+b, a+(2,)+b)


def expect(m, kind):
    """Predicted nonempty maximal repeats of A, B, AB, A#B."""
    if kind == 1:
        return {tuple(1-x for x in reversed(w)) for w in expect(m, 0)}
    out = {runs(j, start=d) for d in (0, 1) for j in range(1, m)}
    out.update(runs(j, m, j+1, start=1) for j in range(1, m-1))
    out.add(runs(m, 1))
    if kind >= 2:
        out.update(runs(j+1, m, j) for j in range(1, m-1))
        out.update(runs(i, j, start=d) for i in range(1, m) for j in range(1, m)
                   for d in (0, 1))
        out.add(runs(1, m))
    if kind == 2:
        out.add(runs(m-1, m, m, m-1, start=1))
    if kind == 3:
        out.update(runs(i, m) for i in range(1, m+1))
        out.update(runs(m, i) for i in range(1, m+1))
    return out


def families(extended):
    sizes = list(range(2, 55 if extended else 16))+([80, 120, 180] if extended else [])
    for m in sizes:
        counts = (7*m-3, 7*m-3, 4*m*m+m+1, 4*m*m+6*m-6)
        for k, w in enumerate(staircase(m)):
            for text in (w, w[::-1]):
                assert compact_size(text) == counts[k], (k, m)
                if m <= (7 if extended else 4):
                    assert sum(map(len, graph(text, lengths=True)[0])) == counts[k]
            if m <= (10 if extended else 5):
                table = Tables(w, 0)
                assert table.nodes == expect(m, k), (k, m, table.nodes ^ expect(m, k))
                assert table.edges == counts[k]
    print('family sizes', len(sizes), 'last', sizes[-1], counts, flush=True)


def main(extended):
    total = 0
    peak = [0, 0]
    for n in range(9 if extended else 7):
        for w in words(n):
            for i in range(n+1):
                values = audit(w[:i], w[i:])
                peak = list(map(max, peak, values))
                total += 1
    print('pairs up to renaming', total, 'peak leaves and new nodes', peak, flush=True)
    rng = Random(23049)
    for _ in range(1000 if extended else 100):
        docs = [tuple(rng.randrange(4) for _ in range(rng.randrange(20)))
                for _ in range(rng.randrange(2, 7))]
        audit(*docs[:2])
        sizes = [compact_size(t) for t in docs]
        joint = tuple(y for i, t in enumerate(docs) for y in ((-10-i,)+t if i else t))
        best = [min(z, compact_size(t[::-1])) for z, t in zip(sizes, docs)]
        pairs = sum(z*y for i, z in enumerate(best) for y in best[:i])
        assert compact_size(joint) <= sum(sizes)+14*pairs <= 7*sum(best)**2
    families(extended)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
