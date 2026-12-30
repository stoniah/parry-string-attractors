"""Count compact edges by a suffix automaton and by minimized suffix tries."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.rare_check import graph


def family(m):
    # h denotes the letter h-1 in the note's one-based notation.
    left, right = [], []
    for i in range(1, m+1):
        left.append(m)
        left.extend(reversed(range(i)))
        left.extend(range(i))
        right.append(m+i)
        right.extend(range(m))
        right.extend(reversed(range(m)))
    return left, right, left+[2*m+1]+right


def compact_size(w):
    # The unique last letter distinguishes every occurrence-end set.
    nxt, link, depth = [{}], [-1], [0]
    last = 0
    for a in [-1, *w, -2]:
        cur = len(nxt)
        nxt.append({})
        depth.append(depth[last]+1)
        link.append(0)
        v = last
        while v != -1 and a not in nxt[v]:
            nxt[v][a] = cur
            v = link[v]
        if v != -1:
            t = nxt[v][a]
            if depth[v]+1 == depth[t]:
                link[cur] = t
            else:
                clone = len(nxt)
                nxt.append(nxt[t].copy())
                depth.append(depth[v]+1)
                link.append(link[t])
                while v != -1 and nxt[v].get(a) == t:
                    nxt[v][a] = clone
                    v = link[v]
                link[cur] = link[t] = clone
        last = cur
    return sum(len(row) for row in nxt if len(row) >= 2)


def main(extended):
    sizes = list(range(2, 51 if extended else 16))+([80, 120, 200] if extended else [])
    for m in sizes:
        expected = 7*m, 6*m+1, m*m+12*m-1
        for word, count in zip(family(m), expected):
            for text in (word, word[::-1]):
                assert compact_size(text) == count, (m, count)
                if m <= (8 if extended else 5):
                    ids = {x: j for j, x in enumerate(sorted(set(text)))}
                    edges, _ = graph(tuple(ids[x] for x in text), lengths=True)
                    assert sum(map(len, edges)) == count
    print('both orientations,', len(sizes), 'sizes, last', sizes[-1], expected)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
