"""Build tiny CDAWGs by minimizing the suffix trie and suppressing unary paths."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.basis_check import words
from Transversals.rare import from_cdawg
from Transversals.transversals import all_work


def graph(word, *, lengths=False):
    k = len(set(word))
    w = (k,)+word+(k+1,)
    trie = defaultdict(dict)
    for i in range(len(w)):
        p = ()
        for x in w[i:]:
            q = p+(x,)
            trie[p][x] = q
            trie[q]
            p = q
    node, labels = {}, defaultdict(list)
    for p in sorted(trie, key=len, reverse=True):
        sig = tuple(sorted((x, node[t]) for x, t in trie[p].items()))
        node[p] = sig
        labels[sig].append(p)
    explicit = sorted((s for s in labels if len(s) != 1),
                      key=lambda s: len(labels[s][0]))
    index = {s: i for i, s in enumerate(explicit)}
    edges = [[] for s in explicit]
    links = [None]*len(edges)
    for v, sig in enumerate(explicit):
        for b, target in sig:
            width = 1
            while len(target) == 1:
                width += 1
                target = target[0][1]
            edges[v].append((b, index[target], width) if lengths else (b, index[target]))
            assert v < index[target]
        if v and sig:
            au = min(labels[sig], key=len)
            parent = node[au[1:]]
            assert labels[parent][0] == au[1:]
            links[v] = index[parent], au[0]
    return edges, links


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    count = 0
    for n in range(10 if parser.parse_args().extended else 8):
        for w in words(n):
            assert from_cdawg(*graph(w)) == all_work(w), w
            count += 1
    print(count, 'independently constructed compact suffix graphs passed')
