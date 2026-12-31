"""Fuzz all incoming orders. Compare private crossings and explicit intervals."""
from random import Random
from oc_links import build, canon
from Transversals.centroid import BalancedMarks
from Transversals.deletions import Deletions
from Transversals.marked import MarkIndex
from Transversals.compact_demo import padded

rng = Random(197001)


def check(w):
    text, _, _, P, S, rows, _ = build(w)
    k = len(set(w))
    inc = [[] for _ in rows]
    patterns = set()
    for u,row in enumerate(rows):
        for b,v,d in row:
            inc[v].append((u,b,d))
            if b<k:
                patterns.add(P[u]+(b,))
    for row in inc:
        row.sort(key=lambda t:len(S[t[0]])+t[2],reverse=True)
    index = BalancedMarks(rows)
    extra = BalancedMarks(rows,method='chain')
    ready = BalancedMarks(rows,incoming=inc)
    assert index.grammar.pair == extra.grammar.pair == ready.grammar.pair
    assert index.targets == extra.targets == ready.targets
    g = index.grammar
    M = g.length[index.root]
    e = sum(map(len,rows))
    assert M <= len(text)*(len(text)+1)
    assert g.height[index.root] <= 11*(M-1).bit_length()
    avl = MarkIndex(rows)
    n = len(w)
    marks = rng.sample(range(n), rng.randrange(n+1))
    base = index.shortest(iter(marks))
    assert avl.shortest(marks) == base
    assert index.shortest(marks[::-1]) == base
    full = Deletions(index,marks,len(marks))
    assert len(full.low)==len(patterns)
    target = {}
    for token,size,start,copies in index.targets:
        a = full.by_token[token]
        x = w[start:start+size]
        starts = [i for i in range(n-size+1) if w[i:i+size]==x]
        assert start == starts[0] and len(starts)==copies
        assert set(a.marks) == {p for p in marks if any(i<=p<i+size for i in starts)}
        for p,i in zip(a.marks,a.crossings):
            assert i == max(j for j in starts if j<=p<j+size)
        target[x] = token
    assert set(target)==patterns
    return (len(g.pair)+e-1)//e


if __name__ == '__main__':
    high = max(check(w) for n in range(8) for w in canon(n))
    for _ in range(120):
        k = rng.randrange(1,11)
        w = list(range(k))+[rng.randrange(k) for _ in range(rng.randrange(35))]
        rng.shuffle(w)
        high = max(high,check(tuple(w)),check(tuple(k-1-x for x in reversed(w))))
    print('1396 graphs. Maximum ceiling of total grammar symbols per arc', high)
    for h in (1,12,60):
        w = (0,0,0,1,0,0,0,0)
        edges = padded(w,h)
        idx = BalancedMarks(edges)
        scale = 1<<h
        marks = [(1<<i)-1 for i in range(h)]+[scale-1,4*scale-1]
        a = Deletions(idx,marks,1)
        assert idx.shortest(marks) == (5*scale-1,8*scale,1)
        assert a.profile[0].start==5*scale-1
        assert a.profile[1].stop-a.profile[1].start==1
        print(idx.n, sum(map(len,edges)), len(idx.grammar.pair), idx.grammar.height[idx.root])
