"""Literal end sets, counts, triangular substitution and interval scores."""
from collections import Counter
from random import Random
import sys
from oc_links import build, canon, OccurrenceIndex
from Transversals.weighted import WeightedIndex
from Transversals.compact_demo import padded

rng = Random(4891)
stats = Counter()


def starts(w, x):
    return [i for i in range(len(w)-len(x)+1) if w[i:i+len(x)] == x]


def inverse_row(p, words):
    spans = sorted((i, -(i+len(x))) for x in words if p != x for i in starts(p, x))
    end = 0
    row = Counter({p: 1})
    for i, stop in spans:
        if -stop <= end:
            continue
        row[p[i:-stop]] -= 1
        if i < end:
            assert p[i:end] in words
            row[p[i:end]] += 1
        end = -stop
    return [row[x] for x in words]


def check(w, full=True):
    text, _, _, P, _, rows, links = build(w)
    words = [P[v]+(a,) for v, row in enumerate(rows) for a, _, _ in row]
    m, n = len(words), len(w)
    g = OccurrenceIndex(rows)
    assert g.links == links
    freq = []
    for x, word in zip(words, g.words):
        positions = starts(text, x)
        freq.append(len(positions))
        assert (word.start+1,word.stop+1,word.copies) == (positions[0],positions[0]+len(x),len(positions))
    weights = [rng.randrange(-33,34) for _ in words]
    h = WeightedIndex(rows, weights)
    score = [[0]*(n+1) for _ in range(n+1)]
    for x, a in zip(words, weights):
        for i in starts(w, x):
            score[i][i+len(x)] += a
    for i in reversed(range(n+1)):
        for j in range(i,n+1):
            if i < j:
                score[i][j] += score[i][j-1] + score[i+1][j] - score[i+1][j-1]
            assert h.query(i,j) == score[i][j], (w,i,j)
            stats["intervals"] += 1
    stats["words"] += 1
    if not full:
        return
    mat = [[len(starts(u,x)) for x in words] for u in words]
    inverse = [None]*m
    for i in sorted(range(m),key=lambda j:len(words[j])):
        row = [int(i==j) for j in range(m)]
        for j, k in enumerate(mat[i]):
            if k and i != j:
                row = [a-k*b for a,b in zip(row,inverse[j])]
        assert row == inverse_row(words[i],words)
        assert sum(map(abs,row)) <= 2*len(words[i])
        inverse[i] = row
    for j in range(m):
        assert sum(freq[i]*abs(inverse[i][j]) for i in range(m) if i!=j) <= 3*freq[j]
    for inv, matrix in enumerate([mat,inverse]):
        for tr, vectors in enumerate([matrix,zip(*matrix)]):
            literal = [sum(a*b for a,b in zip(row,weights)) for row in vectors]
            assert literal == g.apply(weights, inverse=inv, transpose=tr)
    stats["matrices"] += 1


def signs(k):
    u = sum(((0,1,5+i) for i in range(k)),())
    b = (2,)+u
    yield b+(3,)+b+(4,)+u+(4,), b+(4,), (0,), -k
    b = sum(((5+i,0,1,5+k+i) for i in range(k)),())
    aux = sum(((5+i,0,4) for i in range(k)),())
    yield b+(2,)+b+(3,)+b[1:]+(3,1)+aux, b+(3,), (0,1), k


def stress(full):
    for k in range(2, 17 if full else 5):
        for w, x, y, expected in signs(k):
            _, _, _, P, _, rows, _ = build(w)
            words = [P[v]+(a,) for v,row in enumerate(rows) for a,_,_ in row]
            col = OccurrenceIndex(rows).apply([int(p==y) for p in words], inverse=True)
            assert col[words.index(x)] == expected
            assert inverse_row(x, words)[words.index(y)] == expected
            stats["families"] += 1
    for depth in (1, 15, 60):
        w = (0,1,0,2,2,0,0,1)
        rows = padded(w, depth)
        scale = 1 << depth
        W = [int(v==0 and a==depth) for v,row in enumerate(rows) for a,_,_ in row]
        h = WeightedIndex(rows, W)
        assert h.n == (len(w)+1)*scale-1
        points = [(i+1)*scale-1 for i,a in enumerate(w) if a==0]
        for _ in range(200):
            l, r = sorted(rng.randrange(h.n+1) for _ in range(2))
            assert h.query(l,r) == sum(l<=p<r for p in points)
            stats["compressed"] += 1


if __name__ == "__main__":
    full = '--extended' in sys.argv
    for n in range(10 if full else 7):
        for w in canon(n):
            check(w, n<=8)
    for _ in range(240 if full else 15):
        k = rng.randrange(1,8)
        w = list(range(k))+[rng.randrange(k) for _ in range(rng.randrange(24))]
        rng.shuffle(w)
        check(tuple(w))
        check(tuple(k-1-x for x in reversed(w)), False)
    stress(full)
    print(dict(stats))
