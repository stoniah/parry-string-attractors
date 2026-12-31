"""Independent checks for the rare-context bound and weighted partitions."""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def literal(w):
    return [len({w[i:i+j] for i in range(len(w)-j+1)}) for j in range(1, len(w)+1)]


def check(w):
    profile = literal(w)
    t = w + (-1,)
    m = len(t)
    cyclic = [t[i:]+t[:i] for i in range(m)]
    order = sorted(range(m), key=cyclic.__getitem__)
    neighbors, gaps = [], []
    prev = {}

    def length(i, j):
        return 1+next(h for h in range(m) if cyclic[i][h] != cyclic[j][h])

    for rank, i in enumerate(order):
        a = t[i-1]
        if rank and t[order[rank-1]-1] != a:
            neighbors.append(length(order[rank-1], i))
        if a in prev and rank > prev[a]+1:
            gaps.append(length(order[prev[a]], i))
        prev[a] = rank
    restored = [1-j+sum(min(j, v) for v in neighbors)-sum(min(j, v) for v in gaps)
                for j in range(1, m)]
    assert restored == profile
    loss = 0
    for d in range(m):
        votes = defaultdict(Counter)
        for i in range(m):
            votes[cyclic[i][:d]][t[i-1]] += 1
        e = m-sum(max(v.values()) for v in votes.values())
        assert sum(v > d for v in neighbors) <= 2*e
        assert sum(v > d for v in gaps) <= sum(v > d for v in neighbors)
        loss += e
    assert sum(neighbors)+sum(gaps) <= 4*loss
    marks = [i for i, a in enumerate(w) if a != 0]
    for s in range(1, 5):
        cores = Counter(w[i:j+1] for i, j in zip(marks, marks[s-1:]))
        c = max(cores.values(), default=1)
        assert loss <= m*(s+c.bit_length()-1)
        if s == 2 and max(w, default=0) <= 1:
            distances = Counter(j-i for i, j in zip(marks, marks[1:]))
            assert c == max(distances.values(), default=1)
    return tuple(profile)


if __name__ == '__main__':
    tests = 0
    for size, limit in [(2, 10), (3, 7)]:
        for n in range(limit+1):
            for w in product(range(size), repeat=n):
                check(w)
                tests += 1
    rng = Random(8801)
    for _ in range(100):
        w = tuple(rng.choices(range(5), k=rng.randrange(1, 80)))
        assert check(w) == check(w[::-1])
        tests += 2
    print('literal profile and charged-depth tests', tests)
