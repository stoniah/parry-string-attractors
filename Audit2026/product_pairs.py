"""Independent word-language checks of multi-document charge, including empty inputs."""
from functools import lru_cache
from itertools import combinations, product
from random import Random


@lru_cache(maxsize=256)
def graph(text):
    # Quotient suffix trie by right languages. Nonempty branch labels
    # are represented by the longest path into each equivalence class.
    w = '^'+text+'$'
    labels = {}
    for i in range(len(w)):
        for j in range(i, len(w)+1):
            labels.setdefault(w[i:j], set()).add(w[j:])
    longest = {}
    for label, futures in labels.items():
        key = frozenset(futures)
        if len(label) >= len(longest.get(key, '')):
            longest[key] = label
    out = set()
    for key, x in longest.items():
        letters = {y[0] for y in key if y}
        if len(letters) > 1:
            out.update((x, z) for z in letters)
    return out


def check(words):
    markers = '^'+'0123456789'[:len(words)-1]+'$'
    text = ''.join(w+m for w, m in zip(words, markers[1:]))[:-1]
    result = graph(text)
    local = [graph(w) for w in words]
    sizes = [min(len(g), len(graph(w[::-1]))) for g, w in zip(local, words)]
    paid = {(x, markers[i+1] if z == '$' else z)
            for i, g in enumerate(local) for x, z in g if x}
    extra = {edge for edge in result-paid if edge[0]}
    cap = 0
    for i, j in combinations(range(len(words)), 2):
        cap += (sizes[i]-1)*(sizes[j]-1)
        pair = graph(words[i]+markers[i+1]+words[j])
        witnessed = {(x, markers[j+1] if z == '$' else z)
                     for x, z in pair if x} - paid
        assert len(witnessed) <= (sizes[i]-1)*(sizes[j]-1)
        extra -= witnessed
    assert not extra
    assert 2*len(result) <= 2*(sum(map(len, local))+cap) <= sum(sizes)**2
    return sum(bool(x) for x, _ in result-paid)


universe = [''.join(w) for j in range(4) for w in product('ab', repeat=j)]
total = sum(check(ws) for ws in product(universe, repeat=3))
rng = Random(83913)
for _ in range(500):
    ws = [''.join(rng.choices('abcd', k=rng.randrange(8)))
          for _ in range(rng.randrange(1, 9))]
    total += check(ws)
    total += check([w[::-1] for w in reversed(ws)])
print('joins', len(universe)**3+1000, 'extra edges', total)
