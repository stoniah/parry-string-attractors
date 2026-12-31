"""Two independent profile checks, one on the spelled binary word."""
from collections import Counter, defaultdict
from random import Random

from gaps_check import profile
from tiles import contexts, cycle, encode, size, target, tile


def differences(t, active):
    changes = Counter()
    for i, u in active:
        m = target(t, i, u)
        changes[m] -= 2
        for bit in (0, 1):
            a = size(t, i, bit)
            changes[m+a] += 2
            changes[m+2*a] -= 1
    return changes


def from_tokens(t, active):
    tokens = cycle(t, active)
    result = Counter()
    data = tokens*2
    for length in range(t-1, t+3):
        edges = defaultdict(set)
        for i in range(len(tokens)):
            w = tuple(data[i:i+length])
            edges[w].add((data[i-1][1], data[i+length][1]))
        for w, e in edges.items():
            a = len(e) + 1 - len({x for x, _ in e}) - len({y for _, y in e})
            if a:
                result[sum(size(t, *v) for v in w)] += a
    return result


def decode(t, d, base):
    current = Counter()
    answer = set()
    for i, u in sorted(contexts(t), key=lambda x: target(t, *x)):
        m = target(t, i, u)
        difference = d[m+1]-2*d[m]+d[m-1] - (base[m+1]-2*base[m]+base[m-1])
        new = difference-current[m]
        assert new in (0, -2)
        if new:
            answer.add((i, u))
            current.update(differences(t, {(i, u)}))
    return answer


def exhaustive():
    t = 4
    choices = contexts(t)
    keys = sorted(target(t, *x) for x in choices)
    assert len(set(keys)) == len(keys)
    base = from_tokens(t, set())
    fingerprints = set()
    for mask in range(1 << len(choices)):
        active = {x for i, x in enumerate(choices) if mask >> i & 1}
        d = from_tokens(t, active)
        fingerprints.add(tuple(d[m] for m in keys))
        d.subtract(base)
        assert d == differences(t, active)
    assert len(fingerprints) == 1 << len(choices)
    print('token fingerprints', len(fingerprints), flush=True)


def mutants():
    t = 4
    choices = contexts(t)
    # Dropping the phase term from every tile merges target lengths.
    zero_phase = {target(t, i, u) - sum(range(t)) + i for i, u in choices}
    assert len(zero_phase) < len(choices)

    # Erase the final data bit in every tile, keeping all lengths fixed.
    def damaged(active):
        circle = ''.join(tile(t, *v)[:-1] + '0' for v in cycle(t, active))
        limit = max(target(t, i, (1 << t)-1) for i in range(t))
        return profile(circle + circle[:limit+1])

    active = {min(choices, key=lambda x: target(t, *x))}
    m = target(t, *next(iter(active)))
    a, b = damaged(set()), damaged(active)
    delta = [b[j]-a[j] for j in (m-1, m, m+1)]
    observed = delta[2]-2*delta[1]+delta[0]
    assert observed != -2
    print('mutants', len(zero_phase), 'of', len(choices), 'targets, first change', observed)


def binary(t, trials):
    rng = Random(2301)
    w, limit = encode(t, set())
    base = profile(w)
    choices = contexts(t)
    for count in trials:
        active = set(rng.sample(choices, count if count else len(choices)))
        new, hi = encode(t, active)
        assert hi == limit and len(w) == len(new)
        d = profile(new)
        assert decode(t, d, base) == active
        change = differences(t, active)
        assert all(d[i+1]-2*d[i]+d[i-1] == base[i+1]-2*base[i]+base[i-1]+change[i]
                   for i in range(min(target(t, *x) for x in choices), hi+1))
    print('binary', t, len(choices), len(w), len(trials), flush=True)


if __name__ == '__main__':
    exhaustive()
    mutants()
    binary(4, [1, 2, 4, 6, 9, 0])
    binary(6, [40])
