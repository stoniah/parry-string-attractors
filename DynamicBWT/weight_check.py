"""Exact integer windows for a small three-table binary spelling."""
from itertools import permutations, product, combinations
from functools import lru_cache
from random import Random

# Toy instance. Only three overlaps vary. All longer interiors exceed J,
# so we can sample unrelated Euler circuits without fixing port advice.
RADIX = (8, 3, 3, 3)
CHOICES = [p+q for p in permutations((2, 3)) for q in permutations((0, 1))]
LENGTHS = (240, 264, 288)
J = 308


def spectrum(word, cyclic, limit=J):
    """Sort literal windows as integers and count distinct prefixes."""
    if not cyclic:
        # Shorter windows missed at the right are all zeros.
        assert word.startswith('0'*limit) and word.endswith('0'*limit)
    data = word + word[:limit-1] if cyclic else word
    mask = (1 << limit)-1
    v = int(data[:limit], 2)
    windows = [v]
    for b in data[limit:]:
        v = (v*2 & mask) + int(b)
        windows.append(v)
    windows.sort()
    diff = [0]*(limit+2)
    diff[1] = 1
    for a, b in zip(windows, windows[1:]):
        diff[limit+1-(a ^ b).bit_length()] += 1
    for j in range(1, limit+1):
        diff[j] += diff[j-1]
    return diff[:limit+1]


def circuit(choices, rng):
    graph = {}
    for u in product(*map(range, RADIX)):
        for i in range(4):
            b = u[i]
            if i:
                dest = list(range(3))
            elif b >= 4:
                dest = [b, (b-3) % 4, 4+(b-3) % 4]
            else:
                p = choices[u[1]] if u[2:] == (0, 0) else CHOICES[0]
                dest = [b, b+4, p[b]]
            rng.shuffle(dest)
            graph[i, u] = [((i+1) % 4, u[:i]+(a,)+u[i+1:]) for a in dest]
    stack, path = [(0, (7, 2, 2, 2))], []
    while stack:
        nxt = graph[stack[-1]]
        if nxt:
            stack.append(nxt.pop())
        else:
            path.append(stack.pop())
    assert len(path) == 1+3*len(graph) and path[0] == path[-1]
    tokens = [(i, u[i]) for i, u in reversed(path[1:])]
    seam = [(0, 7), (1, 2), (2, 2), (3, 2), (0, 7)]
    data = tokens+tokens[:4]
    a = next(i for i in range(len(tokens)) if data[i:i+5] == seam)
    return tokens[a:]+tokens[:a]


@lru_cache(None)
def tile(i, b):
    bits = ['0']*(80+(24*b if i == 1 else 0))
    bits[20:26] = '011110'
    bits[28+8*i+b] = '1'
    if not i and b < 4:
        bits[4*(b+1)-1] = bits[-1-b] = '1'
    return ''.join(bits)


def impulse(p, stride=4):
    return [sum(max(0, d-i-stride*(v+1)) for i, v in enumerate(p))
            for d in range(21)]


def verify_guards(rng):
    found, tails, weights = {}, set(), set()
    for tables in product(CHOICES, repeat=3):
        tokens = circuit(tables, rng)
        word = ''.join(tile(*v) for v in tokens)
        word = word[21:]+word[:21]
        assert max(map(len, word.split('0'))) == 4
        profile = spectrum(word, True)
        core = word + word[:368+4]
        assert core.startswith('11110') and core.endswith('01111')
        padded = '0'*J + '1'*5 + core + '1'*11 + '0'*J
        weights.add((len(padded), padded.count('1')))
        assert (padded+padded).find(padded, 1) == len(padded)
        linear = spectrum(padded, False)
        assert linear == spectrum(padded, True)
        tails.add(tuple(x-y for x, y in zip(linear, profile)))
        found[tables] = profile
    assert len(tails) == len(weights) == 1
    comparisons = 0
    for a, b in combinations(found, 2):
        i = next(i for i in range(3) if a[i] != b[i])
        m = LENGTHS[i]
        change = [found[a][m+d]-found[b][m+d] for d in range(21)]
        assert any(change)
        assert change == [x-y for x, y in zip(impulse(a[i]), impulse(b[i]))]
        comparisons += 1
    print('toy profiles', len(found), 'pairs', comparisons, 'length and weight', weights.pop())


def redirected(tokens):
    # Change the third permutation at U = (2,0,0) only. Send each
    # changed edge to the old successor of the edge with its new
    # destination and type. This preserves all state pairings.
    path = tokens+tokens[:4]
    sites = {}
    for i, (phase, b) in enumerate(tokens):
        if phase == 0 and b < 4 and [d for _, d in path[i+1:i+5]] == [2, 0, 0, CHOICES[0][b]]:
            sites[b] = i
    assert len(sites) == 4
    nxt = list(range(1, len(tokens)))+[0]
    for b in range(4):
        old = CHOICES[0].index(CHOICES[-1][b])
        nxt[sites[b]] = (sites[old]+1) % len(tokens)
    orbit = [0]
    while nxt[orbit[-1]]:
        orbit.append(nxt[orbit[-1]])
    if len(orbit) == len(tokens):
        return [tokens[i] for i in orbit]


def verify_ports(rng):
    # Stretch phase one so the last observation can also see interiors
    # of four full tiles. At L=368 even the longest adjacent pair fits.
    def observed(tokens):
        word = ''.join(tile(i, b)+('0'*80 if (i, b) == (1, 2) else '')
                       for i, b in tokens)
        return spectrum(word, True, 388)[368:]

    expected = [x-y for x, y in zip(impulse(CHOICES[-1]), impulse(CHOICES[0]))]
    assert any(expected)
    checked = 0
    controls = 0
    for _ in range(100):
        tokens = circuit([CHOICES[0]]*3, rng)
        other = redirected(tokens)
        if other is None:
            continue
        a, b = observed(tokens), observed(other)
        assert [x-y for x, y in zip(b, a)] == expected
        checked += 1
        controls += b != observed(circuit([CHOICES[0]]*2+[CHOICES[-1]], rng))
        if checked == 5:
            break
    assert checked == 5 and controls
    print('fixed pairings', checked, 'different with fresh tours', controls)


def small_counts():
    # A282949 and A283502 include all weights and nonprimitive periods.
    finite = [1, 2, 2, 3, 4, 5, 7, 9, 13, 18, 25, 34, 48]
    periodic = [1, 2, 2, 4, 3, 7, 6, 13, 13, 23, 25, 47, 51]
    for n in range(1, len(finite)+1):
        a, b = set(), set()
        for bits in product('01', repeat=n):
            w = ''.join(bits)
            linear = tuple(len({w[i:i+j] for i in range(n-j+1)}) for j in range(1, n+1))
            circular = tuple(len({(w+w)[i:i+j] for i in range(n)}) for j in range(1, n+1))
            assert spectrum(w, True, n)[1:] == list(circular)
            assert spectrum(w[::-1], True, n)[1:] == list(circular)
            assert circular[-1] == (w+w).find(w, 1)
            a.add(linear)
            b.add(circular)
        assert (len(a), len(b)) == (finite[n-1], periodic[n-1])
    print('OEIS prefixes through', len(finite))


def singleton():
    for n in range(2, 41):
        profiles = set()
        for i in range(n):
            w = '0'*i+'1'+'0'*(n-1-i)
            profiles.add(tuple(len({w[h:h+j] for h in range(n-j+1)})
                               for j in range(1, n+1)))
        assert len(profiles) == n//2


def small_gaps():
    count = 0
    for k in range(2, 6):
        a = 7
        n = 4*k*a
        for gaps in combinations(range(a, 2*a), k-1):
            core = '1'+''.join('0'*(d-1)+'1' for d in gaps)
            w = '0'*(2*a)+core+'0'*(n-2*a-len(core))
            assert (w+w).find(w, 1) == n
            for j in range(1, 2*a+1):
                expected = 1+j+sum(max(0, j-d) for d in gaps)
                assert len({w[i:i+j] for i in range(n-j+1)}) == expected
                assert len({(w+w)[i:i+j] for i in range(n)}) == expected
            count += 1
    print('literal gap profiles', count)


if __name__ == '__main__':
    small_counts()
    singleton()
    small_gaps()
    assert len({tuple(impulse(p)) for p in CHOICES}) == len(CHOICES)
    assert len({tuple(impulse(p, 1)) for p in CHOICES}) < len(CHOICES)
    verify_ports(Random(9032))
    verify_guards(Random(9031))
