"""Direct checks of periodic oscillations and the sampled-sweep argument."""
from collections import Counter
from itertools import product
from random import Random

from bijective_check import duval, runs, order
from edit_window_check import cyclic_rows
from multiple_edits_check import lcs
from oscillation import quartet, block, sliding, base_groups, base_runs


def output(s, mode):
    factors = duval(s) if mode == 'B' else [s+('$' if mode == 'S' else '')]
    return ''.join(c for _, c in cyclic_rows(factors))


def check_quartet(h, m, zeros):
    a, b, c, d = words = quartet(h, m, zeros)
    assert duval(a) == [a] and duval(b) == [a, '0']
    assert duval(c) == [c] and duval(d) == [d]
    for s, power, high in [(a, m, False), (c, m, True), (d, m+1, False)]:
        double = s+s
        interval = ''.join(s[i-1] for i in order([s]) if double.startswith('0110', i))
        assert interval == block(h, power, high)
    predicted = base_groups(h, m, zeros)
    assert ''.join(predicted.values()) == output(a, 'C')
    assert runs(predicted['111']) == 2*h+2+2*((h-2)//2)
    base = base_runs(h)
    for mode in 'CSB':
        out = [output(s, mode) for s in words]
        r = base+(mode == 'S')
        assert list(map(runs, out)) == [r, r+(mode != 'C'), r+2*h, r]
        if h <= 3:
            delta = len(out[2])+len(out[3])-2*lcs(out[2], out[3])
            assert delta >= 2*h+1


def check_sliding(h, steps):
    w = len(quartet(h, h+2)[2])+steps+2
    text = sliding(h, w, steps)
    assert len(text) == w+steps
    for mode in 'CSB':
        profile = [runs(output(text[i:i+w], mode)) for i in range(steps+1)]
        base = profile[1]
        cycle = [base+2*h, base, base+(mode != 'C')]
        assert profile == [cycle[i % 3] for i in range(steps+1)]
        assert sum(abs(a-b) for a, b in zip(profile, profile[1:])) >= steps*h


def projected(text, length):
    """Compare every suffix in a chunk to its state on the common word."""
    q = len(text)-length
    y = text[q:]
    cap = 4*len(text)+3

    def rows(factors):
        out = []
        for f in factors:
            copies = f*(cap//len(f)+2)
            out.extend((copies[i:i+cap], f[i-1]) for i in range(len(f)))
        return out

    cycles = duval(y)
    boundary = {}
    factors_at = {}
    k = 0
    for j, f in enumerate(cycles):
        if j == 0 or f != cycles[j-1]:
            left = k
        boundary[k] = left
        factors_at[k] = cycles[j:]
        k += len(f)
    boundary[k] = k
    factors_at[k] = []
    fixed = rows(cycles)
    states = []
    for i in range(q+1):
        factors = duval(text[i:])
        z = i
        j = 0
        while z < q:
            z += len(factors[j])
            j += 1
        k = z-q
        assert factors[j:] == factors_at[k]
        cut = boundary[k]
        assert not states or states[-1] >= cut
        states.append(cut)
        root = factors_at[cut][0] if cut < length else '$'
        continuation = root*(cap//len(root)+1)
        state = [((y[r:cut]+continuation)[:cap], y[r-1]) for r in range(cut)]
        state += fixed[cut:]
        actual = rows(factors)[q-i:]
        assert actual[k:] == state[k:]
        for r in range(k):
            assert actual[r][0].startswith(y[r:k])
            assert state[r][0].startswith(y[r:k])
            if r not in (0, cut):
                assert actual[r][1] == state[r][1]
    return states


def sampled(y, states, q, D):
    """Test interval-by-interval deletion and global separation of charges."""
    n = len(y)
    cap = 4*n+3
    def inf(s):
        return (s*(cap//len(s)+1))[:cap]

    cuts = {}
    periodic, labels, succ = [], [], []
    last = None
    for f in duval(y):
        a = len(labels)
        if f != last:
            cuts[a] = f
            last = f
        for i in range(len(f)):
            periodic.append(inf(f[i:]+f[:i]))
            labels.append(f[i-1])
            succ.append(a+(i+1) % len(f))
    cuts[n] = '$'
    physical = [y[i-1] for i in range(n)]
    whole = [inf(y[i:]+y[:i]) for i in range(n)]
    samples = [(s[:D], c) for s, c in zip(whole+periodic, physical+labels)]
    counts = Counter(samples)
    best = {}
    for (s, c), v in counts.items():
        best[s] = max((v, c), best.get(s, (-1, '')))
    mark = {i % n for i, (s, c) in enumerate(samples) if best[s][1] != c}
    assert (D+1)*len(mark) <= 2*n*((2*n).bit_length()-1)

    def state(t):
        return ([(y[i:t]+inf(cuts[t]))[:cap] for i in range(t)]+periodic[t:],
                physical[:t]+labels[t:])

    def residual(keys, letters, drop):
        return ''.join(letters[i] for i in sorted(range(n), key=lambda k: (keys[k], -k))
                       if i not in drop)

    paid = set()
    for r, l in zip(states, states[1:]):
        if r == l:
            continue
        a, b = state(r)
        z, w = state(l)
        drop = mark | {i for i in range(n) if b[i] != w[i]}
        assert all(i in cuts and l <= i < r for i in drop-mark)
        cur = r
        for nxt in sorted((i for i in cuts if l <= i < r), reverse=True):
            old, before = state(cur)
            new, after = state(nxt)
            low, high = inf(cuts[cur]), inf(cuts[nxt])
            good = len(cuts[nxt]) > q and low[:2*q] == high[:2*q]
            for i in range(cur):
                if i in drop:
                    continue
                d = cur-i
                assert before[i] == after[i]
                for j in range(cur, n):
                    if j in drop or before[i] == before[j]:
                        continue
                    if (old[i], -i) < (old[j], -j) and (new[i], -i) > (new[j], -j):
                        assert d < D
                        e = j
                        for t in range(d):
                            assert y[i+t] == y[e]
                            e = succ[e]
                        assert low < periodic[e] < high
                        if good and d >= q:
                            assert e not in paid
                            paid.add(e)
                        drop.add(i)
                        break
            cur = nxt
        assert residual(a, b, drop) == residual(z, w, drop)
    for e in paid:
        p = e
        for _ in range(q-1):
            p = succ[p]
            assert p not in paid
    assert len(paid)*q <= n
    return len(paid)


def main():
    quartets = windows = trials = costs = 0
    for h in range(2, 13):
        for m in (h+2, h+3, 3*h+1):
            for zeros in (5, 6, 9):
                check_quartet(h, m, zeros)
                quartets += 1
        check_sliding(h, 13)
        windows += 14
    print('quartets, windows per convention', quartets, windows)
    for abc, limit in [('01', 10), ('012', 6)]:
        for n in range(2, limit+1):
            for z in product(abc, repeat=n):
                text = ''.join(z)
                for w in {n-1, (n+1)//2}:
                    indices = projected(text, w)
                    costs += sampled(text[-w:], indices, 1, n)
                    trials += 1
    rng = Random(231)
    for _ in range(500):
        n = rng.randrange(10, 65)
        text = ''.join(rng.choices('0001112', k=n))
        w = rng.randrange(n//2, n)
        y = text[-w:]
        indices = projected(text, w)
        costs += sampled(y, indices, 2, rng.randrange(3, w+1))
        # Also test arbitrary nonmonotone spacing between sampled states.
        allcuts = {w}
        i = 0
        prev = None
        for f in duval(y):
            if f != prev:
                allcuts.add(i)
                prev = f
            i += len(f)
        indices = sorted((i for i in allcuts if rng.randrange(3)), reverse=True)
        costs += sampled(y, indices, 1, w+1)
        trials += 2
    print('sampled paths and paid endpoints', trials, costs)


if __name__ == '__main__':
    main()
