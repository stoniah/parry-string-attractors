"""Independent period-doubling oracle. Run with the project root on PYTHONPATH.

python3 -B Audit2026/pd_oracle.py --baseline-only    # omit the candidate histogram
python3 -B Audit2026/pd_oracle.py                    # include the candidate histogram
python3 -B Audit2026/pd_oracle.py --deep             # all lengths through 127

Only candidate calls use project code. All small expected values come from
actual substrings of substituted blocks, with no phase projection or trim
rule in the truth calculation. Assertions must be enabled.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

SEED = 926107


def blocks(n):
    a, b = "0", "1"
    while len(a) < n:
        a, b = a + b, a + a
    return a, b


def distribution(n, doubled=False):
    """Return exact frequencies and 1-based witness starts in the fixed point.

    A and B have equal length m >= n and common prefix of length m-1 by
    induction. Thus an offset's window depends only on its starting block,
    even across a boundary. The prefix ABA supplies both types of start.
    The limiting 1 density p solves p=(1-p)/2 by contraction. Consequently
    each A offset has mass 2/(3m) and each B offset mass 1/(3m).
    """
    a, b = blocks(n * (1 + doubled))
    m = len(a)
    assert a[:-1] == b[:-1] and a[-1] != b[-1]
    d = a + b + a
    weights = Counter()
    witnesses = {}
    for i in range(2*m):
        w = d[i:i+n]
        witnesses.setdefault(w, i+1)
        weights[w] += 2 if i < m else 1
    mass = {w: Fraction(v, 3*m) for w, v in weights.items()}
    assert sum(mass.values()) == 1
    return mass, witnesses


def supports(w):
    """One bit mask per distinct substring, unioning occurrence positions."""
    seen = {}
    for i in range(len(w)):
        lo = 1 << i
        for j in range(i+1, len(w)+1):
            t = w[i:j]
            seen[t] = seen.get(t, 0) | ((1 << j) - lo)
    # A hit in a subset also hits every superset.
    keep = []
    for m in sorted(set(seen.values()), key=int.bit_count):
        if not any(k & m == k for k in keep):
            keep.append(m)
    return keep


def pair_set(req, n):
    ans = set()
    for i in range(n):
        choices = (1 << n) - (2 << i)
        for mask in req:
            if not (mask >> i & 1):
                choices &= mask
        while choices:
            bit = choices & -choices
            ans.add((i+1, bit.bit_length()))
            choices -= bit
    return ans


def shared_constraints(w, full, left=True, right=True):
    req = list(full)
    for x in range(1+left):
        for y in range(1+right):
            if x or y:
                req.extend(m << x for m in supports(w[x:len(w)-y]))
    return req


def hit(req, n):
    return any(all(s & m for s in req)
               for t in combinations(range(n), min(3, n))
               for m in [sum(1 << i for i in t)])


def oracle(w, shared=False):
    req = supports(w)
    n = len(w)
    if shared:
        assert hit(shared_constraints(w, req), n), w
    if len(set(w)) == 1:
        return 1, set()
    pairs = pair_set(req, n)
    if not pairs:
        assert hit(req, n), w
    return (2 if pairs else 3), pairs


def prefix_formula(n):
    return {(a*k, b*k) for a, b, low, high in [
        (3, 6, 14, 24), (2, 3, 8, 12), (1, 2, 5, 8),
        (2, 5, 12, 16), (5, 10, 26, 32), (6, 11, 28, 32)]
        for k in (1 << j for j in range((n+1).bit_length()))
        if low*k <= 2*(n+1) <= high*k}


def scale(n):
    return 1 << (n.bit_length() - 5)


def exceptional(n):
    h = scale(n)
    def tent(t):
        return max(0, min(t+1, 4*h-3-t))
    return sum(tent(n-k*h-1) for k in (16, 16, 20, 24))


def validate(n, value):
    assert isinstance(value, tuple) and len(value) == 2, (n, value)
    for d in value:
        assert isinstance(d, dict)
        assert all(type(k) is type(v) is int and 0 <= k <= 44 and v > 0
                   for k, v in d.items()), (n, d)
    count, weight = value
    assert count.keys() == weight.keys(), n
    assert sum(weight.values()) == 96*scale(n), n
    assert count.get(0, 0) == exceptional(n), n
    assert count.get(44, 0) == int(n+1 == 32*scale(n)), n


def affine(base, n):
    """Extrapolate from *brute* spectra at scales 2 and 4.

    For n=qh+t and t<h-1, two phases give a single trim on q letters,
    h-2-t give both trims on q letters and t give both trims on q+1.
    For t=h-1 one phase admits neither trim and h-1 give both on q+1.
    The change from scale 2 to scale 4 at each endpoint isolates two
    copies of the corresponding both-trims spectrum. This is a separate
    metamorphic check, not a brute-force certificate at huge lengths.
    """
    h = scale(n)
    q, t = divmod(n, h)
    out = []
    for j in (0, 1):
        a, b, c, d = (base[i][j] for i in (2*q, 2*q+1, 4*q, 4*q+3))
        v = {}
        for k in a.keys() | b.keys() | c.keys() | d.keys():
            x, y = a.get(k, 0), b.get(k, 0)
            u, z = c.get(k, 0)-x, d.get(k, 0)-y
            assert u >= 0 and z >= 0 and u % 2 == z % 2 == 0
            num = (2*y + (h-2)*z if t == h-1
                   else 2*x + (h-2-t)*u + t*z)
            if num:
                v[k] = num // 2
        out.append(v)
    return tuple(out)


def run(histogram=None, deep=False):
    from PeriodDoubling.factors import minimum, smallest_pairs
    rng = Random(SEED)
    lengths = set(range(1, 128 if deep else 64))
    selected = range(16, 32) if deep else (16, 17, 20, 21, 24, 25, 30, 31)
    for q in selected:
        lengths.update((4*q, 4*q+3))
    base = {}
    total = shared = 0
    mutation = Counter()
    for n in sorted(lengths):
        mass, starts = distribution(n)
        assert mass == distribution(n, doubled=True)[0], n
        count, weight = Counter(), Counter()
        results = {}
        for w, i in starts.items():
            total += 1
            g, p = oracle(w, shared=n<=32)
            shared += int(n<=32)
            results[w] = p
            assert minimum(i, n) == g and smallest_pairs(i, n) == p, (n, i, w)
            if i == 1 and n >= 2:
                assert prefix_formula(n) == p
                assert (len(p) == 6) == (n >= 15 and not (n & (n+1)))
            if n < 16:
                assert g < 3
                continue
            h = scale(n)
            j = len(p)
            count[j] += 1
            units = mass[w]*96*h
            assert units.denominator == 1
            weight[j] += int(units)
            if 32 <= n <= 63:
                # Deliberately wrong: project to even positions, ignore trims.
                x = i % 2
                q = w[x::2]  # complementing symbols does not affect marks
                untrimmed = pair_set(supports(q), len(q))
                bad = {(2*a+x-1, 2*b+x-1) for a, b in untrimmed}
                mutation['omit_trim_pairs'] += int(bad != p)
                mutation['omit_trim_gamma'] += int(bool(bad) != bool(p))
        for w, p in results.items():
            assert mass[w] == mass[w[::-1]]
            assert results[w[::-1]] == {(n+1-b, n+1-a) for a, b in p}
        if n < 16:
            continue
        truth = dict(count), dict(weight)
        validate(n, truth)
        base[n] = truth
        mutation['equal_word_frequency'] += int(any(
            weight[j] * sum(count.values()) != count[j]*96*scale(n)
            for j in count))
        mutation['omit_zero_bin'] += int(0 in count)
        if histogram is not None:
            got = histogram(n)
            validate(n, got)
            assert got == truth, (n, got, truth)
    assert all(mutation.values()) and len(mutation) == 4
    print('seed', SEED, 'lengths', len(lengths), 'words', total,
          'shared', shared, 'spectra', len(base), 'mutation detections', dict(mutation))
    extra = 0
    for _ in range(48):
        n = rng.randrange(128, 257)
        a, _ = blocks(8192)
        i = rng.randrange(1, len(a)-n+2)
        w = a[i-1:i-1+n]
        g, p = oracle(w)
        assert minimum(i, n) == g and smallest_pairs(i, n) == p, (n, i)
        extra += 1
    print('random larger words', extra)
    # Sanity-check the extrapolation against other brute lengths where present.
    for n in base:
        if n >= 64 and n//4 in selected:
            assert affine(base, n) == base[n], n
    if histogram is None:
        print('baseline only, candidate spectrum not called')
        return
    cases = set()
    for q in selected:
        for exponent in (3, 4, 10, 30, 64, 128, 512):
            h = 1 << exponent
            for t in (0, 1, h//2, h-2, h-1, rng.randrange(h)):
                cases.add(q*h+t)
    for n in sorted(cases):
        expected = affine(base, n)
        got = histogram(n)
        validate(n, got)
        assert expected == got, (n, got, expected)
    print('candidate spectra checked', len(base), 'direct and', len(cases), 'affine')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deep', action='store_true')
    parser.add_argument('--baseline-only', action='store_true')
    args = parser.parse_args()
    if args.baseline_only:
        run(deep=args.deep)
    else:
        from PeriodDoubling.spectrum import histogram
        run(histogram, deep=args.deep)
