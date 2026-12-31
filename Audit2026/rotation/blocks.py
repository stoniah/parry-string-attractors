"""Reference comparisons spell periodic prefixes literally. No repository imports."""
from collections import Counter
from itertools import product
from random import Random

stats = Counter()


def words(limit):
    for n in range(1, limit + 1):
        for letters in product('ab', repeat=n):
            yield ''.join(letters)


def peel(x, p):
    i = 0
    while x.startswith(p, i):
        i += len(p)
    return i // len(p), x[i:]


def sample(p, y, w, k):
    q = len(p)
    a, u = peel(y, p)
    b, v = peel(w, p)
    assert len(u) >= len(v) + q and u[:q] != p and v[:q] != p
    low = u[:q] < p
    high = v[:q] > p
    left = min(k+1, max(0, k+b-a))
    right = min(k+1, max(0, a-b))
    tie = (b <= a <= b+k) and u < v
    predicted = low * left + high * right + tie
    assert len(y) > k*q + len(w)
    direct = sum(y < p*j + w for j in range(k+1))
    assert predicted == direct, (p, y, w, k)
    stats['counts'] += 1
    stats['flip_U'] += ((not low) * left + high * right + tie != direct)
    stats['flip_V'] += (low * left + (not high) * right + tie != direct)
    stats['drop_tie'] += (predicted - tie != direct)


def test_progressions():
    # 80 exceeds both the distinguishing length for these periods and
    # every tested finite threshold length plus the stripped prefix.
    tails = sorted({(x*80)[:80] for x in words(5)})
    for p in words(4):
        limit = (p*80)[:80]
        for side in [[y for y in tails if y < limit], [y for y in tails if y > limit]]:
            if not side:
                continue
            exponents = [peel(y, p)[0] for y in side]
            assert exponents == sorted(exponents, reverse=side[0] > limit)
            for y in side:
                for w in ['', *words(5)]:
                    for end in ['!', '~']:
                        for k in range(5):
                            sample(p, y, w+end, k)
    print("exhaustive", dict(stats))
    rng = Random(991214)
    for _ in range(5000):
        p = ''.join(rng.choices('abc', k=rng.randint(1, 21)))
        a, b, k = (rng.randrange(70) for _ in range(3))
        # Force unequal exponents, aligned mismatches and both end symbols.
        d = rng.choice('abc'.replace(p[0], ''))
        u = d + ''.join(rng.choices('abc', k=60))
        y = p*a + u*60
        w = p*b + u[:rng.randrange(62)] + rng.choice('!~')
        sample(p, y, w, k)


def test_wrap():
    for f in words(12):
        if any(f[i:]+f[:i] <= f for i in range(1, len(f))):
            continue
        for c in range(2, len(f)+1):
            for q in range(1, c):
                p = f[c-q:c]
                tail = f[c:] + f[:q]
                assert tail != (p*len(tail))[:len(tail)]
                stats['wraps'] += 1
                stats['short_extension'] += (len(f)-c < q)


if __name__ == '__main__':
    test_progressions()
    print('exhaustive and seeded', dict(stats))
    assert all(stats[x] for x in ['drop_tie', 'flip_U', 'flip_V'])
    test_wrap()
    print('wraps', stats['wraps'], 'including short extensions', stats['short_extension'])
