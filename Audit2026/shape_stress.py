"""Literal factor coverage, grammar round trips and five-letter arithmetic."""
from math import gcd, isqrt
from random import Random

from Transversals.linear import Grammar, certify
from Transversals.shapes import normalized
from Transversals.normal_check import postorder


def universal(w):
    masks = {}
    for i, x in enumerate(w):
        masks[x] = masks.get(x, 0) | 1 << i
    for length in range(2, len(w)+1):
        supports = {}
        for i in range(len(w)-length+1):
            t = w[i:i+length]
            supports[t] = supports.get(t, 0) | ((1 << length)-1) << i
        if any(all(m & ~s for m in masks.values()) for s in supports.values()):
            return False
    return True


def random_checks():
    rng = Random(61174)
    changed = accepted = max_n = 0
    for _ in range(500):
        # Reuse an arbitrary earlier rule, making the last one mandatory.
        words = [()]
        for x in range(rng.randrange(2, 13)):
            u = words[-1]
            v = rng.choice(words)
            t = rng.randrange(3)
            w = (u+((x,)+u)*rng.randrange(2, 6) if not t else
                 (u+(x,)+v if t == 1 else v+(x,)+u))
            if len(w) > 85:
                break
            words.append(w)
        w = words[-1]
        max_n = max(max_n, len(w))
        assert universal(w)
        g = certify(w)
        assert isinstance(g, Grammar)
        assert normalized(postorder(g.rules, g.root))
        k = len(set(w))
        perm = list(range(k))
        rng.shuffle(perm)
        assert certify(tuple(perm[c] for c in w)) == g
        assert universal(w[::-1])
        assert isinstance(certify(w[::-1]), Grammar)
        j = rng.randrange(len(w))
        v = w[:j]+(rng.randrange(k+1),)+w[j+1:]
        changed += v != w
        ok = universal(v)
        accepted += ok
        assert ok == isinstance(certify(v), Grammar) == isinstance(certify(v[::-1]), Grammar)
    print('500 trials, max length, edits, accepted after replacement', max_n, changed, accepted)


def arithmetic():
    # Compare exact restricted-product histograms to the oriented-pair sum
    # before discarding endpoints or estimating the interval size.
    lengths = [*range(1, 150), 210, 719, 720, 2310, 5040, 8191, 10080]
    lim = max(lengths)
    pairs = [0]*(lim+1)
    for i in range(3, lim+1):
        for j in range(3*i, lim+1, i):
            pairs[j] += 1
    for n in lengths:
        exact = sum(pairs[i]*pairs[n-i] for i in range(n+1))
        oriented = 0
        for u in range(3, isqrt(n)+1):
            for v in range(3, isqrt(n-u*u)+1):
                if n % gcd(u, v):
                    continue
                for a in range(u*u, n-v*v+1, u):
                    if (n-a) % v == 0:
                        oriented += (1 if a == u*u else 2)*(1 if n-a == v*v else 2)
        assert exact == oriented
    print('oriented double products', len(lengths), 'through', lim)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    random_checks()
    arithmetic()
