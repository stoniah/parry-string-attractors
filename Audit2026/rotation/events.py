"""Abstract dependency check of the external §8.3 scheduling rule."""
import itertools
import random

NODES = [''.join(seq) for n in range(1, 5)
         for seq in itertools.product('012', repeat=n)]


def terms(m):
    # Selected edges have arbitrary witnesses. Ancestors may be absent.
    # Include every potential extreme even behind currently nonempty gaps.
    kids = {}
    for c in sorted(m):
        kids.setdefault(c[:-1], []).append(c)

    def chain(c, extreme):
        if not c:
            return ()
        result = []
        while True:
            result.append((c, m[c]))
            if c not in kids:
                return tuple(result)
            c = kids[c][extreme]

    result = {}
    for parent, children in kids.items():
        for lo, hi in zip([''] + children, children + ['']):
            result[parent, lo, hi] = chain(lo, -1), chain(hi, 0)
    return result


def missed(a, b, mode):
    dif = {c for c in a.keys() | b.keys()
           if a.get(c) != b.get(c) and not (mode == 1 and c in a and c in b)}

    def touched(t):
        p, lo, hi = t
        for c in dif:
            if c[:-1] == p and (not lo or lo <= c) and (not hi or c <= hi):
                return True
            if mode != 2 and ((lo and c.startswith(lo)) or (hi and c.startswith(hi))):
                return True
        return False

    before, after = terms(a), terms(b)
    return sum(before.get(t) != after.get(t) and not touched(t)
               for t in before.keys() | after.keys())


if __name__ == '__main__':
    rng = random.Random(741039)
    total = [0]*3
    for _ in range(2000):
        old = {c: rng.randrange(3) for c in NODES if rng.random() < .54}
        new = old.copy()
        for key in rng.sample(NODES, rng.randint(1, 16)):
            if key in new and rng.random() < .58:
                del new[key]
            else:
                new[key] = rng.randrange(3)
        for k in range(3):
            total[k] += missed(old, new, k)
    print('missed term instances for full, ignoring witness swaps, ignoring ancestors', total)
    assert total[0] == 0 and min(total[1:]) > 0
