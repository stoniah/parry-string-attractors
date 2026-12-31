"""Finite obstructions to a shorter list of fixed offsets, and short visit counts."""
from itertools import combinations, product
from exposure import slots, exposed


CORES = {
    'cdd': ('bcbddbb bcbbddbb bcbbbddb bcdbbbdbb bcdbbbbdb bcbdbbbdb '
            'bcbbbdbdb bcbbdbbbdb bcbbdbbbdbb bcbbbdbbbdb'),
    'dcc': ('bdccbb bdcbbcbb bdcbbbcb bdbbccbb bdbbcbcb bdbcbbbcb '
            'bdbbcbcbb bdbbcbbcb bdbbbbbcbcb'),
    'dce': 'bdcbbbebbb bdbbbcebbb',
}


def hits(z):
    return [label for label, y in slots(z) if exposed(y)]


def templates(z):
    refs = [0] + [i for i, x in enumerate(z) if x != 'b'] + [len(z)]
    return {(k[0], i, int(k[1:])-pos) for i, pos in enumerate(refs) for k in hits(z)}


def obstruction(sig):
    words = CORES[sig].split()
    cover = {}
    for i, z in enumerate(words):
        assert z.replace('b', '') == sig and z[1] > 'b' and z[0] == z[-1] == 'b'
        for t in templates(z):
            cover[t] = cover.get(t, 0) | 1 << i
    all_words = (1 << len(words)) - 1
    assert all(mask != all_words for mask in cover.values())
    if sig != 'dce':
        assert all((u | v) != all_words for u, v in combinations(cover.values(), 2))
    print(sig, len(words), 'inputs,', len(cover), 'useful templates')


def skeletons():
    for h in (1, 2, 3):
        for seq in product('cde'[:h], repeat=h):
            if set(seq) == set('cde'[:len(set(seq))]):
                yield ''.join(seq)


def short(m):
    # First and last letter fixed to b. Choose strictly increasing internal positions.
    for sig in skeletons():
        for positions in combinations(range(1, m-1), len(sig)):
            w = ['b']*m
            for i, c in zip(positions, sig):
                w[i] = c
            yield ''.join(w)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for sig in CORES:
        obstruction(sig)
    for m in range(3, 16):
        answer = min((len(hits(z)), z) for z in short(m))
        assert answer[0] == (6 if m == 3 else 3 if m <= 8 else 2 if m <= 12 else 1)
        print(m, answer, flush=True)
    for r, q in [(5, 2), (5, 3), (6, 3)]:
        assert hits('bbcbd'+'b'*r+'d'+'b'*q) == ['I2']
