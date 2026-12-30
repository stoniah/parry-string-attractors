"""Independent forward computation of the small four-exception graphs."""
from argparse import ArgumentParser
from itertools import permutations
from four_finite import bbwt, extend, inverse, reference, turn


def check(k, rank):
    letters = 'abcde'
    p = letters[rank]
    x = letters[:rank]+letters[rank+1:]
    words = [x[0]+p*i+a+p*j+b+p*l+c+p*(k-i-j-l)
             for a, b, c in permutations(x[1:])
             for i in range(k+1) for j in range(k-i+1) for l in range(k-i-j+1)]
    index = {v: i for i, v in enumerate(words)}

    def target(w, j):
        image = reference(turn(w, j))
        return index[turn(image, image.index(x[0]))]

    edges = [{i} | {target(w, j) for j in range(k+4)} for i, w in enumerate(words)]
    reference.cache_clear()
    bits = [1 << i for i in range(len(words))]
    misses = []
    for _ in range(4):
        bits = extend(edges, bits)
        misses.append(sum(len(words)-v.bit_count() for v in bits))
    assert misses[3] == int(k == 23 and rank == 1) and bool(misses[2]) == (k > 1)
    if k == 1:
        assert misses[1] > 0
    print(k, rank, len(words), *misses[2:])


def witness():
    source = 'a'+'b'*12+'debc'+'b'*10
    target = 'abebdbbbc'+'b'*18

    def ball(w, back):
        result = {w}
        counts = []
        for _ in range(2):
            new = set()
            for v in result:
                for i in range(len(v)):
                    x = turn(v, i)
                    y = inverse(x) if back else bbwt(x)
                    assert (reference(y) == x if back else reference(x) == y)
                    new.add(turn(y, y.index('a')))
            result.update(new)
            counts.append(len(result))
        assert counts == ([24, 630] if back else [28, 742])
        return result

    assert ball(source, False).isdisjoint(ball(target, True))
    w = source
    for i, j in [(0, 11), (2, 1), (7, 24), (12, 10), (19, 18)]:
        w = turn(reference(turn(w, i)), j)
    assert w == target


if __name__ == '__main__':
    witness()
    parser = ArgumentParser()
    parser.add_argument('--through', type=int, default=3)
    for k in range(1, parser.parse_args().through+1):
        for rank in range(5):
            check(k, rank)
