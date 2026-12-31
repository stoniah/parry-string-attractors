"""Independent finite base for n=8..26. Use separated position subsets."""
from itertools import combinations
from uni_blind import oracle, predicted, canon


def verify():
    seen = tested = 0
    for n in range(8, 27):
        t, expected = predicted(n, False)
        winners = set()
        for b in range(1, (n+1)//2+1):
            # Subtract 0,1,...,b-1 from successive nonadjacent positions.
            for positions in combinations(range(n-b+1), b):
                bits = ['0']*n
                for j, p in enumerate(positions):
                    bits[p+j] = '1'
                w = ''.join(bits)
                gaps = list(map(len, w.split('1')))
                g = max(gaps)
                if g < 2:
                    continue
                seen += 1
                if n > 18 and b*g*gaps.count(g) < t:
                    continue
                tested += 1
                score = oracle(w)
                assert score <= t, (w, score, t)
                if score == t:
                    winners.add(canon(w))
        assert winners == expected, (n, winners)
    assert (seen, tested) == (831894, 17863)
    print('single doubled letter', seen, tested)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
