"""Second-largest numbers of attracting pairs. See runner.md."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from PeriodDoubling.factors import attracting_pairs


def any_content(n):
    """For n >= 8. Representatives up to exchange of the letters."""
    if n < 8:
        raise ValueError('require n >= 8')
    h, r = divmod(n, 3)
    w = '001'*h
    if r == 0:
        return 2*h*h-h-1, {w, w[::-1]}
    if r == 1:
        return 2*h*h-2, {w+'0', ('0'+w[::-1]), '1'+w}
    return 2*h*(h+1), {w+'00'}


def equal(m):
    """Second distinct count for m copies of each letter, up to exchange."""
    if m < 2:
        raise ValueError('require m >= 2')
    if m == 2:
        return 2, {'0110'}
    if m <= 5:
        return 2*m-1, {'0'*m+'1'*m}
    h = m//2
    if m % 2:
        return 2*h*h-2, {'0110'*h+'01'}
    return 2*h*(h-1), {'0011'*h, '0110'*h}


def check(big):
    # All words avoiding 11, retaining those that contain 00 and 1.
    # A pure longest run must be met, even if it is at an endpoint.
    old = ['']
    seen = tested = 0
    for n in range(1, 27):
        old = [w+x for w in old for x in '01' if not (x == '1' and w.endswith('1'))]
        if n < 8:
            continue
        limit, expected = any_content(n)
        found = set()
        for w in old:
            if '00' not in w or '1' not in w:
                continue
            seen += 1
            gaps = w.split('1')
            g = max(map(len, gaps))
            if g*gaps.count('0'*g)*(len(gaps)-1) < limit and (not big or n > 18):
                continue
            c = len(attracting_pairs(w, 0, 0))
            tested += 1
            assert c <= limit, (w, c)
            if c == limit:
                found.add(w)
        assert found == expected, (n, found, expected)
    print('Single doubled letter cases', seen, 'directly enumerated', tested, flush=True)

    total = 0
    for m in range(2, 10 if big else 8):
        limit, expected = equal(m)
        found = set()
        for ones in combinations(range(1, 2*m), m):
            w = ''.join('1' if i in ones else '0' for i in range(2*m))
            if w == '01'*m or (m == 2 and w == '0011'):
                continue
            c = len(attracting_pairs(w, 0, 0))
            total += 1
            assert c <= limit, (m, w, c)
            if c == limit:
                found.add(w)
        assert found == expected, (m, found, expected)
    print('Equal content below the maximum', total, flush=True)
    for n in range(8, 201 if big else 32):
        for limit, examples in (any_content(n), equal(n//2)):
            for w in examples:
                assert len(attracting_pairs(w, 0, 0)) == limit, (n, w)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    check(parser.parse_args().extended)
