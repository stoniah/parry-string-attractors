"""Replay online indel scripts against a separate periodic sorting implementation."""
from collections import Counter
from itertools import product
from random import Random

from oscillation_check import duval, output
from prepend import Prepend, height, size
from suffix_paths import bijective


def test(s, stats, every=1):
    p = Prepend()
    a = []
    for i in range(-1, -len(s)-1, -1):
        delete, insert = p.push(s[i])
        assert len(delete)+1 == len(insert)
        for k, c in delete:
            assert a.pop(k) == c
        for k, c in insert:
            assert 0 <= k <= len(a)
            a.insert(k, c)
        if i % every == 0 or i == -len(s):
            assert ''.join(a) == output(s[i:], 'B'), (s, i, a, delete, insert)
            assert duval(s[i:]) == [s[l:r or None] for l, r in reversed(p.stack)]
            stats['outputs'] += 1
        assert height(p.tree) <= 2*(size(p.tree)+1).bit_length()
        assert size(p.tree)+sum(b-a for a, b in p.small_age) == -i
        assert len(p.small_age) <= (1-i).bit_length()
        stats['updates'] += 1
        stats['edits'] += len(delete)+len(insert)
    stats['reports'] += p.reports


def main():
    stats = Counter()
    for alphabet, limit in [('01', 10), ('012', 6)]:
        for n in range(1, limit+1):
            for z in product(alphabet, repeat=n):
                test(''.join(z), stats)
    rng = Random(9547)
    for _ in range(80):
        test(''.join(rng.choices('00011123', k=rng.randrange(20, 86))), stats)
    for t in ['00111001101', '0011200211210000121121011111', '0'*80, '01'*60, '01100001'*12, '0'*90+'1'*30, bijective(7, 2)]:
        test(t, stats)
    assert stats['reports']
    print('online BBWT', dict(stats))


if __name__ == '__main__':
    main()
