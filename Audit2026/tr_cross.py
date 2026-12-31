"""Expected sets computed from the word first. Compare with the index last."""
from flanks import minimum_count
from tr_oracle import sets, word, literal
import random
rng = random.Random(274312)
total = 0
for n in range(1, 64):
    h = 1 << (n - 1).bit_length()
    ss = {word(j, n): j for j in range(1, 4 * h - n + 2)}
    three = 0
    high = 0
    for s in ss:
        found = sets(s)
        assert len(found) == minimum_count(ss[s], n)
        if n <= 24:
            assert found == literal(s)
        r = len(next(iter(found)))
        if r == 3:
            three += 1
        if r == 2:
            assert len(found) <= 44
            high += len(found) == 44
        total += 1
    assert high == int(n in (31, 63))
    if n < 16:
        assert three == 0
    else:
        z = h // 16 if h == n else h // 32

        def T(t):
            return max(0, min(t + 1, 4 * z - 3 - t))
        assert three == 2 * T(n - 16 * z - 1) + T(n - 20 * z - 1) + T(n - 24 * z - 1)
print(total, 'exhaustive factors')
for _ in range(160):
    start = rng.getrandbits(256) + 1
    s = word(start, rng.randint(64, 256))
    got = sets(s)
    assert {tuple((len(s) - 1 - j for j in reversed(u))) for u in got} == sets(s[::-1])
    assert len(got) == minimum_count(start, len(s))
    assert got == sets(s.translate(str.maketrans('01', '10')))
print('160 random tests with reversal and complement')

for k in (3, 4, 5, 6):
    h = 2**k
    M = 2*h-2
    for p, c in ((48, 17), (8, 17), (6, 21), (44, 25)):
        for _ in range(3):
            x, y = rng.randrange(M+1), rng.randrange(M+1)
            start = p*h-x
            n = (c-1)*h+1+x+y
            got = sets(word(start, n))
            assert len(got) == minimum_count(start, n)
            assert len(got) == minimum_count(start+x-y, n)
print('48 additional three-mark words and their mirrors')
