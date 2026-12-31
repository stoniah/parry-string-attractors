"""Six minima, exactly four nonempty blocks. Run from the repository root."""
from collections import Counter
from itertools import product
from random import Random
from blocks_check import B, S, cut, exposed


def six(z, blocks):
    a,d,e,c = blocks
    t = max(u[j:] for u in blocks for j in range(len(u)))
    j = z.index('bb')+1
    if a == t:
        assert j == len(a)+2 and t in (d,e)
        i = j
        key = 'first'
    else:
        assert j == len(a)+len(d)+3 and d == t and e.endswith(t) and e != t and c <= a < t
        i = j if e > a else j-1
        key = 'middle split' if e > a else 'before'
    w = cut(z, i)
    assert S(w) == z
    x = w.split('a')[1][0]
    assert x > 'b'
    if i == j:
        assert x == w[0] == t[-1]
    else:
        assert w[-1] > 'b'
    assert exposed(S(B(w)))
    return key


def trial(z, counts, examples):
    a, f = B(z), B('a'+z)
    if a[-1] != 'b' or f[-1] == 'b' or f.index('a') == 6:
        return
    blocks = [x for x in z.split('b') if x]
    key = six(z, blocks)
    counts[key] += 1
    examples.setdefault(key, z)


def short(alphabet, limit):
    words = [''.join(t) for i in range(1, limit+1) for t in product(alphabet, repeat=i)]
    counts, examples = Counter(), {}
    for s in product(words, repeat=4):
        for g in range(1, 4):
            z = 'b'+'b'.join(s[:g])+'bb'+'b'.join(s[g:])+'b'
            trial(z, counts, examples)
    print(alphabet, limit, 3*len(words)**4, counts, examples, flush=True)


def stress():
    rng = Random(25117531)
    counts, examples = Counter(), {}
    for _ in range(10000):
        a = 'cdefghijklmnop'[:rng.randint(2, 14)]
        def word():
            return ''.join(rng.choices(a, k=rng.randint(1, 6)))
        t = a[-1]*rng.randint(1, 5)+word()
        u, v, w = word(), word(), word()
        z = rng.choice(('b'+t+'bb'+t+'b'+v+t+'b'+w+'b',
                        'b'+t+'bb'+v+t+'b'+t+'b'+w+'b',
                        'b'+u+'b'+t+'bb'+v+t+'b'+w+'b'))
        trial(z, counts, examples)
    print('stress', counts)
    assert len(counts) == 3


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    short('cd', 3)
    short('cde', 2)
    stress()
