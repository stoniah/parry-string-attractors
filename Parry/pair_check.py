"""Independent literal substring checks and parameter tests for pair_cells."""
from itertools import product
from random import Random
from sys import argv
from pair_cells import count_pairs, signature, tight


def literal(w):
    masks = {}
    for i in range(len(w)):
        for j in range(i+1, len(w)+1):
            t = w[i:j]
            masks[t] = masks.get(t, 0) | ((1 << j)-(1 << i))
    pairs = set()
    for i, c in enumerate(w):
        if c != '0':
            continue
        choices = (1 << len(w))-1
        for support in masks.values():
            if not (support >> i & 1):
                choices &= support
        while choices:
            bit = choices & -choices
            choices -= bit
            pairs.add(tuple(sorted((i+1, bit.bit_length()))))
    return pairs


def check(p, q, a, c, b):
    w = '0'*a+'1'+''.join('0'*(q if t == '1' else p)+'1' for t in c)+'0'*b
    expected = literal(w)
    n, pair = count_pairs(p, q, a, c, b)
    assert n == len(expected) and (pair in expected if n else pair is None), (p,q,a,c,b,n)
    assert count_pairs(p, q, b, c[::-1], a).count == n
    return n


def tests(big):
    total = images = 0
    witnesses = {}
    for k in range(1, 7 if big else 5):
        for v in map(''.join, product('01', repeat=k)):
            if '1' not in v:
                continue
            for p in range(2, 6 if big else 4):
                for q in range(1, p):
                    for a, b in product(range(p+1), repeat=2):
                        if '0' in v or p in (a, b):
                            check(p, q, a, v, b)
                            total += 1
            if '0' not in v:
                continue
            formulas = signature(v)
            seen = []
            for p, q in ((2,1),(3,1),(4,1),(5,2),(5,4),(7,3),(7,4),(8,4),(9,2)):
                l, r = int(v[0]=='0'), int(v[-1]=='0')
                n = check(p, q, p*l, v[l:len(v)-r], p*r)
                C, P, Q = formulas[0 if p == q+1 else 1 if p <= 2*q+1 else 2]
                assert n == C+P*p+Q*q
                if q == 1:
                    seen.append(int(n > 0))
                images += 1
            assert seen == sorted(seen, reverse=True)
            witnesses.setdefault(tuple(seen), v)
    print(total, 'clipped inputs and', images, 'tight images', witnesses, flush=True)
    for v, counts in (('01',(2,3,4)), ('1001',(4,0,0)), ('00110',(4,2,0)),
                      ('001011',(0,0,0)), ('10000101001',(4,2,0))):
        l, r = int(v[0]=='0'), int(v[-1]=='0')
        assert tuple(check(p,1,p*l,v[l:len(v)-r],p*r) for p in (2,3,4)) == counts
    rng = Random(774901)
    for _ in range(80):
        q = rng.randrange(1, 4)
        c = list('01' + ''.join(rng.choices('01', k=rng.randrange(1, 18))))
        rng.shuffle(c)
        c = ''.join(c)
        a, b = rng.randrange(5), rng.randrange(5)
        vals = [check(p, q, a, c, b)
                for p in range(max(a,b,q+1), q+4+max(q,a,b))]
        assert vals == sorted(vals, reverse=True) and vals[-1] == vals[-2]
    print('80 seeded monotonicity and stabilization chains')
    for v in ('00110','1001','001011','01','101010','01000101'):
        for (c,i,j), (p,q) in zip(signature(v), ((10**40,10**40-1),
                                   (10**40,10**40-5),(10**40,17))):
            assert tight(p,q,v).count == c+i*p+j*q
    print('18 large integer checks')


if __name__ == '__main__':
    tests('--extended' in argv)
