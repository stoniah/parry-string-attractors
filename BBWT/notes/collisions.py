"""Check both rotation schedules by the direct and independent BBWTs."""
from argparse import ArgumentParser
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transform import bbwt, inverse
from verify import reference


def turn(w, i):
    return w[i:]+w[:i]


def check(q, k):
    alphabet = ''.join(chr(97+i) for i in range(q))
    p = chr(97+q)
    a, b = alphabet[:2]
    d = alphabet[2:]
    u = d[::-1]+a
    x = inverse(b+u)
    assert x.endswith(b) and reference(x) == b+u
    start = x+p*k
    mid = {}
    for t in range(1, k+1):
        cut = turn(start, q+t)
        out = reference(cut)
        assert out == bbwt(cut) == p+u+p*(t-1)+b+p*(k-t)
        mid[t] = turn(out, 1)
    used = set()
    for i in range(1, k-1):
        for h in range(1, k-i):
            g = k-i-h
            lhs = i+g+1, q-1+i
            rhs = i+1, (q+i+h+1) % (q+k)
            assert lhs != rhs and lhs not in used and rhs not in used
            used.update((lhs, rhs))
            l = turn(mid[lhs[0]], lhs[1])
            r = turn(mid[rhs[0]], rhs[1])
            assert l == p*g+b+p*h+u+p*i
            assert r == p*(g-1)+u+p*i+b+p*(h+1)
            y, z = reference(l), reference(r)
            assert y == bbwt(l) and z == bbwt(r)
            assert y[:q] == p+d+p and z[:q] == p+p+d
            assert y.index(a)+1-q == i+min(i-1, h)
            assert y.index(b)+1-q == h+min(h, i)
            assert y == turn(z, 1)
    assert len(used) == 2*comb(k-1, 2)
    return len(used)//2


def main(extended):
    total = sum(check(q, k) for q in range(3, 17 if extended else 8)
                for k in range(3, 29 if extended else 11))
    print('paired schedules', total)
    for q in range(3, 101):
        for k in (q*q+4, q*q+5, 2*(q*q+4)):
            n = k+q
            cap = (n*n-comb(k-1, 2))*n**(q-3)+sum(n**j for j in range(q-1))
            assert cap < prod(range(k+1, n))
    print('294 ball estimates checked')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
