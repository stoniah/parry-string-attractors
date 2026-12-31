"""Binary words with prescribed isolated maximizing lengths."""
from math import isqrt


def parameters(ell, p=1, q=2):
    if not (ell >= 4 and 0 < p < q):
        raise ValueError('require ell >= 4 and 0 < p < q')
    target = q*(2*ell*ell+2*ell+1) - 4*ell*p
    b = 1 + isqrt((target+2)//q)
    first = q*b*b - target - 2
    assert 1 <= first <= q*(2*b-1)
    return b, first


def distances(ell, p, q, errors):
    b, first = parameters(ell, p, q)
    assert len(errors) == b-ell+1 and all(e in (0, 1) for e in errors)
    assert errors[0] == errors[-1] == 1
    low = [q*(2*i-1) for i in range(1, b+1)]
    high = [4*q*i+4*(q-p)+v-u for i, u, v in zip(range(ell, b), errors, errors[1:])]
    assert low[-1] < high[0] and all(x < y for x, y in zip(high, high[1:]))
    return [first]+low+high


def spell(dist, tail):
    return ''.join('0'*(i-1)+'1' for i in dist) + '0'*tail
