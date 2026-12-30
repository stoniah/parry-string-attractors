"""Closed count for complete standard words. See complete.md."""
from math import prod


def count(ds):
    """S[-1]=1, S[0]=0, S[i]=S[i-1]^d_i S[i-2]. All d_i positive."""
    k = len(ds)
    if not k or min(ds) < 1:
        raise ValueError('expected a nonempty positive directive')
    if k == 1:
        return ds[0]
    a, b = ds[-2:]
    x = (b-1)*(a*b+1) if b > 1 else a
    y = b*(b+1) if a == 1 else x
    if k == 2:
        return y if a == 1 else x+b-1
    d = ds[-3]
    if k == 3:
        return d*x+y
    A, B = (d*a, a) if b == 1 else ((d+1)*a*b*(b-1), (d+1)*(b-1))
    P = prod(i+1 for i in ds[:-3])
    Q = prod(i+1 for i in ds[(k+1) % 2:-3:2])
    return A*P+B*((1 if k % 2 else 2)*Q+int(k == 5 and ds[1] == b == 1))
