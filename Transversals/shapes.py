"""Unique ordered grammar shapes. See shapes.md.

Indices are left-to-right depth-first postorder, with -1 for the empty
input. A singleton tuple is a multiplier, a pair is an addition.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import isqrt
from string import ascii_lowercase

from .transversals import divisors


def normalized(rows):
    incoming = Counter(i for r in rows for i in r)
    return all(len(r) == 1 or r[0] == -1 or len(rows[r[0]]) == 1
               or incoming[r[0]] > 1 for r in rows)


def shapes(k):
    """Generate each normalized rooted ordered shape exactly once."""
    def node(done, budget):
        for first, a in child(done, budget-1):
            yield first+((a,),)
            for second, b in child(first, budget-1-len(first)+len(done)):
                yield second+((a, b),)

    def child(done, budget):
        for ref in range(-1, len(done)):
            yield done, ref
        if budget:
            for extended in node(done, budget):
                yield extended, len(extended)-1

    if k == 0:
        yield ()
    elif k > 0:
        for rows in node((), k):
            if len(rows) == k and normalized(rows):
                yield rows


def lengths(rows, limit):
    """Yield each word length up to limit once for each assignment."""
    def visit(i, values):
        if i == len(rows):
            if values[-1]-1 <= limit:
                yield values[-1]-1
            return
        r = rows[i]
        a = values[r[0]+1]
        if len(r) == 1:
            for v in range(3*a, limit+2, a):
                yield from visit(i+1, values+[v])
        else:
            v = a+values[r[1]+1]
            if v <= limit+1:
                yield from visit(i+1, values+[v])

    yield from visit(0, [1])


def counts(k, limit):
    """Exact length histogram for a fixed alphabet, up to renaming."""
    return Counter(n for rows in shapes(k) for n in lengths(rows, limit))


def _poly(rows):
    """Canonical polynomial key for tiny shapes, up to variable permutations."""
    t = sum(len(r) == 1 for r in rows)
    assert t <= 4
    choices = []
    for order in permutations(ascii_lowercase[:t]):
        var = iter(order)
        values = [Counter({'': 1})]
        for r in rows:
            a = values[r[0]+1]
            if len(r) == 1:
                name = next(var)
                out = Counter({''.join(sorted(key+name)): c for key, c in a.items()})
            else:
                out = a+values[r[1]+1]
            values.append(out)
        choices.append(tuple(sorted(values[-1].items())))
    return t, min(choices)


@lru_cache(maxsize=1)
def table():
    """(number of variables, polynomial) and multiplicity for k=4."""
    return tuple(sorted(Counter(_poly(rows) for rows in shapes(4)).items()))


def _pairs(product):
    if product < 9:
        return 0
    return sum(3 <= d <= product//3 for d in divisors(product))


def _triples(product):
    if product < 27:
        return 0
    return sum(_pairs(product//d) for d in divisors(product) if d >= 3)


def _hyperbola(limit):
    """Number of ordered pairs b,c >= 3 with bc <= limit."""
    if limit < 9:
        return 0
    root = isqrt(limit)
    return 2*sum(limit//b-2 for b in range(3, root+1))-(root-2)**2


def _solutions(t, terms, N):
    p = Counter(dict(terms))
    y = N-p['']
    if t == 0:
        return int(y == 0)
    if t == 1:
        return int(y >= 3*p['a'] and y % p['a'] == 0)
    if t == 2:
        A, B, D = p['a'], p['b'], p['ab']
        if D:
            if y < 9*D+3*A+3*B:
                return 0
            h = D*y+A*B
            return sum(u >= 3*D+B and h//u >= 3*D+A and
                       (u-B) % D == 0 and (h//u-A) % D == 0
                       for u in divisors(h))
        residual = y-3*(A+B)
        return sum((residual-A*i)//(A*B)+1 for i in range(B)
                   if A*i <= residual and (residual-A*i) % B == 0)
    if t == 4:
        assert p == {'abcd': 1}
        return sum(_triples(N//d) for d in divisors(N) if d >= 3)
    if p == {'': 1, 'abc': 1}:
        return _triples(N-1)
    if p == {'a': 1, 'abc': 1}:
        return sum(_pairs(N//d-1) for d in divisors(N) if d >= 3)
    if p == {'a': 1, 'bc': 1}:
        return _hyperbola(N-3)
    if p == {'ab': 1, 'abc': 1}:
        return sum(_pairs(N//d) for d in divisors(N) if d >= 4)
    if p == {'ab': 1, 'ac': 1}:
        return sum(max(0, N//d-5) for d in divisors(N) if d >= 3)
    assert p == {'abc': 2}
    return _triples(N//2) if N % 2 == 0 else 0


def quaternary(n):
    """Number of qualifying four-letter words up to renaming. See shapes.md."""
    if n < 4:
        return 0
    return sum(mult*_solutions(t, terms, n+1)
               for (t, terms), mult in table())


if __name__ == '__main__':
    for (arity, terms), multiplicity in table():
        raw = '+'.join((str(c) if c > 1 or not key else '')+key for key, c in terms)
        print(arity, raw, multiplicity)
