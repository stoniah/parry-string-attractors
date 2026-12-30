"""Independent finite checks for the all-pairs recursion in README.md."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Sturmian.pairs import Index, choices, fibonacci, leaf, position, size, standard
from PeriodDoubling.factors import attracting_pairs


def brute(w, left, right):
    """Use literal substrings. Collect each allowed occurrence support."""
    masks = set()
    for a, b in product(range(1+(left >= 0)), range(1+(right >= 0))):
        tests = {}
        for i in range(a, len(w)-b):
            for j in range(i, len(w)-b):
                l = i-int(a and (left & (1 << int(w[i-1]))) > 0)
                r = j+int(b and (right & (1 << int(w[j+1]))) > 0)
                v = w[i:j+1]
                tests[v] = tests.get(v, 0) | ((2 << r)-(1 << l))
        masks.update(tests.values())
    return {(i, j) for i, x in enumerate(w) for j, y in enumerate(w)
            if x == '0' and y == '1' and all(h & (1 << i | 1 << j) for h in masks)}


def stage_tests(big):
    periodic = mixed = 0
    for m in range(1, 7 if big else 4):
        for r in range(1, 4 if big else 3):
            for a, b in product(range(5 if big else 3), repeat=2):
                w = '0'*a+'1'+('0'*r+'1')*(m-1)+'0'*b
                if '0' not in w:
                    continue
                for L, R in product(range(-1, 4), repeat=2):
                    cells = list(leaf(a, b, r, m, L, R))
                    result = [(position(u, i, r+1), position(v, j, r+1))
                              for u, v in cells for i in range(size(u)) for j in range(size(v))]
                    assert len(result) == len(set(result))
                    assert set(result) == brute(w, L, R), (w, L, R, result)
                    periodic += 1
    print('Periodic state checks', periodic, flush=True)
    for d in range(1, 4 if big else 3):
        for k in range(1, 5 if big else 3):
            for c in product(range(2), repeat=k):
                if not any(c):
                    continue
                for a, b in product(range(d+2), repeat=2):
                    w = '0'*a+'1'+''.join('0'*(d+x)+'1' for x in c)+'0'*b
                    v = '1'*(a > d)+'0'+''.join('1'*x+'0' for x in c)+'1'*(b > d)
                    # Physical coordinate just before each mapped part.
                    pos = [i for i, x in enumerate(w) if x == '1']
                    start = {}
                    idx = 0
                    for i, symbol in enumerate(v):
                        if symbol == '0':
                            start[i] = pos[idx]
                            idx += 1
                        else:
                            start[i] = pos[idx-1] if idx else -1
                    seen = {}
                    for L, R in product(range(-1, 4), repeat=2):
                        pairs = []
                        for x, y, state in choices(a, b, d, L, R):
                            if state not in seen:
                                seen[state] = brute(v, *state)
                            pairs.extend((start[j]+t, start[i]) for i, j in seen[state]
                                         for t in range(x, y))
                        assert len(pairs) == len(set(pairs))
                        assert set(pairs) == brute(w, L, R), (w, v, L, R, pairs)
                        mixed += 1
    print('Gap reduction state checks', mixed, flush=True)


def balanced(w):
    for k in range(1, len(w)):
        s = {w[i:i+k].count('1') for i in range(len(w)-k+1)}
        if max(s)-min(s) > 1:
            return False
    return True


def compare(w, tree):
    expected = attracting_pairs(w, 0, 0)
    assert 0 < len(expected) == tree.count, (w, len(expected), tree.count)
    for i in range(tree.count):
        a, b = tree.select(i)
        assert w[a-1] == '0' and w[b-1] == '1'
        expected.remove(tuple(sorted((a, b))))
    assert not expected


def explicit(ds):
    prev, word = '1', '0'
    for d in ds:
        prev, word = word, word*d+prev
    return word


def run(big):
    count = 0
    words = ['0', '1']
    for n in range(2, 20 if big else 11):
        words = [w+x for w in words for x in '01' if balanced(w+x)]
        for w in words:
            if len(set(w)) == 2:
                compare(w, Index.from_word(w))
                count += 1
    print('Balanced nonunary words', count, flush=True)
    rng = Random(15877)
    intervals = 0
    for k in range(1, 6 if big else 4):
        for ds in product(range(1, 4), repeat=k):
            word = explicit(ds)
            for _ in range(12):
                a = rng.randrange(len(word)-1)
                b = rng.randrange(a+2, min(len(word), a+85)+1)
                if len(set(word[a:b])) == 2:
                    compare(word[a:b], standard(ds, a, b))
                    intervals += 1
    print('Standard-word intervals', intervals, flush=True)
    fib = explicit([1]*14)
    total = 0
    for n in range(2, 201 if big else 33):
        compare(fib[:n], fibonacci(0, n))
        total += 1
    print('Fibonacci prefixes', total, flush=True)
    for k in range(6, 301 if big else 31):
        tree = standard([1]*k)
        assert tree.count == 2**(k-3)+2**((k+2)//2-2)
    print('Known Fibonacci count through directive length', k, flush=True)
    stage_tests(big)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    run(parser.parse_args().extended)
