"""Independent finite base cases and larger checks for minimum.md."""
import argparse
from itertools import product

SMALL = {2: ['01'], 3: ['001', '010', '011'], 4: ['0010', '0100', '0110'],
         5: ['00101', '01011', '01110'], 6: ['010110', '011010', '011110']}


def balanced(w):
    # Literal definition. The recursion below prunes by heredity only.
    for size in range(1, len(w)):
        weights = [w[i:i+size].count('1') for i in range(len(w)-size+1)]
        if max(weights) - min(weights) > 1:
            return False
    return True


def count(w):
    support = {}
    for i in range(len(w)):
        for j in range(i+1, len(w)+1):
            s = w[i:j]
            support[s] = support.get(s, 0) | ((1 << j) - (1 << i))
    total = 0
    for i, c in enumerate(w):
        if c != '1':
            continue
        choices = support['0']
        for mask in support.values():
            if not (mask >> i & 1):
                choices &= mask
        total += choices.bit_count()
    return total


def check(limit):
    words = ['0']
    cases = 0
    for n in range(2, limit+1):
        words = [w+x for w in words for x in '01' if balanced(w+x)]
        values = {w: count(w) for w in words if '1' in w}
        cases += len(values)
        target = min(n-1, 2)
        assert min(values.values()) == target
        assert [w for w in values if values[w] == target] == SMALL.get(n, ['0'+'1'*(n-2)+'0'])
        if n >= 7:
            assert values['01'+'0'*(n-3)+'1'] == 3
        if n <= 6:
            # Also check every binary word directly without prefix pruning.
            assert words == [''.join(t) for t in product('01', repeat=n)
                             if t[0] == '0' and balanced(''.join(t))]
    print('Balanced nonunary representatives through', limit, 'up to complement', cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    check(30 if parser.parse_args().extended else 15)
