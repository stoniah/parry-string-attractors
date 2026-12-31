"""Instrumented bounded machine with literal suffix sorting. No fast SA assumed."""
from collections import Counter
from itertools import product
from random import Random

from epochs import Epochs

stats = Counter()


class Machine:
    def __init__(self, budget):
        self.budget = budget
        self.text = (0,)
        self.ram = {}
        self.log = []
        self.pc = 0

    def save(self):
        return self.pc, self.text, len(self.log)

    def restore(self, checkpoint):
        self.pc, self.text, mark = checkpoint
        while len(self.log) > mark:
            addr, value = self.log.pop()
            if value is None:
                del self.ram[addr]
            else:
                self.ram[addr] = value

    def letter_at(self, checkpoint, i):
        return checkpoint[1][i]

    def retire(self):
        self.text = None
        stats['retired'] += 1

    def run(self, op):
        kind, i, *args = op
        x = self.text
        assert x is not None
        self.pc += 1
        assert self.pc <= self.budget
        # Both repeated writes and previously untouched sparse addresses.
        for addr in [self.budget**2, 1, self.budget+self.pc, 1]:
            self.log.append((addr, self.ram.get(addr)))
            self.ram[addr] = self.pc
        if kind == 'isa':
            stats['isa'] += 1
            return sorted(range(len(x)), key=lambda j: x[j:]).index(i)
        if kind == 'insert':
            assert i < len(x)
            self.text = x[:i] + (args[0],) + x[i:]
        if kind == 'delete':
            assert i < len(x)-1
            self.text = x[:i] + x[i+1:]
        if kind == 'swap':
            j, k = args
            assert i < j < k < len(x)
            self.text = x[:i] + x[j:k] + x[i:j] + x[k:]
        stats['writes'] += 1
        assert self.text[-1] == 0 and 0 not in self.text[:-1]


def verify(obj, w, i, j):
    a = obj.live
    assert a.text == tuple(w)+(0,)
    before = (a.save(), a.ram.copy(), obj.tick, tuple(obj.pending))
    p = 0
    while j+p < len(w) and w[i+p] == w[j+p]:
        p += 1
    assert obj.lce(i, j) == p
    assert obj.query(('isa', j))[0] == sum(w[h:] < w[j:] for h in range(len(w)+1))
    assert before == (a.save(), a.ram, obj.tick, tuple(obj.pending))
    stats['checks'] += 1


def exercise(rng):
    w = []
    obj = Epochs(Machine, 9, w)
    for count, options in [(130, 'i'), (400, 's'), (1000, 'isdd'), (400, 'd')]:
        for _ in range(count):
            edit = rng.choice(options)
            if not w or edit == 'i':
                i = rng.randrange(len(w)+1)
                letter = rng.randrange(2, 8)
                op = ('insert', i, letter)
                w.insert(i, letter)
            elif edit == 'd' or len(w) == 1:
                i = rng.randrange(len(w))
                op = ('delete', i)
                w.pop(i)
            else:
                i, j, k = sorted(rng.sample(range(len(w)+1), 3))
                op = ('swap', i, j, k)
                w[i:k] = w[j:k] + w[i:j]
            start = stats['writes']
            obj.change(op)
            assert stats['writes']-start <= 16
            assert obj.live.text == tuple(w)+(0,)
            if w:
                i, j = sorted(rng.sample(range(len(w)+1), 2))
                verify(obj, w, i, j)
            stats[op[0]] += 1


if __name__ == '__main__':
    for n in range(1, 8):
        for w in product([2, 3], repeat=n):
            obj = Epochs(Machine, 5, w)
            for i in range(n):
                for j in range(i+1, n+1):
                    verify(obj, w, i, j)
    # A query-only interval must not exhaust the live budget.
    obj = Epochs(Machine, 5, [3]*8)
    for _ in range(500):
        verify(obj, [3]*8, 0, 1)
    exercise(Random(14131))
    print(dict(stats))
