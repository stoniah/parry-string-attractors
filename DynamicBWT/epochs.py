"""Rebuild schedule for a bounded dynamic text machine.

Interface: create(budget) starts with just the terminator. save returns a
checkpoint. letter_at reads a snapshot of the auxiliary rope, zero based.
run processes one operation. restore rewinds all machine state. retire
relinquishes an isolated arena. See epochs.md for the RAM implementation.
"""
from collections import deque


def half(m):
    return max(1, m // 8)


class Epochs:
    def __init__(self, create, alphabet, text):
        self.create, self.alphabet = create, alphabet
        self.length = len(text)
        self.live = self.fresh()
        for i, x in enumerate(text):
            self.live.run(('insert', i, x))
        self.start()

    def fresh(self):
        return self.create(max(self.alphabet, 16*(self.length+3)))

    def start(self):
        self.base = self.length
        self.b = half(self.base+1)
        self.width = (self.base+self.b-1)//self.b
        assert self.width <= 15
        self.snapshot = self.live.save()
        self.pending = deque()
        self.build = self.fresh()
        self.tick = self.copied = 0

    def change(self, edit):
        assert edit[0] in ('insert', 'delete', 'swap')
        self.live.run(edit)
        self.length += int(edit[0] == 'insert') - int(edit[0] == 'delete')
        self.pending.append(edit)
        self.tick += 1
        if self.tick <= self.b:
            for _ in range(min(self.width, self.base-self.copied)):
                i = self.copied
                self.build.run(('insert', i, self.live.letter_at(self.snapshot, i)))
                self.copied += 1
        else:
            assert self.copied == self.base
            for _ in range(2):
                self.build.run(self.pending.popleft())
            assert len(self.pending) == 2*self.b - self.tick
        if self.tick == 2*self.b:
            old, self.live = self.live, self.build
            old.retire()
            self.start()

    def query(self, *ops):
        """Temporary branch. Only scalar outputs may escape."""
        assert 1 <= len(ops) <= 3
        saved = self.live.save()
        try:
            return tuple(self.live.run(op) for op in ops)
        finally:
            self.live.restore(saved)

    def lce(self, i, j):
        assert 0 <= i < j <= self.length
        low, high = 0, self.length-j+1
        while high-low > 1:
            h = (low+high)//2
            orders = []
            for letter in (1, self.alphabet-1):
                _, a, b = self.query(('insert', j+h, letter), ('isa', i), ('isa', j))
                orders.append(a < b)
            if orders[0] != orders[1]:
                low = h
            else:
                high = h
        return low
