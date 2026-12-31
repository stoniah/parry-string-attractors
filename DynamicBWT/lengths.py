"""Exact signed-knot support and all maximizing lengths. No capacity parameter."""
from fractions import Fraction as F
from typing import NamedTuple


class Hit(NamedTuple):
    value: F
    first: int
    last: int
    count: int

    def add(self, c):
        return Hit(self.value + c, self.first, self.last, self.count)


class Leaf:
    height = 1

    def __init__(self, x, weight):
        self.lo = self.hi = x
        self.mass, self.norm, self.moment = weight, abs(weight), x * weight

    def hit(self, z):
        return Hit(self.moment - z * self.lo, self.lo, self.hi, 1)

    def zero(self, c):
        return F(self.moment + c, self.lo)

    def select(self, z, k):
        return self.lo

    def rank(self, z, x):
        return int(x >= self.lo)


class Branch:
    def __init__(self, left, right):
        self.left, self.right = left, right
        assert left.hi < right.lo
        self.lo, self.hi = left.lo, right.hi
        self.mass = left.mass + right.mass
        self.norm = left.norm + right.norm
        self.moment = left.moment + right.moment
        self.height = 1 + max(left.height, right.height)

        # Locate the switch in an interval narrower than the separation
        # of distinct rational intersections at this node.
        grid = (self.hi - self.lo)**2 + 1
        high = (self.norm + 1) * grid
        low = -high
        while high - low > 1:
            mid = (low + high) // 2
            a, b = self.parts(F(mid, grid))
            if a.value >= b.value:
                high = mid
            else:
                low = mid
        a, _ = self.parts(F(high, grid))
        _, b = self.parts(F(low, grid))
        x, y = a.first, b.last
        hx = a.value + F(high*x, grid)
        hy = b.value + F(low*y, grid)
        self.beta = (hy - hx) / (y - x)
        assert F(low, grid) < self.beta <= F(high, grid)
        a, b = self.parts(self.beta)
        assert a.value == b.value
        self.gap = right.lo - left.hi - 1 if (a.last, b.first) == (left.hi, right.lo) else 0
        self.lcount = a.count
        self.tie = Hit(a.value, a.first, b.last, a.count + self.gap + b.count)

    def parts(self, z):
        return self.left.hit(z - self.right.mass), self.right.hit(z).add(self.left.moment)

    def hit(self, z):
        if z == self.beta:
            return self.tie
        if z > self.beta:
            return self.left.hit(z - self.right.mass)
        return self.right.hit(z).add(self.left.moment)

    def zero(self, c):
        sign = self.tie.value + c
        if sign == 0:
            return self.beta
        if sign > 0:
            return self.left.zero(c) + self.right.mass
        return self.right.zero(c + self.left.moment)

    def select(self, z, k):
        if z > self.beta or (z == self.beta and k < self.lcount):
            return self.left.select(z - self.right.mass, k)
        if z == self.beta:
            k -= self.lcount
            if k < self.gap:
                return self.left.hi + 1 + k
            k -= self.gap
        return self.right.select(z, k)

    def rank(self, z, x):
        if z > self.beta:
            return self.left.rank(z - self.right.mass, x)
        if z < self.beta:
            return self.right.rank(z, x)
        if x <= self.left.hi:
            return self.left.rank(z - self.right.mass, x)
        if x < self.right.lo:
            return self.lcount + min(self.gap, x - self.left.hi)
        return self.lcount + self.gap + self.right.rank(z, x)


def balance(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a.height > b.height + 1:
        l, r = a.left, a.right
        if l.height >= r.height:
            return Branch(l, Branch(r, b))
        return Branch(Branch(l, r.left), Branch(r.right, b))
    if b.height > a.height + 1:
        l, r = b.left, b.right
        if r.height >= l.height:
            return Branch(Branch(a, l), r)
        return Branch(Branch(a, l.left), Branch(l.right, r))
    return Branch(a, b)


def adjust(node, x, change):
    if isinstance(node, Leaf):
        if x == node.lo:
            weight = node.mass + change
            return Leaf(x, weight) if weight or x == 1 else None
        new = Leaf(x, change)
        return Branch(node, new) if x > node.lo else Branch(new, node)
    if x <= node.left.hi:
        return balance(adjust(node.left, x, change), node.right)
    return balance(node.left, adjust(node.right, x, change))


class Lengths:
    """One permanent knot at 1. Read after all signed events of a nonempty text."""
    def __init__(self):
        self.tree = Leaf(1, 0)
        self.refresh()

    def refresh(self):
        self.z = self.tree.zero(1)
        self.delta = self.z - 1
        self.best = self.tree.hit(self.z)
        assert self.best.value == -1

    def add(self, x, change):
        assert x >= 1 and change
        self.tree = adjust(self.tree, x, change)
        self.refresh()

    def select(self, k):
        """Zero-based selection."""
        if not 0 <= k < self.best.count:
            raise IndexError(k)
        return self.tree.select(self.z, k)

    def rank(self, x):
        """Number of maximizing lengths at most x."""
        return self.tree.rank(self.z, x)
