"""Binary witnesses for the order statistics in spread.md.

Each word is given by its length and all positions of 1, without hashing.
The generator also accepts small parameters for finite stress checks.
"""
from dataclasses import dataclass
from itertools import product


def floor_power(x):
    return 1 << (x.bit_length()-1)


def fit(n, k, m):
    """Choose h,d,f in the proved range. Use integer arithmetic throughout."""
    if not (1 <= k <= n and 32768*(n.bit_length()+1) <= m <= n//512):
        raise ValueError('outside prescribed band regime')
    cap = min(k, n//(512*m))
    h, best = 32, None
    while 16*h*cap*m <= n:
        d = 1+(cap.bit_length()-1)//(h.bit_length()-1)
        if 1024*h*d <= m:
            best = h, d, floor_power(cap//h**(d-1))
        h *= 2
    assert best is not None
    return best


@dataclass(frozen=True)
class Word:
    length: int
    ones: tuple

    def text(self):
        w = bytearray(b'0')*self.length
        for i in self.ones:
            w[i] = 49
        return w.decode('ascii')


@dataclass(frozen=True)
class Layout:
    h: int
    d: int
    f: int
    m: int
    q: int

    def __post_init__(self):
        assert self.h >= 4 and self.h == floor_power(self.h)
        assert 1 <= self.f < self.h and self.f == floor_power(self.f)
        assert self.d >= 1 and 1 <= self.q <= self.mass

    @property
    def edits(self):
        return self.f*self.h**(self.d-1)

    @property
    def mass(self):
        return self.edits*self.d*self.h

    @property
    def boxes(self):
        a = min(self.q, self.d)
        side = floor_power(self.q//a)
        width = min(self.h, side)
        return a, side//width, width

    @property
    def geometry(self):
        a, c, width = self.boxes
        H = (self.m+1)//2
        G = 16*(self.h+c*width)
        return H, G, H+self.m//4

    def targets(self):
        H, G, _ = self.geometry
        a, c, width = self.boxes
        t = 2*H+6+G*(self.d-1)+6*(self.h-1)
        return range(t, t+4*a*c*width, 4)

    def digits(self, vector, bundle, right):
        """One-hot positions in the arm, read outwards. Digit indices start at zero."""
        H, G, _ = self.geometry
        a, c, width = self.boxes
        for j, v in enumerate(vector):
            if right:
                index = 0
                for digit in vector[j+1:]:
                    index = index*self.h+digit
                yield H+G*(self.d-1-j)+6*(self.h-1-v)+4*width*(index % c)
            else:
                index = bundle
                for digit in vector[:j]:
                    index = index*self.h+digit
                index *= self.h**(self.d-1-j)
                level = j*a//self.d
                yield H+G*j+6*v+4*(v*width//self.h+width*(index % c)+c*width*level)

    def words(self, mode='substitute', n=None):
        if mode not in ('substitute', 'delete', 'move', 'join'):
            raise ValueError(mode)
        H, _, arm = self.geometry
        b = self.h.bit_length()-1
        total = (self.h+(1 if mode == 'join' else 2))*self.edits
        t = total.bit_length()
        base = 8+total*(2*arm+14)+2*self.edits*(mode in ('delete', 'move'))
        padding = 0 if n is None else n-base
        if padding < 0:
            raise ValueError('insufficient length')
        assert 2*H+6 <= min(self.targets()) and max(self.targets()) < 2*self.m
        assert max(self.targets())-6-(H-2*b) < arm-2*t

        def tag(value, size, offset):
            return [offset+2*i for i in range(size) if value & (1 << (size-i-1))]

        def field(vector, bundle, serial, right):
            bits = tag(bundle, b, H-2*b)
            marks = sorted(self.digits(vector, bundle, right))
            assert all(y-x >= 2 for x, y in zip(marks, marks[1:]))
            assert H <= marks[0] and marks[-1] < arm-2*t-1
            return bits+marks+tag(serial, t, arm-2*t)

        def items():
            for bundle in range(self.f):
                for x in product(range(self.h), repeat=self.d):
                    yield bundle, x, x, 'helper'
                for z in product(range(self.h), repeat=self.d-1):
                    if mode != 'join':
                        yield bundle, z+(self.h-1,), (0,)+z, 'shadow'
                    yield bundle, z+(self.h-1,), (0,)+z, 'edit'

        def build(after):
            pos = padding+8
            ones = list(range(padding+1, padding+7))
            cuts = [0]
            for serial, (bundle, x, y, kind) in enumerate(items(), 1):
                left = field(x, bundle, serial, False)
                ones.extend(pos+arm-1-i for i in reversed(left))
                pos += arm
                old = kind == 'shadow' or (kind == 'edit' and not after and mode != 'join')
                ones.extend(range(pos+1, pos+4+old))
                if kind == 'edit' and not after and mode == 'join':
                    cuts.append(pos+2)
                pos += 6+int(old and mode in ('delete', 'move'))
                ones.extend(pos+i for i in field(y, bundle, serial, True))
                pos += arm
                moved = kind == 'edit' and after and mode == 'move'
                ones.extend(range(pos+1, pos+7+moved))
                pos += 8+moved
            assert serial == total
            assert pos == base+padding-(self.edits if after and mode == 'delete' else 0)
            cuts.append(pos)
            docs = []
            j = 0
            for l, r in zip(cuts, cuts[1:]):
                i = j
                while j < len(ones) and ones[j] < r:
                    j += 1
                docs.append(Word(r-l, tuple(x-l for x in ones[i:j])))
            return docs
        return build(False), build(True)
