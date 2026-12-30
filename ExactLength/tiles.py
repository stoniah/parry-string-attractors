"""Unique shared keys for disjoint masks. See adaptive.md and Tiles.lean.

Bits outside the given universe are ignored. Five through eight active
coordinates need at most nine keys per argument, regardless of spacing.
"""

_LEFT = (
    (0, 1, 12), (1, 7, 9), (2, 7, 10), (3, 7, 11),
    (4, 6, 12), (5, 7, 13), (6, 14, 15), (7,),
    (8, 11, 12), (9, 11, 15), (10, 14, 15), (11, 15),
    (12,), (13, 15), (14, 15), (15,),
)
# This side is indexed by the complement of the column's four bits.
_RIGHT = (
    (0,), (1,), (0, 2), (1, 2, 3),
    (0, 4), (1, 4, 5), (0, 2, 6), (0, 6, 7),
    (0, 8), (0, 8, 9), (0, 8, 10), (1, 10, 11),
    (12,), (9, 12, 13), (2, 12, 14), (7, 12, 15),
)


class Tiles:
    def __init__(self, universe):
        if universe < 0:
            raise ValueError("negative universe")
        bits = []
        while universe:
            bit = universe & -universe
            bits.append(bit)
            universe ^= bit
        self.blocks = [bits[i:i+4] for i in range(0, len(bits), 4)]

    @staticmethod
    def _value(mask, block):
        return sum(1 << i for i, bit in enumerate(block) if mask & bit)

    def keys(self, mask, *, column=False):
        keys = [0]
        for block in self.blocks:
            x = self._value(mask, block)
            digits = _RIGHT[15-x] if column else _LEFT[x]
            keys = [(k << 4) | d for k in keys for d in digits]
        # Distinguish these keys from the plain integer path mask.
        return ((k,) for k in keys)

    def common(self, row, column):
        """For a compatible pair only. Find the shared key in linear bit time."""
        key = 0
        for block in self.blocks:
            x = self._value(row, block)
            y = self._value(column, block)
            digit, = (d for d in _LEFT[x] if d in _RIGHT[15-y])
            key = (key << 4) | digit
        return (key,)
