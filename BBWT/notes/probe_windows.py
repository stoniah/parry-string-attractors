"""Trace generators for the BBWT run reductions. All intervals are half-open."""
from dataclasses import dataclass

from switch import encode, marker


def any_hit(instance, mask, substitute, runs):
    """Apply to encode(A, True) with the column switches set and all probes off."""
    if len(mask) != len(instance.probes) or not mask:
        raise ValueError("one bit per row required")
    base = runs()
    for pos, chosen in zip(instance.probes, mask):
        if chosen:
            substitute(pos, '0')
    diff = runs()-base
    for pos, chosen in zip(instance.probes, mask):
        if chosen:
            substitute(pos, '1')
    assert 0 <= diff <= 2*sum(mask) and diff % 2 == 0
    return diff > 0


@dataclass(frozen=True)
class Windows:
    text: str
    switches: tuple
    suffixes: tuple
    windows: tuple

    def changes(self, old, new):
        if len(old) != len(self.switches) or len(new) != len(old):
            raise ValueError("vector dimension")
        for p, x, y in zip(self.switches, old, new):
            if x != y:
                yield p, '0' if y else '1'

    def read(self, runs, suffix=False):
        values = [runs(a, b) for a, b in (self.suffixes if suffix else self.windows)]
        assert all(y-x in (0, 2) for x, y in zip(values, values[1:]))
        return [(y-x)//2 for x, y in zip(values, values[1:])]


def encode_windows(matrix):
    base = encode(matrix)
    k = len(matrix)
    probes = [marker(k, i) for i in range(k)]
    prefix = ''.join(reversed(probes))
    guard = '0000001'+''.join('0'+p+p for p in probes)
    width = len(prefix)+len(base.text)+len(guard)+1
    text = prefix+base.text+guard+'0'*(1+len(prefix))
    left = range(len(prefix), -1, -len(probes[0]))
    return Windows(text, tuple(p+len(prefix) for p in base.switches),
                   tuple((p, len(text)) for p in left),
                   tuple((p, p+width) for p in left))
