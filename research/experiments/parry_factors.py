"""Look for a binary non-simple Parry factor needing four marks.

A finite experiment. Run with Python 3.11+ and assertions enabled.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'PeriodDoubling'))
from factors import requirements
from triples import supports, third_choices


def substitute(w, p, q):
    return ''.join('0'*(q if c == '1' else p)+'1' for c in w)


def windows(p, q, cap):
    # All pairs are 00, 01 and 10. The word 0010 occurs at a long block
    # boundary. At this depth every window spans at most two images.
    short, text = '1', '0010'
    while len(short) < cap:
        short = substitute(short, p, q)
        text = substitute(text, p, q)
    for n in range(4, cap+1):
        yield from sorted({text[i:i+n] for i in range(len(text)-n+1)})


def check(p, q, cap):
    cases = 0
    for w in windows(p, q, cap):
        candidate = next(third_choices(w, supports(w)), None)
        if candidate is None:
            raise AssertionError(('candidate obstruction', p, q, w))
        i, j, choices = candidate
        mask = (1 << i) | (1 << j) | (choices & -choices)
        assert mask.bit_count() == 3
        assert all(mask & hit for hit in requirements(w, 0, 0))
        cases += 1
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    total = 0
    for p in range(2, 7):
        for q in range(1, p):
            n = check(p, q, 50)
            print(p, q, n)
            total += n
    print('Parameter and factor cases', total)
