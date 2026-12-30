"""Linear-transform BBWT paths. Python >= 3.10, standard library only.

A positive integer is a right rotation. 'B' is forward BBWT and 'I'
is its inverse. Each move acts on the entire word.
"""
from collections import Counter
from transform import apply, bbwt, inverse, rotate, forward_only

Move = str | int


def sort_path(word: str) -> list[Move]:
    """At most 2(n-k) transforms, where k counts copies of the minimum."""
    target = ''.join(sorted(word))
    if word == target:
        return []
    a = target[0]
    offset = (-word.index(a)) % len(word)
    w = rotate(word, offset)
    path: list[Move] = [offset] if offset else []
    # Invariant: w starts in a and already ends in target[-t:] for t>0.
    for t in range(len(word) - word.count(a)):
        if w == target:
            break
        new_suffix = target[-(t + 1):]
        assert w[0] == a and w.endswith(new_suffix[1:])
        y = inverse(w[1:] + a)
        # The cycle through the last row guarantees this literal substring.
        # Any occurrence works, including the first one.
        split = y.index(a + new_suffix[::-1]) + 1
        rotated = y[split:] + y[:split]
        w = bbwt(rotated)
        assert w[0] == a and w.endswith(new_suffix)
        path.extend([-1, 'I', -split, 'B'])
    if w != target:
        raise RuntimeError("Suffix invariant failed")
    return path


def reverse_path(path: list[Move]) -> list[Move]:
    return [-op if isinstance(op, int) else {'B':'I','I':'B'}[op]
            for op in reversed(path)]


def path_between(x: str, y: str) -> list[Move]:
    """At most 4(n-k) transforms for any two nonempty anagrams."""
    if Counter(x) != Counter(y):
        raise ValueError("The words have different letter counts")
    if x == y:
        return []
    return sort_path(x) + reverse_path(sort_path(y))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word')
    parser.add_argument('target', nargs='?')
    parser.add_argument('--forward', action='store_true',
                        help="replace inverses by forward powers (may be very long)")
    args = parser.parse_args()
    state = args.word
    target = args.target if args.target is not None else ''.join(sorted(state))
    path = path_between(state, target)
    moves = forward_only(state, path) if args.forward else path
    print('start', state)
    transforms = 0
    for op in moves:
        state = apply(state, op)
        if isinstance(op, int):
            print(f'R{op % len(state)}',state)
        else:
            transforms += 1
            print(op, state)
    if state != target:
        raise RuntimeError("Bad final state")
    print(transforms, 'transforms')
