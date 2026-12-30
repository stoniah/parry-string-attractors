"""Small instances of the lower bound and checks of its collision formula."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import reference


def canonical(w):
    i = w.index("a")
    return w[i:]+w[:i]


def closed(w):
    return {w} | {canonical(reference(w[i:]+w[:i])) for i in range(len(w))}


def check():
    # Verify both closed neighborhoods for the uniform obstruction.
    from transform import inverse
    assert "abcdb" not in set().union(*(closed(v) for v in closed("abbdc")))
    for k in range(3, 101):
        w = "a" + "b"*k + "dc"
        target = "a" + "b"*k + "cd"
        out = {w, "a" + "b"*(k-1) + "dbc", "a" + "b"*(k-1) + "cbd"}
        out.update("ac" + "b"*i + "d" + "b"*(k-i) for i in range(k))
        assert out == closed(w)
        incoming = {target, "adc" + "b"*k}
        incoming.update("a" + "b"*v + "d" + "b"*v + "c" + "b"*(k-2*v)
                        for v in range(k//2+1))
        incoming.update("a" + "b"*v + "c" + "b"*(k-v) + "d"
                        for v in range((k-1)//2+1))
        observed = {target}
        for i in range(len(target)):
            last = target[i:] + target[:i]
            word = inverse(last)
            assert reference(word) == last
            observed.add(canonical(word))
        assert observed == incoming and out.isdisjoint(incoming)
        if k <= 10:
            assert target not in set().union(*(closed(v) for v in closed(w)))
    print("Both neighborhood formulas checked for k = 3..100, direct search for k = 2..10")

    for k in range(11, 101):
        for t in range(8):
            u = k-4-t
            cut = "b"*t + "cbbbbda" + "b"*u
            h = t-4 if t >= 4 else 3-t
            assert reference(cut) == "b"*u + "ad" + "b"*h + "c" + "b"*(k-u-h)
    print("720 checks of the collision formula")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    check()
