"""Stress-test the arbitrary-exception affine gap lemma without islpy."""
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transform import bbwt
from verify import reference


def check():
    rng = Random(48591)
    total = 0
    for q in range(1, 10):
        for trial in range(600):
            p = rng.choice("abcde")
            alphabet = "abcde".replace(p, "")
            if trial % 4 == 0:
                alphabet = rng.choice(alphabet)
            letters = rng.choices(alphabet, k=q)
            gaps = [rng.randrange(10) for _ in range(q+1)]
            if trial % 3 == 0:
                gaps = [g if g < 3 else 0 for g in gaps]
            values = sorted({0, *gaps})
            ranks = [values.index(g) for g in gaps]

            def read(lengths, transform):
                word = "".join(p*n + a for n, a in zip(lengths, letters)) + p*lengths[-1]
                output = transform(word)
                return output.replace(p, ""), [i for i, x in enumerate(output) if x != p]

            order, positions = read(ranks, bbwt)
            predicted = positions[:]
            for j in range(1, len(values)):
                stretched = [r + int(r >= j) for r in ranks]
                s, more = read(stretched, bbwt)
                assert s == order
                increment = values[j] - values[j-1] - 1
                for i in range(q):
                    predicted[i] += increment * (more[i] - positions[i])
            assert (order, predicted) == read(gaps, reference), (p, letters, gaps)
            total += 1
    print(total, "seeded checks of exceptional order and absolute output positions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    check()
