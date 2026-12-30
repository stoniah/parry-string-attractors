"""Finite audit of the standard BBWT properties proved in Inversion.lean.
Uses the independent BBWT in verify.py and all weak orders through length 8.
"""
from verify import reference, patterns
from transform import inverse


def audit(L):
    n = len(L)
    F = ''.join(sorted(L))
    # Stable rank formula used as the definition of LF in Lean.
    lf = [i + sum(c < d for c in L[i+1:]) - sum(c > d for c in L[:i])
          for i,d in enumerate(L)]
    # Independently derive inverse LF by a stable sort.
    psi = sorted(range(n),key=lambda j:L[j])
    assert all(psi[lf[i]] == i and F[lf[i]] == L[i] for i in range(n))
    marked = set()
    parts = []
    for j in range(n):
        if j in marked:
            continue
        i = j
        part = []
        while i not in marked:
            marked.add(i)
            part.append(i)
            i = psi[i]
        assert i == j
        parts.append(part)
    order = [i for part in reversed(parts) for i in part]
    pos = [0]*n
    for j,i in enumerate(order):
        pos[i] = j
    decoded = inverse(L)
    assert ''.join(F[i] for i in order) == decoded
    for part in parts:
        least = min(F[j] for j in part)
        for i in part:
            assert decoded[pos[i]] == F[i]
            if least < F[i]:
                assert pos[lf[i]] + 1 == pos[i]
    b = reference(L)
    assert ''.join(sorted(b)) == F
    assert reference(decoded) == L and inverse(b) == L
    if n:
        assert b[0] == L[-1]
        if L[0] == F[-1]:
            assert b == reference(L[1:]) + L[0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    total = 0
    for n in range(9):
        for L in patterns(n):
            audit(L)
            total += 1
        print(n,total,'cumulative checks',flush=True)
