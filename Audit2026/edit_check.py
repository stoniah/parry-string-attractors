"""Independent literal row oracle, regression and simultaneous projections."""
from collections import Counter
from functools import lru_cache
from itertools import product, groupby
from pathlib import Path
from random import Random
import sys


def words(bound):
    for n in range(bound + 1):
        for v in product("01", repeat=n):
            yield "".join(v)


def cfl(s):
    # Repeatedly peel the least nonempty suffix. Check its defining inequalities.
    right = []
    while s:
        v = min(s[j:] for j in range(len(s)))
        assert all(v < v[j:] for j in range(1, len(v)))
        assert not right or v >= right[-1]
        right.append(v)
        s = s[:-len(v)]
    return right[::-1]


@lru_cache(maxsize=2048)
def rows(s, mode):
    if mode == "S":
        s += "$"
    fs = cfl(s) if mode == "B" else [s]
    result = []
    a = 0
    for v in fs:
        if v:
            # Twice the total length exceeds every pairwise Fine-Wilf threshold.
            ring = v * (2 * len(s) // len(v) + 2)
            result += [(ring[j:j+2*len(s)], a+j, v[j-1]) for j in range(len(v))]
        a += len(v)
    return sorted(result)


def output(s, mode, keep=None):
    return "".join(x for _, i, x in rows(s, mode) if keep is None or i in keep)


def runs(s):
    return len(list(groupby(s)))


def loss(a, b):
    # The j-th bit records a unit increment across a row of LCS lengths.
    mask = {}
    for j, v in enumerate(b):
        mask[v] = mask.get(v, 0) | 1 << j
    state = 0
    for v in a:
        x = mask.get(v, 0) | state
        state = x & ~(x - (2 * state + 1))
    return len(a) - state.bit_count()


def regression():
    p = "00110010"
    assert cfl(p) == ["0011", "001", "0"] and cfl(p+"1") == ["0011", "00101"]
    for s in (p, p + "1"):
        at = {i: (k, c) for k, i, c in rows(s, "B")}
        assert at[3][1] == "1" and at[6][1] == "0"
        assert at[3][0][:2] == at[6][0][:2] == "10"
        assert (at[6][0] < at[3][0]) == (s == p)
    assert 4 + (6 - 4 + 1) % 3 not in {5, 6, 7}
    # Mutations: reusing every old ID, sorting finite rotations, and
    # conflating the order of row identities with the projected letters.
    assert output(p, "B") != output(p+"1", "B", set(range(len(p))))
    v = "101"
    assert "".join(w[-1] for w in sorted(f[i:]+f[:i] for f in cfl(v)
                                          for i in range(len(f)))) != output(v, "B")
    for mode in "CS":
        orders = [[i for _, i, _ in rows("1111"+x, mode) if 0 < i < 4] for x in "02"]
        assert orders[0] == orders[1][::-1]
        assert output("11110", mode, {1, 2, 3}) == output("11112", mode, {1, 2, 3})


# Only the systems under test and their input generators come from the drafts.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "BBWT" / "notes"))
from universal import extension_positions, replacement_positions
from prepend import Prepend
from edit_window import sentinel_pair
from bijective_witness import witness
from suffix_paths import active, bijective, circular

stats = Counter()


def extensions(p, tails):
    for mode in "BCS":
        keep = set(extension_positions(p, mode == "B"))
        old = output(p, mode, keep)
        assert len(old) == len(keep)
        for t in tails:
            assert output(p+t, mode, keep) == old, (p, mode, keep, t)
            stats["extensions"] += 1
            stats["retained"] += len(keep)


def holes(p, sites, replacements):
    keep = set(replacement_positions(p, sites))
    assert not keep.intersection(sites)
    for repl in replacements:
        changes = dict(zip(sites, repl))
        new, projected = "", set()
        for i, x in enumerate(p):
            if i in keep:
                projected.add(len(new))
            new += changes.get(i, x)
        for mode in "CS":
            assert output(new, mode, projected) == output(p, mode, keep)
            stats["replacements"] += 1


def packing(text):
    """Use literal keys before/after each prepend, for every small depth.

    Compare all pairs of reports with close ends, including circular seams.
    Binning with any offset follows. No need to decide which reports are paid.
    """
    n = len(text)
    reports = {}
    def state(i):
        keys = {}
        intervals = []
        a = i
        for f in cfl(text[i:]):
            intervals.append((a, a+len(f)))
            for j in range(len(f)):
                keys[j+a] = ((f[j:]+f[:j])*(2*n//len(f)+1))[:2*n]
            a += len(f)
        return intervals, keys

    factors, key = state(n)
    for i in reversed(range(n)):
        before, old = factors, key
        factors, key = state(i)
        assert all(key[j] <= old[j] for j in old)
        popped = [f for f in before if f not in factors]
        if not popped:
            continue
        a, k = max(popped, key=lambda x: x[1]-x[0])
        for d in range(1, min(8, k-a)):
            events = reports.setdefault(d, [])
            for b, c in factors[1:]:
                for j in range(b, c):
                    if not key[k-d] < old[j] < old[k-d]:
                        continue
                    assert c-b > d and old[j][:d] == text[k-d:k]
                    e = (j-b+d) % (c-b)
                    for end, x, y, f in events:
                        if abs(k-end) >= d:
                            continue
                        if (b, c) != (x, y):
                            assert c <= x or y <= b
                        else:
                            assert d <= abs(e-f) <= c-b-d
                            stats["same cycle pairs"] += 1
                            stats["distinct ends"] += k != end
                    events.append((k, b, c, e))
                    stats["reports"] += 1
        stats["pops"] += len(popped)


def replay(p):
    script, out = Prepend(), []
    for i in reversed(range(len(p))):
        delete, insert = script.push(p[i])
        for j, c in delete:
            assert out.pop(j) == c
        for j, c in insert:
            assert 0 <= j <= len(out)
            out.insert(j, c)
        assert "".join(out) == output(p[i:], "B")
        stats["replayed"] += 1


def quartet(h, z, m):
    records = "".join("0"+"011"*j+"0000"+"1"*(3+h-j)+"001"+
                      "0"+"011"*j+"01000"+"1"*(3+j)+"001" for j in range(1, h+1))
    x = "0"*z+"1"+records+"0"+"011"*m
    r = 7*h+16-h%2
    for mode, inc in zip("CBS", ([0, 0, 2*h, 0], [0, 1, 2*h, 0], [1, 2, 2*h+1, 1])):
        out = [output(x+"011"[:i], mode) for i in range(4)]
        assert [runs(w)-r for w in out] == inc
        keep = set(extension_positions(x+"01", mode == "B"))
        for q in (1, 2, 7, 31, 197):
            y = x+"011"+"0"*(q-1)
            new = output(y, mode)
            assert runs(out[2]) - runs(new) == 2*h - (mode != "C" and q > 1)
            assert h <= loss(out[2], new) <= len(out[2])-len(keep)
            assert output(y, mode, keep) == output(x+"01", mode, keep)
            stats["sharpness"] += 1
        rows.cache_clear()


def lower():
    for h, z, extra in product(range(2, 7), (5, 6, 13), (2, 5)):
        quartet(h, z, h+extra)
    for k in range(6, 17):
        s = ("0"*(k-2)+"1"*k+"0"+
             "".join("0"+"1"*i+"000"+"1"*i+"01"+"0"*(i-2) for i in range(2,k-1))+
             "0"+"1"*(k-1)+"000"+"1"*(k-1)+"01")
        assert runs(output(s, "B")) == 6*k-12
        assert runs(output(s[:-1], "B")) == 8*k-17
        assert runs(output(s[:-1]+"0", "B")) == 8*k-17
        assert runs(output(s+"2", "B")) == (34 if k == 6 else 8*k-12)
    for h in (7, 14, 23):
        for a, b in ((h+8, 4000), (4000, 0), (4000, 100)):
            s, t = sentinel_pair(h, a, b)
            assert runs(output(t, "S")) - runs(output(s, "S")) >= 2*(h-1)-20
            rows.cache_clear()
    for alphabet, names in [(2, 1), (3, 2)]:
        f, y, keys, _ = witness(2, names, alphabet, pad=5)
        assert cfl("".join(f)) == f and cfl(y) == [y]
        drop, a = set(range(9)) | set(range(len(y)-5, len(y))), 9
        for i, v in enumerate(f[2:-1]):
            first = a + len(v) - (6 if i % 2 == 0 else 4)
            assert v[first-a:first-a+3] == "000"
            drop.update(range(first, first+4))
            a += len(v)
        keep = set(range(len(y))) - drop
        assert runs(output(y, "B", keep))-runs(output("".join(f), "B", keep)) == 4*keys
        rows.cache_clear()
    # Check actual changes on the right-to-left families, in both phases.
    for h in (7, 9):
        x = circular(h, 2)
        assert runs(output(x, "C")) - runs(output(x[1:], "C")) >= max(1, 2*(h-1)-30)
        for q in range(5, h-1):
            a, b = [runs(output(active(h, r)+bijective(h, 2), "B")) for r in (q, q+1)]
            assert (a-b)*(1 if q%2 else -1) >= max(1, 2*(h-2)-30)
        rows.cache_clear()


def main():
    regression()
    # Deletion-minimized from the frozen packing generator, seed 8171.
    moving = "00112100012112101"
    packing(moving)
    assert stats["distinct ends"] == 1
    replay(moving)
    for p in words(8):
        extensions(p, list(words(4)))
        replay(p)
        packing(p)
        if len(p) <= 6:
            for i in range(len(p)):
                for j in range(i+1, len(p)):
                    holes(p, [i, j], product(("", "0", "1", "101"), repeat=2))
    rng = Random(310122)
    for _ in range(100):
        alphabet = "0123456789"[:rng.choice([2, 3, 5, 10])]
        def draw(n):
            return "".join(rng.choices(alphabet, k=n))
        p = draw(rng.randrange(10, 95))
        replay(p)
        packing(p)
        extensions(p, [draw(100), p, p[::-1], "0"*101, "9"*97])
        for mode in "BCS":
            assert output(p, mode).translate(str.maketrans("0123456789", "abcdefghij")) == \
                   output(p.translate(str.maketrans("0123456789", "abcdefghij")), mode)
        sites = sorted(rng.sample(range(len(p)), rng.randrange(1, 7)))
        holes(p, sites, [[draw(rng.randrange(15)) for i in sites] for _ in range(8)])
    lower()
    print("Edit audit", dict(stats))


if __name__ == "__main__":
    main()
