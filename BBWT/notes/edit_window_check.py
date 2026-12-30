"""Direct tests for edit-window.md. Run from the repository root with Python 3."""
from itertools import product
from random import Random

from bijective_check import duval, runs, order
from bw_witness import gain_bound
from edit_window import append_pair, sentinel_pair, prepend_pair, clustered, helpers, MARK


def cyclic_rows(factors):
    """Return pairs of (text offset, label) in periodic order."""
    labels = ''.join(f[-1]+f[:-1] for f in factors)
    return [(i, labels[i]) for i in order(factors)]


def count(factors):
    return runs(''.join(c for _, c in cyclic_rows(factors)))


def middle_pairs(h, pad):
    """Compare every predicted interval of the two words, including edges."""
    x, y = append_pair(h, pad)
    assert duval(x) == [x] and duval(y) == [y]
    for suffix in ('', '$'):
        for old in (x, x+'0'):
            for z in (old, y):
                s = z+suffix
                out = cyclic_rows([s])
                # Keep the protected rows and the helpers, locate the
                # moving row by its physical position relative to MARK.
                start = len(x)-len(MARK)
                ranks = {i: k for k, (i, _) in enumerate(out)}
                for d in range(1, h):
                    p = h-d
                    r = ranks[start-d]
                    left = r-(p+1 if z == y else 0)
                    prefix = '1'*d+MARK
                    interval = out[left:left+2*p+3]
                    assert all(s.startswith(prefix, i) for i, _ in interval)
                    labels = ''.join(c for _, c in interval)
                    expected = '1'*p+'010'+'1'*p if z == y else '1'*(p+1)+'00'+'1'*p
                    assert labels == expected
            assert count([y+suffix])-count([old+suffix]) >= 2*(h-1)-24
    # Change the rightmost bit rather than appending. Padding by zero
    # singletons moves the substitution to an interior position.
    for q in (0, 3):
        a = x+'0'*(q+1)
        b = y+'0'*q
        assert duval(a) == [x]+['0']*(q+1) and duval(b) == [y]+['0']*q
        assert count(duval(b))-count(duval(a)) >= 2*(h-1)-26
    return count([y])-count([x])


def left_pairs(h, copies, sigma, pad):
    x, y, f, m = prepend_pair(h, copies, sigma, pad=pad)
    assert duval(x) == f and duval('1'+x) == ['1']+f and duval(y) == [y]
    # Remove the modified first label and the four separator/trailer
    # positions per record from both outputs, plus the end of the tail.
    drop = {0, *range(len(x)-5, len(x))}
    offset = 0
    for record in f[:-1]:
        a = offset+record.rindex('000')
        drop.update(range(a, a+4))
        offset += len(record)
    assert len(drop) == 8*m+6
    def profile(factors, shift):
        entries = cyclic_rows(factors)
        return (runs(''.join(c for _, c in entries)),
                runs(''.join(c for i, c in entries if i >= shift and i-shift not in drop)))
    a, b = profile(f, 0)
    c, e = profile([y], 1)
    g, v = profile(['1']+f, 1)
    assert e-b == e-v == 2*m*h
    assert min(c-a, c-g) >= 2*m*h-2*(len(drop)+1)
    return len(x), c-a, c-g


def check_cluster(h, d, f, front, back):
    changes = []
    for first in (False, True):
        x, y, (a, b) = clustered(h, d, f, first, front, back)
        assert duval(x) == [x] and duval(y) == [y]
        assert a >= front and b <= len(x)-back
        gain = count([y])-count([x])
        assert gain >= gain_bound(h, d, f)
        changes.append(gain)
    return changes


def check_split(s, p):
    """Check all matching contexts, label losses and external ties in the proof."""
    cap = 4*len(s)+5
    def inf(w):
        return (w*((cap+len(w)-1)//len(w)))[:cap]

    def rows(factors):
        return [(inf(f[i:]+f[:i]), f[i-1]) for f in factors for i in range(len(f))]

    blocks = duval(s)
    left = []
    z = 0
    while z < p:
        f = blocks[len(left)]
        left.append(f)
        z += len(f)
    right = blocks[len(left):]
    full = rows(left)
    assert len(full) == z
    # Sweep the tail, checking that an external row is never passed.
    done = []
    hi = len(s)
    root = '$'
    external = [key for key, _ in full]
    while right:
        top = right[-1]
        assert all(inf(top) <= key for key in external)
        for i in range(z, hi):
            lo = (s[i:hi]+inf(root))[:cap]
            up = (s[i:hi]+inf(top))[:cap]
            assert lo < up
            # At equal keys place external rows after the moving row.
            assert not any(lo <= key < up for key in external)
        while right and right[-1] == top:
            done.append(right.pop())
            hi -= len(top)
        root = top
    assert hi == z and full+rows(reversed(done)) == rows(blocks)

    blend = full+rows([s[z:]+'$'])[:-1]
    clipped = duval(s[:p])
    proxy = rows(clipped)+rows([s[p:]+'$'])[:-1]
    cut = z-len(left[-1]) if left else 0
    if left:
        assert clipped[:len(left)-1] == left[:-1]
        chunk = clipped[len(left)-1:]
        assert len(set(chunk)) <= (p-cut).bit_length()
    assert blend[:cut] == proxy[:cut]
    for i in range(cut, p):
        assert blend[i][0].startswith(s[i:p]) and proxy[i][0].startswith(s[i:p])
    for i in range(p, z):
        assert blend[i][0].startswith(s[i:z]) and proxy[i][0].startswith(s[i:z])
    # After the sentinel the two cyclic representatives may diverge.
    for i in range(z, len(s)):
        assert blend[i][0].startswith(s[i:]+'$') and proxy[i][0].startswith(s[i:]+'$')
    diff = sum(a[1] != b[1] for a, b in zip(blend, proxy))
    assert diff <= 2+(p-cut).bit_length()
    return diff


def literature(k):
    # C_k, Jeon and Köppl Lemma 36. Use the actual cyclic predecessor
    # in each factor even outside the range where the family is Lyndon.
    c = ('a'*(k-2)+'b'*k+'a'+
         ''.join('a'+'b'*i+'aaa'+'b'*i+'ab'+'a'*(i-2) for i in range(2, k-1))+
         'a'+'b'*(k-1)+'aaa'+'b'*(k-1)+'ab')
    return len(c), count(duval(c)), count(duval(c+'c'))


def main():
    trials = lost = 0
    for alphabet, limit in [('01', 9), ('012', 6)]:
        for n in range(1, limit+1):
            for word in product(alphabet, repeat=n):
                for p in range(n+1):
                    lost += check_split(''.join(word), p)
                    trials += 1
    rng = Random(217)
    for _ in range(420):
        n = rng.randrange(2, 85)
        lost += check_split(''.join(rng.choices('00001112', k=n)), rng.randrange(n+1))
        trials += 1
    print('splits and differing labels', trials, lost)
    for h in (2, 3, 5, 10, 20, 32, 63, 96):
        gain = middle_pairs(h, h // 3)
        print('append', h, gain)
        for before in (h+6, h+19, h+6+len(helpers(h)), 2*len(helpers(h))):
            for after in (0, 1, 4, len(helpers(h))+5):
                if before < h+6+len(helpers(h)) and after < len(helpers(h))+4:
                    continue
                x, y = sentinel_pair(h, before, after)
                assert [j for j in range(len(x)) if x[j] != y[j]] == [before]
                assert count([y+'$'])-count([x+'$']) >= 2*(h-1)-24
    for args in [(1, 1, 2, 0), (2, 1, 2, 0), (2, 3, 3, 13), (3, 1, 2, 0)]:
        print('prepend', args, left_pairs(*args))
    for args in [(4, 2, 2), (4, 3, 1), (8, 2, 3), (16, 2, 1), (128, 1, 1)]:
        print('cluster', args, check_cluster(*args, 31, 57))
    for k in range(7, 33):
        n, a, b = literature(k)
        assert a == 6*k-12 and b == 8*k-12
    print('append formulas for C_k, 7 through 32')


if __name__ == '__main__':
    main()
