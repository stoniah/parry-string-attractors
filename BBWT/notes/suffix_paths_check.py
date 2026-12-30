"""Check both constructions and audit individual crossings in the packing proof."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from bijective_check import duval, runs
from edit_window_check import cyclic_rows
from multiple_edits_check import lcs
from oscillation_check import output
from suffix_paths import MARK, active, bijective, circular, tail


def lower(h, m, mode):
    if mode == 'C':
        s = circular(h, m)
        examples = [(s[1:], False), (s, True)]
        top = h
    else:
        z = bijective(h, m)
        examples = [(active(h, q)+z, q % 2 == 1) for q in range(5, h)]
        top = h-1
    base = None
    for s, high in examples:
        factors = [s] if mode == 'C' else duval(s)
        if mode == 'B':
            assert factors == [s[:-len(z)]]+[active(h, h)]*m+[tail(h)]
        ordered = cyclic_rows(factors)
        start = (len(s) if mode == 'C' else len(factors[0])) - len(MARK)
        deleted = set(range(start, start+len(MARK))) | {start-top, start-top-1}
        if mode == 'C':
            deleted.update(range(1+int(high)))
        else:
            # Remove all leading zeros that are not common to every phase.
            deleted.update(range(start-h-4))
        projected = ''.join(c for i, c in ordered if i not in deleted)
        score = runs(projected)-2*(top-1)*high
        if base is None:
            base = score
        assert base == score
        rank = {i: k for k, (i, _) in enumerate(ordered)}
        for d in range(1, top):
            p = top-d
            k = rank[start-d]
            if mode == 'C':
                expected = '1'*p+('010' if high else '100')+'1'*p
                left = k-(p+1 if high else 0)
            else:
                q = start-h
                group = '1'*p+'00'+'1'*p
                below = len(range(q+1+int(high), h, 2))
                left = k-m-below*len(group)-(p+1 if high else 0)
                expected = ('1'*m+group*below+('1'*p+'010'+'1'*p if high else '1')
                            + group*len(range(5, q, 2)))
            rows = ordered[left:left+len(expected)]
            assert ''.join(c for _, c in rows) == expected
            assert all(s.startswith('1'*d+MARK, i) for i, _ in rows)
        raw = ''.join(c for _, c in ordered)
        if s != examples[0][0]:
            diff = (runs(raw)-previous)*(1 if high else -1)
            assert abs(diff-2*(top-1)) <= 30
        previous = runs(raw)


def audit(text, stats, widths=(1, 2, 3, 5)):
    """Finite keys of length 4n suffice even for comparisons after shifts."""
    n = len(text)
    cap = 4*n
    paid = defaultdict(set)
    events = defaultdict(set)
    all_reports = defaultdict(set)
    light = Counter()

    def state(i):
        # The longest Lyndon prefix is the first factor. Use a slow
        # suffix test, independent of the two-pointer factorization.
        keys, labels, factors = {}, {}, []
        a = i
        while a < n:
            for b in range(n, a, -1):
                f = text[a:b]
                if all(f < f[j:] for j in range(1, len(f))):
                    break
            factors.append((a, b))
            repeated = f*(cap//len(f)+2)
            for x in range(a, b):
                keys[x] = repeated[x-a:x-a+cap]
                labels[x] = f[x-a-1]
            a = b
        assert [text[a:b] for a, b in factors] == duval(text[i:])
        return keys, labels, factors

    def residual(keys, labels, drop):
        return ''.join(labels[x] for x in sorted(keys, key=keys.get) if x not in drop)

    new, after, pieces = state(n-1)
    for i in range(n-2, -1, -1):
        old, before, previous = new, after, pieces
        new, after, pieces = state(i)
        assert all(new[x] <= old[x] for x in old)
        end = pieces[0][1]
        cut = len(previous)-len(pieces)+1
        assert previous[cut:] == pieces[1:]
        if not cut:
            assert residual(old, before, set()) == residual(new, after, {i})
            continue
        a, k = max(previous[:cut], key=lambda ab: ab[1]-ab[0])
        drop = set(range(i+1, a)) | set(range(k, end))
        light.update(drop)
        drop.add(a)
        reported = defaultdict(set)
        for width in widths:
            if k-a <= width:
                continue
            low, high = new[k-width], old[k-width]
            for b, c in pieces[1:]:
                for j in range(b, c):
                    if not low < old[j] < high:
                        continue
                    e = b+(j-b+width) % (c-b)
                    assert old[j][:width] == text[k-width:k]
                    assert c-b > width
                    stats['all reports'] += 1
                    for shift in range(width):
                        key = (width, shift, (k+shift)//width, b, c)
                        assert e not in all_reports[key]
                        all_reports[key].add(e)
                    d = width
                    while d < k-a and text[k-d-1] == text[b+(e-b-d-1) % (c-b)]:
                        d += 1
                    reported[width].add(k-d)
        charged = {}
        for x in range(a+1, k):
            assert before[x] == after[x]
            d = k-x
            for b, c in pieces[1:]:
                for j in range(b, c):
                    if before[x] == before[j] or not new[x] < old[j] < old[x]:
                        continue
                    e = b+(j-b+d) % (c-b)
                    assert old[j][:d] == text[x:k]
                    assert new[x][d:cap] < old[e][:cap-d] < old[a][:cap-d]
                    assert c-b > d
                    stats['crossings'] += 1
                    # Check all witnesses, including ones no matching would need.
                    for width in widths:
                        if width > d:
                            continue
                        for shift in range(width):
                            key = (width, shift, (k+shift)//width, b, c)
                            assert e not in paid[key]
                            paid[key].add(e)
                            events[key].add(k)
                    charged[x] = e
        for width in widths:
            skip = drop | set(range(max(a, k-width+1), k)) | set(charged)
            assert skip <= (drop | set(range(max(a, k-width+1), k)) | reported[width])
            z = residual(old, before, skip)
            assert z == residual(new, after, skip | {i})
        if n <= 8:
            u, v = residual(old, before, set()), residual(new, after, set())
            assert len(u)+len(v)-2*lcs(u, v) <= 1+2*(len(drop)+len(charged))
    assert max(light.values(), default=0) < n.bit_length()
    pool = defaultdict(list)
    for (w, shift, bucket, b, c), pts in all_reports.items():
        ordered = sorted(pts)
        gaps = [y-x for x, y in zip(ordered, ordered[1:]+[ordered[0]+c-b])]
        assert min(gaps) >= w
        pool[w, shift, bucket].append((b, c))
    for cycles in pool.values():
        ordered = sorted(cycles)
        assert all(c <= x for (_, c), (x, _) in zip(ordered, ordered[1:]))
    for key, pts in paid.items():
        w, _, _, b, c = key
        ordered = sorted(pts)
        gaps = [y-x for x, y in zip(ordered, ordered[1:]+[ordered[0]+c-b])]
        assert min(gaps) >= w
        if len(events[key]) > 1:
            stats['moving ends'] += 1
    stats['words'] += 1


def main():
    stats = Counter()
    for alphabet, limit in [('01', 11), ('012', 7)]:
        for n in range(1, limit+1):
            for z in product(alphabet, repeat=n):
                s = ''.join(z)
                audit(s, stats)
                if n <= 8:
                    u, v = output(s, 'S'), output(s[1:], 'S')
                    assert len(u)+len(v)-2*lcs(u, v) <= 3
    rng = Random(8171)
    for _ in range(550):
        audit(''.join(rng.choices('00001112', k=rng.randrange(10, 52))), stats)
    print('packing', dict(stats))
    for h in range(7, 14):
        for m in (1, 2, 7):
            lower(h, m, 'C')
        for m in (0, 1, 4):
            lower(h, m, 'B')
    print('binary families checked through h = 13')


if __name__ == '__main__':
    main()
