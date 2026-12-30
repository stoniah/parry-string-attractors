"""Audit all gaps, cuts, and ordered pairs of necklaces for two exceptions."""
from collections import Counter, deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import reference

# (bulk letter, x, y), x <= y
CASES = ("cab", "abc", "bac", "baa", "abb")


def gap(word, p):
    a, b = [h for h, c in enumerate(word) if c != p]
    d = b - a - 1
    if word[a] == word[b]:
        return min(d, len(word) - 2 - d)
    return d if word[a] < word[b] else len(word) - 2 - d


def check_positions(w, b, p, x, y, t, s, first_x):
    """Check individual 1-based ranks too. Gap arithmetic could hide a common offset."""
    k = len(w) - 2
    offset = k - t - s if p < x else 0
    if x == y:
        actual = tuple(i+1-offset for i, c in enumerate(b) if c == x)
        if p > y:
            expected = (2*t+2 if s > t else 2*s+1, s+t+2)
        else:
            expected = (1, s-t+1 if s > t else t-s+2)
    else:
        actual = (b.index(x)+1-offset, b.index(y)+1-offset)
        if p > y:
            if first_x:
                expected = (2+t+s, 1+2*s) if s <= t else (2+2*t, 2+s+t)
            else:
                expected = (1+2*s, 2+t+s) if s <= t else (2+s+t, 2+2*t)
        elif p < x:
            if first_x:
                expected = (s-t+2 if s >= t else t-s+1, 1)
            else:
                expected = (1, s-t+1 if s > t else t-s+2)
        else:
            expected = (k-t+2, s+1) if first_x else (s+1, s+t+2)
    assert actual == expected, (w, b, actual, expected)


def cuts(case, k, i):
    p, x, y = case
    for first_x in (True, False):
        u, v, t = (x, y, i) if first_x else (y, x, k - i)
        for s in range(k - t + 1):
            left = s if p < x else k - t - s
            w = p * left + u + p * t + v + p * (k - t - left)
            if x == y:
                d = t - s if s <= t else s - t - 1
                h = min(d, k - d)
            elif p > y:
                if first_x:
                    h = k - t + s if s <= t else s - t - 1
                else:
                    h = t - s if s <= t else k + 1 + t - s
            elif p < x:
                if first_x:
                    h = k - s + t if s >= t else k + 1 - t + s
                else:
                    h = s - t - 1 if s > t else t - s
            else:
                h = t + s if first_x else t
            check_positions(w, reference(w), p, x, y, t, s, first_x)
            yield w, h


def diameter(case, k):
    p, x, y = case
    if x == y:
        return int(k >= 2)
    if p > y:
        return 1
    return 1 + int(k >= (3 if p < x else 2))


def check(limit):
    cuts_seen = pairs = 0
    for k in range(1, limit + 1):
        for case in CASES:
            p, x, y = case
            adj = {}
            for i in range(k + 1):
                word = x + p * i + y + p * (k - i)
                found = set()
                listed = list(cuts(case, k, i))
                for w, h in listed:
                    b = reference(w)
                    g = gap(b, p)
                    assert g == h, (case, k, i, w, b, g, h)
                    found.add(g)
                    cuts_seen += 1
                assert Counter(w for w, _ in listed) == Counter(
                    word[c:] + word[:c] for c in range(len(word)))
                vertex = gap(word, p)
                assert adj.setdefault(vertex, found) == found
            largest = 0
            for src in adj:
                queue, dist = deque([src]), {src: 0}
                while queue:
                    u = queue.popleft()
                    for v in adj[u]:
                        if v not in dist:
                            dist[v] = dist[u] + 1
                            queue.append(v)
                assert dist.keys() == adj.keys()
                largest = max(largest, max(dist.values()))
                pairs += len(dist)
            assert largest == diameter(case, k), (case, k, largest)
    print(f"k = 1..{limit}, {cuts_seen:,} labelled cuts, {pairs:,} ordered necklace pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the formulas")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 30)
