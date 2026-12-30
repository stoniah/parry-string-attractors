"""Direct counts for the first family. See triples.md for the subsequent proof."""
from argparse import ArgumentParser
from itertools import combinations
from factors import SEEDS, bit, minimum, signatures


def supports(w):
    """Minimal occurrence supports, keeping only two consecutive lengths."""
    masks = []
    # The empty word occurs at all n+1 boundaries. Give each distinct
    # substring an integer label within its length.
    prev = [0]*(len(w)+1)
    freq = [len(prev)]
    for k in range(1, len(w)+1):
        labels = {}
        ids = [labels.setdefault((prev[i], c), len(labels))
               for i, c in enumerate(w[k-1:])]
        count = [0]*len(labels)
        for t in ids:
            count[t] += 1
        hits = [0]*len(labels)
        span = (1 << k)-1
        for i, t in enumerate(ids):
            # If every occurrence of the prefix (or suffix) extends,
            # its support is contained in the support being tested.
            if count[t] < freq[prev[i]] and count[t] < freq[prev[i+1]]:
                hits[t] |= span << i
        for r in hits:
            if r and not any((t & r) == t for t in masks):
                masks = [t for t in masks if t & r != r]
                masks.append(r)
        prev, freq = ids, count
    return masks


def third_choices(w, masks):
    """Enumerate first and second marks, with a mask of allowed third marks."""
    for i in range(len(w)-2):
        bad = [r for r in masks if not (r >> i) & 1]
        for j in range(i+1, len(w)-1):
            t = (1 << len(w)) - (2 << j)
            for r in bad:
                if not (r >> j) & 1:
                    t &= r
                    if t == 0:
                        break
            if t:
                yield i, j, t


def triple_count(w):
    masks = supports(w)
    return sum(t.bit_count() for _, _, t in third_choices(w, masks)), len(masks)


def experiment(k):
    h = 2**k
    start, n = 46*h+2, 20*h-3
    w = ''.join(str(bit(i)) for i in range(start, start+n))
    assert w[2*h-2:2*h-1+16*h:h] == ''.join(str(int(c) ^ (k % 2)) for c in SEEDS[0])
    assert minimum(start, n) == 3
    count, constraints = triple_count(w)
    if k <= 3:
        pos, full = signatures(w, 0, 0)
        assert count == sum((a | b | c) == full for a, b, c in combinations(pos, 3))
    predicted = h*(6*k*k+36*k+44)+2
    print(k, n, constraints, count, predicted, flush=True)
    assert count == predicted, 'formula failed'


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--max-k', type=int, default=6)
    args = parser.parse_args()
    print('k length minimal_supports triples formula')
    for k in range(args.max_k+1):
        experiment(k)
