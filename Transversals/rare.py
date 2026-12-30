"""Transversal recognition from minimal rare words or an annotated CDAWG.

See rare.md for the input conventions and the proof.
"""


def from_rare(freq, records):
    """Consume (first letter, last letter, prefix frequency, frequency) once
    per distinct occurring minimal rare word of length at least two.
    """
    count = [0]*len(freq)
    loss = [0]*len(freq)
    for a, b, parent, child in records:
        if a != b:
            return False
        count[a] += 1
        loss[a] = max(loss[a], parent-child)
    return all((n+1)*d <= f for n, d, f in zip(count, loss, freq))


def from_cdawg(edges, links):
    """Topological nodes, source 0, sink last, letters 0..k-1 incl. sentinels.
    edges[v] lists (first letter, target) for each outgoing arc.
    links[v] is (suffix link target, hard Weiner letter) at internal nodes.
    """
    k = len(edges[0])
    paths = [0]*len(edges)
    paths[-1] = 1
    for v in reversed(range(len(edges)-1)):
        paths[v] = sum(paths[t] for b, t in edges[v])
    freq = [0]*k
    for b, t in edges[0]:
        freq[b] = paths[t]

    # Batch the lookup of every b-extension at the suffix link target.
    requests = [[] for _ in edges]
    for v in range(1, len(edges)-1):
        parent, a = links[v]
        requests[parent].append((a, v))

    def records():
        lookup = [0]*k
        for parent, children in enumerate(requests):
            for b, t in edges[parent]:
                lookup[b] = paths[t]
            for a, v in children:
                for b, t in edges[v]:
                    # b is always present at parent, so stale cells are unused.
                    if paths[t] < lookup[b]:
                        yield a, b, paths[v], paths[t]

    return from_rare(freq, records())
