"""Transversal recognition from minimal rare words or an annotated CDAWG.

See rare.md for the input conventions and the proof.
"""


def from_rare(freq, records):
    """Consume (first letter, last letter, prefix frequency, frequency) once
    per distinct occurring minimal rare word of length at least two.
    """
    return from_records(len(freq), records)


def from_records(k, records):
    """Complete rare-word stream on [0,k). Order and repetitions do not matter."""
    loss = [0]*k
    for a, b, parent, child in records:
        d = parent-child
        if a != b or d > child or (loss[a] and loss[a] != d):
            return False
        loss[a] = d
    return True


def with_frequencies(freq, records):
    """O(log n) auxiliary bits. Each distinct rare word MUST occur once."""
    balance = 0
    for a, b, parent, child in records:
        if a != b:
            return False
        balance += (parent-child)*(freq[a]-2*child)
    return balance == 0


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

    return from_records(k, records())
