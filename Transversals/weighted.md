# Arbitrary intervals with weighted edge patterns

31 December 2026 · [Implementation](weighted.py) · [Literal interval tests](../Audit2026/occurrences.py) · [Prior work](../Audit2026/oc-query-prior.md)

**Theorem.** For the [edge dictionary](containment.md) of the padded text of length $N=n+2$, fix one polynomially bounded signed integer weight per edge. A query on any interval of the original text returns the sum over all fully contained occurrences of dictionary words, counting overlaps. The deterministic index uses $O(e\log(e+1))$ construction time and words and $O(\log(N+1)\log(e+1))$ worst-case time per query. Supply only the topologically numbered compact graph with edge initials and lengths as in [the input model](compact.md). Building it from text is excluded.

```python
from Transversals.weighted import WeightedIndex
from Transversals.rare_check import graph  # tiny test builder
rows, _ = graph((0,0,0), lengths=True)
h = WeightedIndex(rows, [1 for row in rows for _ in row])
assert h.query(0, 3) == 6  # three singletons, two doubles, one triple
```

## End weights on an edge

Write $P_v,S_v$ for shortest and longest strings reaching $v$, of lengths $m_v,D_v$. Write $q$ for the suffix link, using the source as parent of itself and the sink. Emit the sum of weights ending at each character of a path from the source. These emissions on an arc $i:v\to z$ depend only on the arc. A pattern starting earlier than the suffix $P_v$ of the path so far must reach $v$ via a longer equivalent suffix. At the first symbol this cannot use the shortest representative. Later within the label the prefix before its final symbol would stop at an implicit unary point. Thus use $P_v$ as the preceding context.

Drop the first symbol of $P_v$ followed by the full label. When $v$ is internal, the shortened prefix is $S_{q(v)}$. The only lost contribution on the label is $w_i$ at its **first** cell, by the same unary argument. When $v$ is the source the shift removes the first cell itself, whose entire emission is $w_i$. Thus to sum any positive prefix of the emissions, add $w_i$ to the corresponding shifted prefix sum, shortening its requested length by one only at the source.

Sort incoming blocks at each vertex by decreasing upper length $D_v+L_i$, with $L_i$ the arc length. Recover links by the [successor and ancestor algorithm](containment.md#recovering-suffix-links) with binary search on active depths. If the incoming arc is shortest, the shifted string reaches $q(z)$ by its longest path. Otherwise it reads the longest path to the tail $r$ of the next block's arc $f$, then $f$. This follows by consecutive lengths. In both cases remove the already read $S_{q(v)}$. It reaches an explicit node before the shifted endpoint for internal $v$, so cannot stop inside $f$. What remains is a longest-path tree segment from $q(v)$ to $r$, optionally followed by $f$, taking $r=q(z)$ when $f$ is absent.

Store whole arc sums and potentials equal to the sum along each longest path. An arc sum is $w_i$ plus the potential difference along the segment plus the optional last arc sum. Process by increasing $m_v+L_i$ for arcs and $D_u$ for potentials, arcs first on ties. The shifted path has length $m_v+L_i-1$, so every dependency is ready. A potential uses its parent potential and one whole arc. This shift of **labels** has precedent in [Inenaga, Lemma 10](https://arxiv.org/pdf/2401.04509v2#page=18). The additional step is tracking pattern weights.

## Two descents

Inside an arc, locate a requested last cell of a positive prefix in its shifted segment or final arc. Use power-of-two ancestors on the longest tree and compare string depths. Include the potential difference up to the child and $w_i$, even if the offset is zero. At a source arc's first cell simply return $w_i$. Each recursive step follows a smaller construction key. To skip long chains, locate the child occupying more than half the arc by testing the middle cell. Store power-of-two jumps along these children with sums of offsets and corrections. A jump applies exactly when the requested cell lies in the shifted descendant interval. These intervals nest. Try powers in descending order, then take one ordinary step, which terminates or at least halves the length. There are at most $e$ edges along a chain and $O(\log N)$ halvings.

For the outer descent read the suffix starting at the requested left boundary in reverse path order from the sink. Maintain its remaining length $s$ and the requested prefix length $k$. Each incoming block is found by binary search. Discard an arc of length $d$ when $s-d\ge k$, include its whole sum when $s\le k$, and otherwise include only its first $k-(s-d)$ emissions. That last case occurs at most once. Decrease $s$ by $d$.

Lift through the widest incoming block at each node. A reverse jump ending at $u$ of total length $d$ applies exactly when $m_u\le s-d\le D_u$, by concatenation and uniqueness at each length. Skip only jumps wholly discarded or wholly included. Again take descending powers then one ordinary edge. Outside the single cutoff crossing, that edge is light and at least halves the number of source paths. This starts at $N$. Both tables have logarithmically many levels, giving the stated costs. All corrections are signed sums over polynomially many terms. Only lengths drive the searches.

The dictionary and weights are static. General internal dictionary matching already has faster queries with text-sized storage. The distinction here is construction from the bare compressed graph for this restricted dictionary. This is a hand proof.
