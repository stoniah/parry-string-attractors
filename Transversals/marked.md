# Verifying arbitrary string attractors on compressed input

30 December 2026 · [Balanced implementation](centroid.py) · [Deletion queries](deletion.md) · [Audit](../Audit2026/marked.md) · [Exhaustive tests](marked_check.py) · [Large cases](compact_demo.py) · [One mark per letter](compact.md)

Let $w$ be a word of length $n$. Given an **arbitrary** set of $g$ marked positions, find a shortest nonempty factor having no occurrence that meets a mark. Absence of such a factor certifies a string attractor. The length also answers verification for every cutoff on the factor length.

**Theorem.** Suppose the input is the compact directed acyclic word graph (CDAWG) with $e$ edges of the text with two fresh boundary letters, as in the [preceding note](compact.md). With only edge lengths and initials one can solve this problem in

$$
O(e\log(e+1)+g\log(n+2))\ \text{time and}\ O(e)\ \text{working words}.
$$

With incoming arcs already in the reverse-grammar order the bound becomes $O(e+g\log(n+2))$. Preprocessing is independent of the marks. Marks can be streamed in arbitrary order. A failure gives the leftmost interval among the shortest missed factors and the frequency of that factor. Input graph construction is excluded. We use a word RAM with $O(\log(n+2))$-bit words large enough for the decorated string length, which is at most quadratic.

The [linear-space implementation](centroid.py) now realizes both bounds, with the [balancing details and proof here](deletion.md#balancing-the-decorated-grammar). The original [reference code](marked.py) implements the same reduction with a simpler balancing procedure. Its preprocessing time and space are both $O(e\log(n+2))$, and a query takes $O((e+g)\log(n+2))$ time. The linear-size variant in the theorem uses the [balancing theorem of Ganardi, Jeż and Lohrey](https://arxiv.org/abs/1902.03568).

```python
from Transversals.rare_check import graph  # slow builder for tiny examples
from Transversals.marked import MarkIndex

edges, _ = graph((0, 1, 0, 0, 0, 1), lengths=True)
index = MarkIndex(edges)
assert index.shortest([1, 2]) == (3, 6, 1)
assert index.shortest(range(6)) is None
```

Intervals are zero-based and half-open. Positions 1 and 2 meet both [minimal failures over all choices](basis.md#what-the-list-tells-us) of `010001`, yet the chosen marks miss `001`. This illustrates why the two questions require different tests.

## One candidate per edge

Take each edge $i$ from $u$ to $v$ with initial $b$, including edges from the source. Its candidate is $P_u b$ where $P_u$ is the shortest path string to $u$. Exclude edges beginning with boundary symbols. All remaining candidates are factors of $w$ since an internal node represents repeated strings, which contain no boundary symbols.

A shortest missed word of length one is represented at the source. For longer ones, dropping either endpoint strictly increases frequency. Otherwise all occurrences of the shorter word would extend to the missed word, making the shorter one missed too. The [edge argument](compact.md#what-an-edge-represents) therefore applies to this fixed set of marks as well. This step uses the known correspondence for [minimal rare words](https://arxiv.org/pdf/2402.18090#page=10). We can test the entire superset of candidates.

## Record candidate starts in a grammar

Reverse the edges and order each node's list of predecessors by decreasing maximum length of paths arriving through that edge. Use the [CDAWG grammar of Belazzougui and Cunial](https://arxiv.org/pdf/1705.08640#page=7). Explicitly, let $D_v$ be the longest distance from the source. An edge $i=(u,v)$ of length $L$ corresponds to a block starting at offset $D_v-D_u-L$ in the list of paths to $v$ in decreasing order of length. This block consists of the paths to $u$ in the same order, followed by that edge. The blocks partition the list. At the sink the list is the nonempty suffixes in order of their starting positions.

Use a terminal $B$ of width one for a text position and a terminal $E_i$ of width zero for each edge. Insert $E_i$ immediately **before the last position in its block**, at every expansion of that edge. If several tokens precede the same position, their order is immaterial.

**Key property.** The positions tagged by $E_i$ are exactly the starts of the occurrences of $P_u b$. Indeed the last path in the block uses the shortest path to $u$. Each expansion of the block fixes a continuation from $v$ to the sink. Pairing those paths gives precisely the suffixes beginning with $P_u b$, since after reading $b$ the remainder of edge $i$ is forced. Consequently the first such position is obtained using a longest continuation, and the number of copies is the number of paths from $v$ to the sink.

The placement has a linear-size implementation. For each node keep its decorated expansion with the final $B$ removed. This is empty at the source. For each incoming edge in order concatenate the predecessor's stored string, $E_i$, then $B$. Omit the very last $B$ of the node, restoring it at the sink. There are $O(e)$ symbol references. Sorting costs $O(e\log(e+1))$ if necessary.

The expanded grammar has $N=n+2$ occurrences of $B$. Each position gets at most one token per arc on its suffix path. Since arc lengths are positive, the decorated length is at most $N(N+1)$. Apply [linear-time straight-line program balancing, Theorem 1.2](https://arxiv.org/pdf/1902.03568#page=2) to the string over this enlarged alphabet, counting *all* terminals in its length for balancing. We get a binary grammar of size $O(e)$ and depth $O(\log N)$. Keep the widths separately. Terminal leaves carrying the same token can be identified.

## Sparse marks on a binary grammar

For every symbol $X$ compute its width $s(X)$, the number of $B$ leaves. We seek the minimum, over all occurrences of $X$ and marks strictly to the right of that occurrence in leaf order, of the number of $B$ leaves **between** the expansion and the marked leaf. Use infinity when there is no such mark. Call this minimum $d(X)$.

Initialize all entries to infinity. For each supplied mark, descend to the corresponding $B$ leaf by widths, adding one to its zero-based index for the left boundary symbol. When turning right at $X\to YZ$, let $p$ be the zero-based local index of the mark in $Z$. Record $d(Y)\gets\min(d(Y),p)$. Left turns need no update.

After all marks, make a single pass in parent-before-child order over all rules. At $X\to YZ$ make both updates

$$
d(Y)\gets\min(d(Y),d(X)+s(Z)),\qquad
d(Z)\gets\min(d(Z),d(X)).
$$

Every update has an actual witnessing occurrence if finite. Conversely, for any occurrence of a symbol followed by a marked leaf, their lowest common ancestor has the occurrence on the left and the mark on the right. The descent recorded the exact distance at that left child. The pass propagates it to the desired descendant, or a smaller witnessed value. Shared rules are safe because every occurrence contains the same ordered children with the same widths.

For a token $E_i$ the distance is zero when the very position it tags is marked. Its candidate is missed exactly when $d(E_i)\ge |P_u|+1$. Scan the edges for the minimum length and then the leftmost start among failures. This proves the claimed time and space, including empty inputs and empty mark sets.

## Reference implementation and experiments

The original executable uses immutable AVL concatenations, joining trees down the taller spine and rebalancing on return. A join creates at most logarithmically many nodes. Unused intermediate nodes stay unreachable and receive no finite distance. The code scans its entire grammar once per query. Run `python3 -B Transversals/marked_check.py --extended` to compare with literal coverage masks for every subset of positions through length eight, up to renaming. Add `--centroid` to test the linear-space version.

[The compressed demo](compact_demo.py) also checks the [transversal algorithm](compact.md). For a nonempty base word $w$, insert the same Zimin word $Z_h$ into every gap, including both ends. Here $Z_0$ is empty and $Z_{j+1}=Z_j\,j\,Z_j$, with base letters recoded above the padding alphabet. The scale is $s=2^h$. At each new level $i<h$, an initial padding letter $j\ge i$ below $h$ forces the rest of $jZ_j$ of total length $2^j$ and reaches level $j+1$. Each such level also allows the base initials and the final sentinel. Level $h$ allows the latter alternatives only. The original source becomes level $h$. Each base edge of length $L$ now has length $sL$, with the final sentinel counted as just one character when present. The fresh initial sentinel goes directly from the new source to the sink. These rules follow by reading suffixes beginning inside a padding block and suffixes beginning on a base letter. The levels have distinct right languages by their possible initials, and the old internal states remain distinct under the injective block code. The demo compares the resulting graphs with independently minimized tries on small inputs.

A shortest failure over all transversals of length $m$ in the base word scales to length $(m-1)s+1$. Indeed each factor inside padding is good by the [recursive criterion](linear.md) on $Z_h$ and identical copies. A factor touching base positions extends around every occurrence of its base projection by the same padding, hence inherits goodness of that projection. Conversely spanning exactly a bad base factor from first to last base letter preserves a missed choice, since all extra letters can be marked in the initial padding.

At depth 60, padding `00010000` gives a graph with 2,023 arcs and a word of 10,376,293,541,461,622,783 positions. The two algorithms agree on a shortest miss of length 3,458,764,513,820,540,929 for the constructed marks. No expanded word is constructed in that check. The algorithms and complexity bounds are hand proofs, with finite tests of the AVL implementation.
