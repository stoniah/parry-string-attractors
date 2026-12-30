# How many attractors of alphabet size can a word have?

30 December 2026 · [Direct check](extrema.py) · [Sturmian minimum](minimum.md) · [Counting maximizers](../Transversals/maximizers.md) · [Partner graphs for Sturmian factors](partners.md)

Let $M_k(n)$ be the largest number of size-$k$ string attractors among length-$n$ words using exactly $k\ge2$ distinct letters. Each such attractor is minimum because every letter needs its own mark. Words whose minimum exceeds $k$ contribute zero.

**Proposition.** For $m\ge1$,

$$
M_k(km+k-1)=m(m+1)^{k-1},\qquad
M_k(km)=
\begin{cases}
1&m=1,\\
m^k-m^{k-2}&m\ge2.
\end{cases}
$$

The prefix of the periodic repetition of a permutation of the alphabet attains both bounds. This covers all binary lengths. Among nonunary binary words of length $n\ge5$ the only maximizers are the two alternating words. Since they are balanced, the same maximum and maximizers apply to finite Sturmian factors containing both letters.

## Upper bounds

If the multiplicities are $n_i$, at most $\prod_i n_i$ choices exist. Balancing two entries differing by at least two strictly increases this product. This proves the first upper bound, as well as the case $n=k$. For $n=km$ with unequal multiplicities the last step before complete balance starts with two entries $m-1,m+1$ and the rest $m$. Its product already gives the second bound.

Suppose all multiplicities equal $m\ge2$. Some adjacent distinct letters $xy$ occur at most $m-1$ times. Indeed, if the final letter occurs before a different letter, take that transition. Otherwise all its occurrences form a terminal run and the transition entering that run occurs once. For this $xy$, some occurrence of $x$ and some occurrence of $y$ are outside every copy of $xy$. Marking those two positions misses the test regardless of the remaining $k-2$ choices. This loses at least $m^{k-2}$ tuples.

## Construction

Write $P$ for a permutation of the alphabet. In $P^m$ the only restriction on the marks is to hit an occurrence of the adjacent pair from the last letter of one block to the first of the next. Precisely $m^{k-2}$ choices fail when $m\ge2$. They use the last copy of the last letter and the first copy of the first letter. In $P^m$ followed by the first $k-1$ letters of $P$, every choice hits such a boundary since every copy of the last letter is followed by the first.

In $P^m$ any pattern contained in one block can use the copy of the block containing a mark of any letter of the pattern. A pattern crossing $h$ boundaries can be placed at every group of $h$ consecutive boundaries by block-periodicity. Every boundary belongs to at least one such group, so choose a group including the hit boundary.

In the longer construction, a pattern avoiding the last letter lies within the first $k-1$ letters of a block and thus fits in any block including the partial one. Use the block containing the mark of one of its letters. For a pattern containing the last letter, focus on that letter. The number of times it occurs in the pattern is some $s\ge1$. There are at most $k-1$ letters before its first appearance and at most $k-1$ after its last. Thus **every** consecutive group of $s$ copies of this letter supplies an occurrence, even at the last full block. Choose a group containing its mark. This proves both formulas.

## Binary equality

For two letters, a transition occurring $c$ times misses exactly $(n_0-c)(n_1-c)$ pairs, since each occurrence uses a different zero and one. Both transitions must occur whenever every pair works and the smaller multiplicity is at least two, as a missing direction would put each letter in a single run with a unique transition in the other direction.

At odd length $2m+1\ge5$ equality requires counts $m,m+1$ and all pairs. Both transition counts must be $m$, proving alternation. At even length $2m\ge6$ unequal counts could tie only with $m-1,m+1$ and all pairs. Both transition counts would be $m-1$. The more frequent letter must occupy both ends, with $m$ runs, exactly one of length two. Marking a singleton run misses the doubled letter.

For equal counts one can lose at most one pair, so each transition must occur at least $m-1$ times. A missing transition would make the other occur just once, losing more than one pair. If the word fails to alternate, both counts must equal $m-1$, leaving exactly one equal adjacency. The doubled letter then has $m-2$ occurrences outside its unique double, losing at least $m(m-2)>1$ pairs. This proves uniqueness up to exchange of letters.

[Enumeration](extrema.py) checks 38,911 words up to letter renaming on the stated residues, through length 15 for two letters, 9 for three and 8 for four. It uses the definition directly. The [subsequent general theorem](../Transversals/README.md) resolves every residue and classifies all maximizers. See the [literature record](../research/log/2026-12-30.md) for scope and priority.
