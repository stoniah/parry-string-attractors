# Four transversals witness the entire minimal basis

31 December 2026 · [Construction](four.py) · [Literal checks](../Audit2026/compact_check.py) · [Local Lean proofs](Joint.lean)

A transversal chooses one position of each distinct letter of a finite word $w$. A factor is **bad** if some transversal misses every occurrence. Let $B$ be the set of distinct nonempty bad factors having no shorter bad factor as a substring. All tests are in the whole text.

**Theorem.** There is a family of at most **four** transversals such that for each $t\in B$, one member misses every occurrence of $t$. Four is best possible even for globally shortest bad factors. Given the explicit text on integers in $[0,n)$ the family can be found deterministically in $O(n)$ time and space.

A family member may witness several factors. The theorem does not assert that every bad superstring will be missed or that this basis verifies supplied marks. The [compressed algorithm](compact.md) gives one witness for one shortest failure. The construction here uses explicit positions.

## Why four are necessary

In `01213230` all seven bigrams are distinct, and each letter occurs twice. Each bigram is individually missable. Consider `12`, `21`, `23` and `32`. The first pair together covers both copies of 1, the last pair both copies of 3, and any cross pair both copies of 2. A transversal can therefore miss at most one of these four. In zero-based letter order the rows $(0,1,2,4)$, $(0,1,2,6)$, $(0,1,5,4)$ and $(7,3,5,4)$ suffice for all seven.

Pairwise conflicts alone would miss some constraints. In `010203123` every pair from `01`, `02`, `03` can be missed by marking the remaining 0 and the final `123`. All three cover the entire 0 class. We will deliberately impose some extra conflicts.

## Where a letter can be an endpoint

We use the [basis classification and overlap lemma](basis.md#why-the-endpoints-suffice). Call a member of $B$ a target. Each has one of two forms.

* For $xUy$, $x\ne y$, every $x$ starts $xU$, every $y$ ends $Uy$ and every letter of $U$ is more frequent than both ends.
* For $x(Ux)^h$, every $x$ has $U$ on both sides, every letter of $U$ is more frequent than $x$, and every maximal chain of $x$ positions at step $|U|+1$ has at least $h$ vertices.

In both cases call $U$ the filler. An internal repeated $x$ in the second form is an endpoint **letter**. Two distinct targets can share only a boundary position of their occurrences, since neither can contain the other and overlap is at most one. At any position at most two distinct targets occur across it. If two do, one ends and the other begins there.

**Length restriction.** If $z$ is in the filler of a target of length $L$, any target having endpoint $z$ has length strictly below $L$.

Indeed take a copy of $z$ between the lower-frequency ends of the first gap $xUy$ or $xUx$. If a distinct-endpoint target of length at least $L$ starts in $z$, all occurrences of $z$ force at least $L-2$ higher-frequency letters to the right, impossible at the right boundary. Reflect for a target ending in $z$. For a diagonal target with step $b$ and $g$ gaps, the chain containing this $z$ has at least $g$ vertices. It and its margins of $b-1$ letters on either side cannot touch or cross a lower-frequency boundary. This requires at least
$$
(g-1)b+1+2(b-1)=gb+b-1\ge L+b-2
$$
positions strictly between the boundaries, where at most $L-2$ are available.

For a letter $z$ occurring in targets but never as an endpoint, select a **shortest target containing that letter**. Bind its mark to the initial $x$ mark at a fixed positive offset in the first $U$. This always selects $z$. Any target covering that mark while missing the $x$ mark would have to start strictly after the latter within this forced $U$. Its length is at least the selected length because it contains $z$. The length restriction applied to its starting letter rules this out. Letters absent from all targets may be marked anywhere.

It now suffices to select marks on endpoint letters. We handle separately those that also appear as fillers.


## Conflicts and simultaneous avoidance

Let $S(p)$ be the set of targets whose occurrences cover position $p$. At the positions of any letter the intersection of these sets is empty by badness. We add undirected edges between targets. For any proper coloring, at each endpoint letter and for each color we require a position avoiding every target of that color.

**Mixed letter.** If the letter occurs both as an endpoint and in a filler, take one position in such a filler. Its set is a singleton $\{u\}$ by overlap. At another position used as an actual endpoint, the one or two covering targets all have this endpoint letter. Join each to $u$. A color appearing on one side cannot appear on the other. Each incident target gets at most one edge here. The letter is more frequent than both endpoint letters of $u$.

**Other endpoint letter.** Let $S$ be the set at its first position.

* If a set $T$ at some position is disjoint from $S$, join all pairs across the two sets. Either side may be empty. This guarantees the required avoidance.
* Otherwise $S=\{a,b\}$ by empty intersection and size at most two. Some position avoiding $a$ has set $\{b\}$ or $\{b,c\}$ and one avoiding $b$ has $\{a\}$ or $\{a,d\}$, with $c,d$ outside $S$ when present. Add $ab$, and $ac,bd$ when present. Each color appearing in $S$ is absent at its corresponding alternative position. Other colors avoid the first position.

At each such letter the local graph has maximum degree two. Edges added at different letters may be parallel. At a mixed letter a target covering a filler position can collect edges even though neither endpoint equals that letter. Thus the global degree argument needs a further step.

## Why four colors suffice

Suppose a nonempty induced subgraph has minimum degree four, counting parallel edges. Call its targets retained.

1. If any mixed letter is an endpoint of a retained target, choose one of greatest frequency and a retained target incident to it. This target cannot receive an edge in the subgraph through one of its fillers. That edge would come from a mixed letter of strictly higher frequency which is also the endpoint of another retained target. So the target has at most one edge here and at most two at its other endpoint, a contradiction.
2. Now no edge among retained targets can arise at a mixed letter. Each retained target needs two different endpoint letters and two surviving edges locally at each. Choose the endpoint letter whose first occurrence is earliest among those involved. The first set $S$ there contains at most one retained target. An occurrence ending there would have an earlier sender, and two occurrences cannot start there by minimality.
3. In the disjoint case every target in $T$ now has at most one local edge to retained targets. None can be retained, so no local edges survive. In the other case the graph is a path with possible missing ends, or a triangle if $c=d$ is present. A nonempty subgraph of local minimum degree two requires the whole triangle, including both members of $S$. This too is impossible.

Peel vertices of degree at most three until empty and color in reverse order. For each used color choose an avoiding position at every endpoint letter, copy the remaining bound marks and assign any unused letters. The row for a color misses all occurrences of every target of that color.

For example, `0101212` has targets `10`, `012` and `21`. The letter 1 plays both roles. Rows $(0,3,6)$ and $(0,1,6)$ witness the two bigrams and the longer target respectively.

## Construction and checks

Use the [linear basis algorithm](basis.md#implementation-and-verification) with occurrences in increasing start order within each group. To form $S(p)$ skip already scanned overlap within each group, keeping the previous exclusive stop. The total number of distinct target-position incidences is at most $2n$. Read one representative per group to record an endpoint position per letter and a shortest containing filler with its offset wherever applicable. Their total length is also at most $2n$. Each letter's positions are scanned constantly many times. Add each local edge once, retain parallel edges across letters, and use adjacency lists and a degree queue. This costs linear time even for targets of high degree. Choosing at most four rows takes four more linear passes.

Run `python3 -B Audit2026/compact_check.py --extended`. The proof uses the hand classification and overlap lemma. Lean checks the margin arithmetic at the competing target's length, the backup-position implication transfer through an interval free of possible starts and the simultaneous construction given backups, proper separation and valid copying maps. The classification and graph argument remain informal. The [literature review](../Audit2026/co-four-prior.md) covers the globally shortest special case and prior coloring methods. Priority for the full extension remains provisional.
