# Symmetric differences from separately compressed strings

30 December 2026 · [Index](separate.py) · [Equality engine](names.py) · [Checks](separate_check.py) · [Lean lemmas](Separate.lean)

**Proposed theorem.** Fix $d\ge 1$. For each of $d$ strings supply just its own padded CDAWG in **either** orientation. Let $E$ be the sum of their edge counts and $N$ their total padded text length. In expected $O_d(E\log(N+2))$ time and $O_d(E)$ working words we can construct an index of $O_d(E)$ words for both minimal absent words (MAWs) and extended bispecial factors (EBFs).

Choose either kind, any **nonempty exact membership mask**, and one length or all lengths. Count in constant time or report $z$ distinct words in $O(1+z)$ worst-case total time with constant query workspace. A mask gives the documents where the word qualifies. In particular two queries for masks 1 and 2 give the symmetric difference for two documents. The number of documents is fixed throughout. Constants may grow exponentially in $d$.

Thus one can pay the sum of the **individually smaller** edge counts, even when the preferred orientations disagree. This strengthens the [joint graph approach](collection.md) in a regime where [the joint graph can be quadratically larger](product.md). The joint method still has faster construction when the joint graph is small and available.

**Follow-up.** For one prescribed membership vector, [filling gaps on common trees](prescribed.md) eliminates the exponential dependence on positives. A [conditional lower bound](ebf_ov.md) concerns EBFs with many negatives.

## Conventions and ingredients

Each input is the compact minimal automaton of the nonempty suffixes of a word padded on both sides by distinct fresh symbols. Reverse the real word before padding when requested. Supply a valid DAG in topological order, with just target, first letter and length per edge. Each local observed alphabet maps injectively into the common observed alphabet. Codes are dense, with the two markers last locally. An optional interval of extra letters is absent everywhere. Empty and repeated documents are allowed.

Return a letter for a singleton, otherwise $(a,i,l,r,b)$ spelling $aT_i[l:r]b$ in the original coordinates with a half-open interval. Only the middle needs a witness, which can be in any document. Writing every character costs extra. Use a word RAM with indices, lengths, letter codes and masks in one word and polynomial counts in constantly many words. Use exact dictionaries with expected constant construction cost per entry and [static perfect hashing](https://doi.org/10.1145/828.1884) for worst-case queries. The Python implementation uses the alternating recompression below and ordinary dictionaries, with no worst-case lookup claim. The [31 December audit](../Audit2026/separate.md) distinguishes this improvement from the frozen version.

A MAW is absent with every proper factor present. An EBF is a present $aXb$ with $X$ admitting at least two distinct real extensions on each side. In either case $X$ is a **center** in that document, i.e. empty or a maximal repeat with boundaries counted. Indeed for a MAW the occurrence of $aX$ cannot continue with $b$ and the occurrence of $Xb$ cannot have predecessor $a$. Therefore **ignore a document at a center it does not have**, even if it contains that substring.

Use [suffix-link recovery](../Transversals/containment.md) and the [single-document specialization of the row construction](collection.md#occurrences-and-colors). Here is the interface used below.

* At an internal node $v$ the labels reaching it are successive suffixes of the longest $S_v$, one per length from $D_v$ down to $m_v$. The shortest is $aS_{q(v)}$ for suffix link $q$. Longest labels give the nonempty centers. Include the source for the empty center. Primary edges give the tree of nearest proper center prefixes. A longest path from $v$ to the sink gives a witness ending that many characters before the padded end. Remove the initial marker from coordinates and reflect for reverse inputs.
* In the supplied orientation, right extensions (columns) are explicit. Each left extension (row letter) with multiple continuations including boundaries comes from one shortest label $aS_{q(v)}$, at center $S_{q(v)}$. Its real cells are the outgoing real initials at $v$.
* Every other row has a single continuation. These rows come in $O(e)$ inclusive downward paths in the primary tree of a graph of $e$ edges. Each path fixes its row letter. At its bottom store its continuation, possibly a terminal marker. Elsewhere the continuation is the first letter toward the bottom. For each row letter these paths are disjoint within a document and avoid its explicit rows. This follows by assigning the locus of $aX$ strictly inside an edge to that edge with the shortest incoming label at its source, as proved in [the path calculation](collection.md#the-extension-table-without-spelling-its-rows). We retain terminal bottoms until the overlay.
* For a reversed input transpose rows and columns when interpreting original coordinates. Its natural columns now denote original left extensions. All real extensions are relative to the document in question.

## 1. Identify equal centers exactly

An incoming edge of length $t$ from $u$ contributes the block of lengths $[m_u+t,D_u+t]$ at $v$. These intervals partition $[m_v,D_v]$. In descending order of length list the **first** letters of all reaching labels. This spells the prefix $G_v$ of $S_v$ of length $D_v-m_v+1$. The contribution of a block is simply $G_u$, or the edge initial if $u$ is the source. Thus we get a straight-line grammar in topological order using one reference or letter per incoming edge. Now form $S_v=G_v S_{q(v)}$ in increasing $D_v$ order. Reverse each right-hand side for a reversed document, and translate terminals to the common alphabet. The total grammar size is $O(E)$. Give the empty center a separate identifier.

### Alternative construction with a compressed LCE index

This earlier route uses more temporary space than the direct construction below. A comparison sort using a logarithmic-time longest common extension (LCE) oracle would have two logarithms. We can instead **merge already sorted local lists**.

* In a forward input traverse the primary tree in preorder with children in increasing order of the first letter. This is lexicographic order of the centers.
* In a reversed input use the suffix-link tree. Since $S_v$ ends in $P_v=aS_{q(v)}$, in original coordinates the center of $v$ begins with the center of $q(v)$ followed by $a$. Siblings have distinct such letters, since otherwise the same shortest word would reach two different nodes. Preorder with children ordered by $a$ is therefore lexicographic here too. This argument needs no explicit reversed edge labels.

Translate letters before sorting child lists, in $O(E\log(E+2))$ time. Concatenate all nonempty center outputs of the grammar into one string, recording their offsets. Remove aliases and binarize, with $O(E)$ grammar size and expanded length $U=O(EN)$. Trivial empty cases need no index. **Normalization added 31 December.** Sort and rank only the terminals occurring in the surviving grammar, preserving alphabet order. Discard unreachable rules and intern identical terminal or ordered binary right-hand sides bottom-up after alias elimination. This ensures an injective production mapping and an alphabet bounded by the concatenation length even when a large original alphabet supplies only one center. Sorting takes $O(E\log(E+2))$ time and linear space. If $U$ is at most twice the resulting grammar size, expand explicitly and use a suffix array, LCP and range minima within these same bounds. Otherwise the logarithms below are positive. Use [Tomohiro I, Theorem 2](https://arxiv.org/pdf/1611.05359#page=2) for $O(E\log(N+2))$ construction time and working words. Here $\log(U+2)=O(\log(N+2))$ and the greedy LZ parse size is $O(E)$, since expanding just the first occurrence of each grammar variable and copying later uses gives a valid leftward parse of that size. Assume words can address positions in this polynomial-length concatenation. An LCE capped at the shorter center length, and if needed extraction of the next two distinguishing letters, compares two centers in $O(\log(N+2))$ time. No separator is needed. Merge the $d$ lists in $O_d(E)$ comparisons, giving equal names to tied outputs. This proves the comparison variant with $O_d(E\log(N+2))$ working words. The executable variant below avoids the external LCE data structure.

### Direct implementation by recompression

We detail the equality step to specify a construction cost without a string oracle. Use [Jeż's recompression](https://arxiv.org/pdf/1111.3244), with one unreferenced wrapper per nonempty output. All outputs participate in each substitution simultaneously. A symbol always gets the same name for the same key within a substitution. Here is one phase of the algorithm.

1. Replace each maximal run by the name of its symbol and length. To expose crossing runs, process inner rules in dependency order. Pop their entire first and last runs, once for a single run, placing these raw counted runs around each use of the remaining rule. Omit empty remainders. Merge neighboring equal explicit runs before popping. A surviving reference is separated from its popped neighbors by changes of symbol, so the replacements in rule interiors and wrappers implement maximal runs of the expansions exactly.
2. Count adjacent directed pairs in all expanded wrappers. Propagate use counts down the grammar, then use first and last symbols to charge each adjacency between consecutive right-hand-side items with that rule's multiplicity. There are no loops after run compression. Greedily assign symbols to two sides, maximizing crossing weight to already assigned vertices at each step. Each edge is considered at its later endpoint, so at least half the total weight crosses. Choose the heavier direction $L$ to $R$, retaining at least one quarter of all adjacencies.
3. Replace all such directed pairs by fresh names. They cannot overlap. Pop the first symbol if in $R$ and the last if in $L$, again bottom-up at inner rules. These symbols are available explicitly whenever required by induction on the rules. Where a symbol was popped, it blocks a selected pair crossing into the remaining rule at that end. Where none was popped, the exposed rule boundary already excludes such a pair. This leaves the selected pairs explicit.

Both substitutions are reversible as maps on words and depend only on expanded strings and global choices. Equal outputs stay equal and different outputs cannot merge. The sum of wrapper lengths minus the number of wrappers decreases by at least one quarter per expansion-weighted phase. It starts at most $O(EN)$, with $E=O(N)$, giving $O(\log(N+2))$ rounds. Return the single remaining symbol of each wrapper. No probabilistic string comparisons are used.

### Linear working space by alternating weights

The original analysis allowed $O(E)$ new explicit symbols per phase, leading to an extra logarithm in both direct construction time and working space. The following revision uses the known two-weight method of [Jeż, §6.1, Lemmas 19–20](https://arxiv.org/pdf/1111.3244v4#page=22) and [Tomohiro I, §4.2](https://arxiv.org/pdf/1611.05359v2#page=10). We apply it to a shared grammar with many output wrappers. Only final equality names are needed.

After each expansion-weighted phase that has not finished, run-compress again. This time choose a directed cut using only pairs of **adjacent explicit letters on right-hand sides**, each written occurrence counted once. Apply the same popping and pair substitution globally. If there are no such pairs skip this cut. Only exhaustion of the expanded adjacencies in the first phase terminates the algorithm. The second phase cannot increase any expanded output length.

Let $V$ count rules including wrappers and $R$ initial references. References never multiply. A run or pair exposure adds at most $2R$ explicit symbols. If a round starts with $A$ literal items, the second cut sees $T\le A+6R$ after three exposures. The literal items lie in at most $R+V$ contiguous stretches, so there are at least $T-R-V$ literal adjacencies. They have unequal neighbors after run compression. At least one quarter are selected. No selected explicit pair can be lost when popping, since the first symbol lies on the left of the cut and cannot pop from the front, and the second cannot pop from the back. After the last exposure and substitution,

$$
A'\le T+2R-(T-R-V)/4\le 3A/4+(27R+V)/4.
$$

This also covers a skipped second cut. Thus all intermediate sizes are $O(E)$. Discard each phase's dictionaries when done and restart dense symbol numbering at run compression. Frequencies are bounded by the total expansion length up to a constant factor. The [implementation](names.py) takes $O(E\log(N+2))$ expected word operations and $O(E)$ working words under the dictionary model, for **any number of documents**. No saved dictionary of historical symbols or LCE index is required.

## 2. Restrict the trees before merging paths

For each common name $X$ compute the set $H(X)$ of documents in which it is a center. This set may differ from both its occurrence mask and the output mask. Work separately for each orientation.

For any fixed $H$ with a participating document in this orientation, the restriction of its primary tree to names with $H(X)=H$ is the **same forest** for every such participant. Indeed all have exactly those selected names, ordered by prefix in the supplied orientation. Each parent is the nearest selected proper prefix. On an edge keep the first letter from parent toward child. Several children may now have the same letter. Join the forest roots to a dummy root. Names without a participant on this side are isolated under the dummy root.

Project each path in a document to each nonempty subsequence of vertices with the same $H$. This is a path in that restricted forest. At its last vertex inherit the original continuation if it is the old bottom, otherwise take the first step to the old bottom. All earlier steps still give the correct continuation by the prefix order. A depth-first traversal of the local tree keeps a stack of active levels per $H$ and a stack of the original path from the root. At an old bottom use the last selected level and binary search for the first level at or below the old top in the tree. This also supplies all parent and first-step data. The cost is $O_d(E\log(E+2))$, including at most $2^d$ projections per path.

## 3. Overlay one letter at a time

Call the left side in original coordinates side 0, the right side side 1. On each side, for each letter $a$, mark the following vertices.

* Mark all explicit branching rows of that orientation **and all natural columns from the opposite orientation** with letter $a$.
* Mark the two ends of each projected path for $a$. Add the dummy root and close the marks under lowest common ancestors.

The second kind of explicit extension in the first step is essential. For example, a row hidden inside a forward path might also be an original left extension in a reverse input. Marking it ensures all such mixed rows will be processed explicitly.

There are $O_d(E)$ marks in total. For one letter add LCAs of consecutive marks in preorder. Any required branching ancestor occurs between the last mark of one child subtree and the first of the next occupied subtree. Sort again and link marked vertices to their nearest marked ancestors with a stack. Use Euler-tour range minima for LCAs and binary search on child preorder intervals for first steps.

Process these small trees from children to parents. At a bottom start that document's bit with its stored continuation. A child passing a bit up contributes the first step toward that child. At a mark record all participating row bits and real cells, then stop the bits whose paths start at this top. No bit can arrive twice, by disjointness for a letter within a document. Combine all records in original coordinates, including the branching cells already known. A terminal marker contributes a row and no real cell.

On the **open interior** of an edge from marked $p$ to marked $v$, the set $M$ of passing bits is constant. A path cannot start or stop there. A path joining from a side branch there would make its junction the LCA of its bottom and $v$, also marked. All passing documents therefore continue with the same real letter at any given interior vertex, namely the first step toward $v$. No other document can contribute this extension there, by the explicit marks. For nonempty interiors with nonempty $M$ store the row letter, $M$, inclusive top $t$ (first child below $p$) and excluded anchor $v$.

## 4. Count paths without expanding them

For each side and mask sort the records by preorder of $v$ with key $\mathrm{depth}(t)$. At a center $X$ and child $y$ use the contiguous interval of anchors in the subtree of $y$, restricted to keys at most $\mathrm{depth}(X)$. This gives exactly the rows in this group at $X$, all with the continuation $c$ of the step to $y$. For counts add one at $v$ and subtract one at $t$ per record. The sum over the subtree of $y$ counts anchors inside with top outside, precisely the same condition. Precompute counts and interval bounds and keep only productive groups. Use [the clipped Cartesian-tree traversal](README.md) to enumerate each group in constant workspace and time linear in one plus the number returned. There are only $O_d(E)$ child and mask combinations.

## 5. Build the actual answer lists

Let $L_a,R_b$ be extension masks restricted to center documents at $X$, and $F_{ab}$ the present-cell mask there. Let $B$ be the mask with at least two distinct real extensions on each side. Compute this per side by accumulating bits seen once and twice, including group counts capped at two. The desired masks are

$$\mathrm{MAW}(aXb)=(L_a\cap R_b)\setminus F_{ab},\qquad
\mathrm{EBF}(aXb)=F_{ab}\cap B.$$

Every useful pair has at least one explicit endpoint. A bit in the intersection has either a forward document with explicit natural right extension or a reversed document with explicit natural left extension.

**Both explicit.** All nonempty present cells here have been recorded. Emit each individually under its two formulas, skipping zero masks. For each distinct row mask $L$ partition the explicit columns by nonzero $L\cap R_b$ and sort each list. In each row cut those lists at the ranks of its recorded cells. Store the nonempty gaps as MAW intervals with the corresponding intersection mask. This costs at most one interval per cut plus one per row per list. The lists are shared by all rows with mask $L$.

**One implicit.** In that side's coordinates use a group of rows with mask $M$ and continuation $c$. All these documents supply explicit column $c$ and no other present cell for any row in the group. Report the product with $c$ as EBFs under $M\cap B$. For MAWs use the shared column lists by $M\cap R_b$, skipping $c$ in the list for $M$. The transpose gives the other orientation. Discard empty products before indexing. A skipped item per row costs at most one extra step per productive row. No pair can be generated by both orientations.

Finally include missing singletons from the complement of the observed letter masks at the empty center, plus the optional extra range. Bucket the nonempty batches by kind, mask and length and store count sums also for unrestricted length. Every word has unique outer letters and middle, and the batches partition the qualifying pairs. The index size is $O_d(E)$ after discarding construction scratch. Sorting, per-mask scans and building the range structures fit within the claimed preparation budget. Looking up one bucket and traversing just productive batches proves the query bounds.

## Evidence and scope

Run `python3 -B ExactLength/separate_check.py --extended` from the repository root. See the [dated audit](../research/log/2026-12-30.md#1815-utc05--separate-graph-indexes) for counts and literature coverage. [Lean](Separate.lean) checks path ordering, subtree differences with multiplicity, the explicit endpoint implication and the forced-cell formulas. The graph, recompression, overlay and complexity arguments are hand proofs.

This targets the [second question in §6 of Inenaga et al.](https://arxiv.org/pdf/2402.18090#page=11) for fixed document count, with optional exact length. [Okabe et al.](https://arxiv.org/abs/2307.01967v2) study document membership with explicit input. See the [comparison and pre-existing hardness result](masks.md) for variable document count. Recompression and single-text CDAWG grammars are prior techniques. The candidate contribution is the separate-input bound via center identification, restriction to common forests and the two orientations of the path overlay. The [SPIRE 2026 abstract of Oliveira and Meidanis](https://doi.org/10.1007/978-3-032-42866-0_18) gives linear query-text time for occurrences of one text’s MAWs in another. Exact membership here also allows a word to be absent but nonminimal in a document outside the mask. Only the abstract was checked. Priority remains open.
