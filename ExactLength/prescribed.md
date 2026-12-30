# One membership vector from separate CDAWGs

30 December 2026 · [Index](prescribed.py) · [Selected EBF lengths](selected.py) · [Checks](prescribed_check.py) · [Lean lemmas](Prescribed.lean) · [Conditional lower bound](ebf_ov.md)

**31 December update.** [Alternating weights](separate.md#linear-working-space-by-alternating-weights) save a logarithm in the direct construction. The [rectangular reduction](rectangular.md) handles intermediate alphabet sizes.

## Result

Supply one padded CDAWG per document, each in either orientation, as in the [separate graph model](separate.md#conventions-and-ingredients). Choose any nonempty set of $p$ **positive** documents at build time. The other $r$ documents are **negative**. A word must qualify in all positives and in no negative. This is the membership problem of [Okabe et al.](https://arxiv.org/abs/2307.01967v2) for minimal absent words (MAWs). We also study the same predicate on extended bispecial factors (EBFs).

**Proposed theorem.** Write $E$ for the sum of input edge counts, $N$ for total padded length, and $B=2^{\lceil r/2\rceil}$. The following expected construction and space bounds index **both** problems.

| Resource | Bound |
| --- | --- |
| Preparation | $O(E\log(N+2)+EB)$ |
| Working words | $O(EB)$ |
| Retained words | $O(EB)$ |
| Count by kind and exact length, or by kind alone | $O(1)$ |
| Report $z$ answers | $O(1+z)$ time, $O(1)$ workspace |

There is **no factor depending on the number of positives** beyond reading and processing their graphs. In particular intersections of arbitrarily many sets need only linear retained space. Each document may use its own smaller orientation. Extra letters absent everywhere are represented by one range. The empty document is allowed. Report a singleton or two letters and a half-open middle interval in the first positive document.

Use the word RAM of [the earlier construction](separate.md), with addresses, a negative mask and a positive counter fitting in constantly many words, for example $r=O(\log(N+2))$. No packed positive vector is needed. Use static perfect hashing for the stated worst-case queries. The implementation uses standard Python dictionaries throughout. For EBFs alone a second bound below also handles arbitrarily many negatives. The [OV reduction](ebf_ov.md) limits possible uniform improvements for EBFs across all lengths.

## Local information

Number the positives first. Give all centers exact equality names by the [grammar and direct recompression construction](separate.md#1-identify-equal-centers-exactly), taking expected $O(E\log(N+2))$ time and $O(E)$ words for **all** documents together. This method never merges sorted lists pairwise. The total output expansion length is at most $EN$, independently of document count.

For a real non-singleton word $aXb$, a MAW bit means $aX$ and $Xb$ occur while $aXb$ does not. An EBF bit means $aXb$ occurs and $X$ has at least two distinct real extensions on each side. In either case $X$ is a local center, i.e. empty or a maximal repeat including terminal contexts. Ignore documents at centers they lack. Keep only the set $C$ of names that are centers in every positive, obtained by counting positive copies of each name.

Use the [local branching rows and single-continuation paths](collection.md#the-extension-table-without-spelling-its-rows) in each supplied orientation. Its natural columns are explicit. Each remaining row is on an inclusive path from a top to a bottom with a fixed row letter. Only the bottom can have a terminal continuation. At earlier vertices the continuation is the first step toward the bottom. For each letter these paths are pairwise disjoint within one document and avoid its branching rows. Reversed inputs interchange the two sides.

Compute EBF eligibility *locally* before joining. Count the natural columns and branching rows, and add the number of covering paths to the row count. The latter is a subtree sum with $+1$ at each bottom and $-1$ just above its top, if that parent exists. Count a row even if it ends at the terminal marker. Tag a center as eligible if both counts are at least two.

## Fill missing vertices for the path overlay

Build two trees on $C$, by nearest proper prefix and nearest proper suffix respectively. Both are restrictions of trees in the first positive graph. Its primary tree handles prefixes in the supplied orientation. Its suffix-link tree handles the other direction, since $S_v$ ends in the shortest label $aS_{\mathrm{link}(v)}$. Every proper suffix which is a center has length at most $|S_{\mathrm{link}(v)}|$ by the reaching-length interval at $v$. Thus the link is indeed the nearest such suffix and $a$ gives the next step. For each restricted tree edge retain the **first** original step. Use a dummy root above the empty center.

Project each local path to its surviving vertices in $C$. Discard it if none survive. Find endpoints by a depth-first traversal with a stack of surviving levels and binary search at the bottom. If the last surviving vertex precedes the original bottom, replace its continuation by the first step toward that bottom. The two endpoints determine an inclusive path in the corresponding common tree.

**Gap lemma.** This inclusive path is exact on the vertices that are centers of the given document. All intermediate common vertices that are local centers lie between the two endpoints by the same prefix order, so they were on the local path. At the other vertices we temporarily give the path a fictitious negative bit. Two paths for one document and letter cannot acquire an intersection by this filling operation. At a shared vertex the two tops are comparable and the lower top belongs to both paths. That top is a surviving local center, contradicting original disjointness. Positives never have holes.

This removes the partition by exact document subsets in the [all-mask algorithm](separate.md#2-restrict-the-trees-before-merging-paths). In particular one path yields at most one projection.

## Explicit sites and segments

Use [the letter-by-letter overlay](separate.md#3-overlay-one-letter-at-a-time) on each common tree. Mark projected endpoints, branching rows and natural columns of the opposite orientation. Close each letter's marks under lowest common ancestors, using adjacent preorder pairs. On the virtual tree propagate contributions upward from bottoms, stopping after processing tops. A bit coming up from a child uses the first step toward that child. At marks record row membership and present cells, including branching cells. On the open interior of a virtual edge all passing paths have one common direction and constant tag. A change or a side entrance would have created a mark. Represent each nonempty interior by its inclusive top $t$ and excluded lower anchor $v$. Keep a segment for queries only if all positives pass.

A tag stores the **number** of contributing positives and the **set** of contributing negatives. In the code one positive has weight $2^r$ and each negative has its own smaller power of two. Disjoint tags add, and a subtag can be removed by subtraction. This applies to propagation, explicit extensions and present cells since each individual contribution at any fixed site or cell is unique within its document. In particular the gap lemma prevents negative carries. A single positive may have several cells in one row, so count row membership separately from cells. There are $O(E)$ marks, segments and recorded cells. Sorting, LCAs and first steps cost $O(E\log(E+2))$ time.

At explicit sites strip negative bits of documents lacking that center, including from cell tags. Discard cells then having zero tag. Every real present cell recorded at a mark has both endpoints explicit, since its column in that document is natural. A useful pair always has at least one explicit endpoint for the same reason applied to any positive. If an endpoint is implicit, every positive must use that orientation.

## One vector, two predicates

Let $H,K$ partition the negative IDs as evenly as possible. For two sets of negative bits $A,D$ make the following copies.

* A row goes to $(A\cap H,V)$ for all $V\subseteq K\setminus A$.
* A column goes to $(U,D\cap K)$ for all $U\subseteq H\setminus D$.

There are at most $B$ copies each. Exactly one common bucket exists if $A\cap D=\varnothing$, and none otherwise, by [the split lemma](Contexts.lean).

### Both endpoints explicit

For EBFs inspect just the recorded present cells. Require all positive bits in both the cell and the eligibility tag and disjointness of their negative parts.

For MAWs retain only rows and columns containing every positive. Use the split on the two extension masks. In each common bucket store missing runs in the column list, cutting out all present cells. A present cell outside the common buckets still gives an answer if it has no positive occurrence and its negative occurrence set equals the nonempty intersection of the two negative extension sets. These exceptional answers are singletons in the table of batches. This case is necessary since occurrence in a negative document can prevent minimal absence there.

Sort column letters and present cells **before** replication. Appending copies in that order gives increasing gap endpoints within each bucket. A cut has a unique bucket. Thus this step needs expected $O(E\log(E+2)+EB)$ time without sorting $EB$ items.

### One implicit endpoint

Work in that endpoint's orientation. For a segment at $X$ let $A$ be its negative bits including any filled holes. Its continuation $c$ is the first step toward its anchor. Every positive contributes exactly the cell at $c$.

* **EBF.** Require positive eligibility at $X$. Test disjointness of $A$ and the negative eligibility set at $X$. The latter has no bits from holes. Emit only $c$.
* **MAW.** Use explicit columns with every positive, except $c$. Test disjointness of $A$ and the column's negative extension set. Again that set has no bits from holes. Every real row in this segment has just the forced continuation in each contributing document, so there is no exceptional cell at another letter.

The unknown continuation requires care. A filled negative bit can be absent at $X$, so a nonempty $A$ alone does **not** justify omitting the test for $c$. Copy each segment like a row. At each center and child issue EBF requests for that child's subtree, copying the eligibility mask like a column. For MAWs form shared ordered column lists by bucket at the center. In a bucket, isolate just those child subtrees whose first letter is on its list. In each isolated subtree skip that one letter. In every intervening run of child subtrees use the full list. Omit empty products. A child needs to be isolated in at most $B$ buckets, those receiving its own letter. Scan children in order, appending cuts to the corresponding lists. This also handles several children with the same first letter. Total requests are $O(EB)$.

### Process all requests by preorder

Each request at $X$ refers to a union of consecutive **whole child subtrees**, hence one preorder interval. In each bucket sort anchors by preorder by scanning the tree, with keys $\mathrm{depth}(t)$. A row qualifies exactly when the anchor lies in the interval and the key is at most $\mathrm{depth}(X)$. Count by adding one at the anchor and subtracting one at the inclusive top. The sum in the interval counts anchors inside with top outside, precisely the same condition because each top is an ancestor of its anchor. [Lean checks this for one child](Separate.lean), and the intervals are disjoint unions of children.

Snapshot the bucket's running sum and anchor list length at each request boundary. One sweep handles all events in $O(EB)$ work. Use [linear-space clipped range reporting](README.md) to enumerate passing rows. Each stored product is productive, so a skipped letter per row costs at most constant extra work per output. Transpose the answers for reverse rows. Record the missing singleton range and observed singleton answers separately. Group by length and kind with counts and a list of productive lengths. The resulting batches partition the answers by middle and endpoints and give the claimed bounds.

## Arbitrary negatives for a preselected set of EBF lengths

[Selected](selected.py) is a second algorithm. Specify $q$ lengths in advance, or take all lengths. Let $\sigma$ be the observed alphabet size. For **any** document count and target, expected preparation takes

$$O(E\log(N+2)+q+E\min(q,\sigma))$$

with $O(E+q+E\min(q,\sigma))$ working words. For all lengths omit the additive $q$ and use $\sigma$ in the last term. The retained index stores individual successful EBFs in $O(1+z_{\rm total})$ words, with the same query bounds for indexed lengths.

During local DFS keep the active ancestors of selected lengths. At each path bottom walk this stack backward down to the floor, inspecting only covered selected vertices and at most one failed test. Strictly increasing lengths give at most $q$ hits per path. Alternatively, distinct row letters give at most $\sigma$ hits per center. Branching rows and cells take $O(E)$ in total. Count local left and right extensions and emit only present cells of real bispecial centers. Use the common center names with endpoints as dictionary keys. Keep a positive count and delete any key appearing in a negative. This proves both estimates without packed vectors.

In particular one known length is easy even when indexing *every* length with fast queries faces [a conditional quadratic barrier](ebf_ov.md). No corresponding one-length shortcut is claimed for MAWs. See the [dated audit](../research/log/2026-12-30.md#1831-utc05--prescribed-vectors-and-a-compressed-ebf-barrier) for tests and priority. The proofs are handwritten apart from the cited lemmas and [the new local checks](Prescribed.lean).
