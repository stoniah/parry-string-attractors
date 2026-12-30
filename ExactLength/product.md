# A product bound for joining CDAWGs, tight even over a binary alphabet

30 December 2026 · [Lean lemmas](Product.lean) · [Executable checks](product_check.py) · [Earlier growing-alphabet example](join.md) · [Research log](../research/log/2026-12-30.md#1800-utc05--a-product-bound-and-a-binary-separation)

**31 December update.** [New product bounds](sharp.md) and [unequal sizes](scale.md) strengthen the estimates. The [literature review](../Audit2026/product-priority.md) explains how the weaker growing-alphabet separation for separate minima already follows from reversal asymmetry. The examples below control both directions.

## Result

Let $e(T)$ count edges of the compact minimal automaton of the nonempty suffixes of $T$ padded by **two distinct fresh boundary letters**. Write $s(T)=\min(e(T),e(T^R))$. The boundaries contribute to the graph size. They are outside the alphabet of the input.

**Theorem.** For two finite words $A,B$ and a fresh letter $\#$,

$$
s(A\#B)\le16 s(A)s(B),\qquad s(AB)\le80s(A)s(B)+4.
$$

The second estimate uses the [single-edit theorem of CPM 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol369-cpm2026/html/LIPIcs.CPM.2026.8/LIPIcs.CPM.2026.8.html). Both orders of growth are attained with binary $A,B$ of equal length and comparable separate sizes. In particular a plain binary concatenation can grow quadratically in the sum of the two graph sizes. The constants in the upper bounds are loose.

More generally, let $J$ join $d\ge1$ documents with pairwise distinct fresh separators. Put $e_i=e(T_i)$ and $s_i=s(T_i)$. Then

$$
e(J)\le\sum_i e_i+14\sum_{i<j}s_i s_j
\ \le\ 7\left(\sum_i s_i\right)^2 .
$$

Thus it is possible to measure the cross terms using the cheaper orientation of **each individual document**, even when their preferred orientations differ. The result bounds representation size. It does not construct the joint graph from the inputs.

## Facts about contexts

For a nonempty factor $X$ of $T$, write $L_T(X),R_T(X)$ for its predecessor and successor letters over all occurrences. Include the appropriate boundary. We give different documents distinct markers on the same side. A separator shared by two neighbors plays different roles on its two sides, which causes no identification within any one context set.

A maximal repeat has at least two letters on each side. Let $M_T$ be their number, excluding the empty word, and $\sigma_T$ the number of occurring letters. We use the [standard CDAWG description](../Transversals/compact.md). The root has degree $\sigma_T+2$. Each nonempty maximal repeat contributes its number of right extensions, and reversal exchanges the two degrees. In particular

$$
2M_T+\sigma_T+2\le s(T),\qquad
e(T)\le\sigma_T+2+(\sigma_T+1)M_T\le s(T)^2.
$$

A right-branching factor reaches a branching node. Factors reaching that node have the same occurrence ends, since their possible continuations to the unique end marker agree. They are ordered by suffix, with the longest label a maximal repeat. Conversely the longest left extension preserving all occurrence ends is unique and ends at this node. There are $M_T$ such classes for nonempty right-branching factors. Symmetrically, left-branching factors lie in $M_T$ start classes, ordered by prefix.

Two different words with the same ends cannot be prefix-comparable. A proper prefix of the longer word would occur with an end earlier than the first end of the longer word. Reversing gives the dual statement about starts. In particular an end class of one document and a start class of another intersect in at most one word. Indeed the start class is ordered by prefix and the end class admits no proper prefix pair. See `crossing` in [Lean](Product.lean).

### A bound in both orientations

Let $\mathcal F$ consist of pairwise suffix-incomparable, right-branching words of $T$. Then

$$
\sum_{X\in\mathcal F}|R_T(X)|\le 2s(T).
$$

For the forward bound, each end class occurs at most once, so the sum is at most $e(T)$. For the reverse bound, sort suffixes of the padded reversal. The intervals prefixed by $X^R$ are disjoint. The preceding letters in such an interval are exactly the original successors of $X$, up to renaming the boundary. Hence the interval has at least $|R_T(X)|-1$ adjacent changes of preceding letter.

For every change the common prefix of the two adjacent suffixes branches on both sides. Charge the change to the gap between the corresponding consecutive children of that maximal repeat in the suffix tree. No gap receives two charges, since the two suffixes are the last and first of the adjacent subtrees. There are at most $e(T^R)$ such gaps. This is the usual BWT-run argument applied to disjoint intervals. As each degree is at least two, summing the degrees costs at most twice the sum of the excesses.

## Maximal common factors under containment

Call a nonempty common word *left-unextendible* if no letter extends it on the left in both documents. Define right-unextendibility symmetrically. A word with both properties is maximal among common factors under substring containment. These are distinct words, irrespective of how many matching pairs of positions they have.

Write $a=M_A,\ b=M_B,\ c=|\operatorname{alph}(A)\cap\operatorname{alph}(B)|$. The number of maximal common factors is at most

$$
c(1+a+b+\min(a,b))\le 4s(A)s(B).
$$

**Proof.** Form a forest of the left-unextendible words. Remove the last letter to get the parent whenever the result is in the forest. Appending a common right letter preserves left-unextendibility, so the leaves are exactly the maximal common factors.

A one-letter root has at most $c$ choices. At a longer root $Xb$, there exists a common left extension $a'X$ of its parent word. At least one document lacks $a'Xb$. In that document the word is minimal absent, since both truncations occur. Hence $X$ is a local maximal repeat by the [two-context argument](Contexts.lean). This gives at most $c(a+b)$ further roots.

A branching vertex is right-branching in both documents. Left-unextendible words form a suffix antichain, since a proper suffix of another common word has a common left extension. Therefore each end class in either document supplies at most one branching vertex. There are at most $\min(a,b)$ of them and their degrees are at most $c$. The leaf count is the root count plus the sum of branching degrees minus one per branching vertex. This proves the estimate, also when the common alphabet is empty.

The same argument gives the additional bound $e(A)+e(B)+\min(e(A),e(B))$. Charge each root to its own outgoing letter at a source or a local maximal repeat. At branching vertices sum the common right degrees over distinct end classes in either document.

## Counting joint edges

First consider two documents. Charge the root and every right extension already at a local maximal repeat to their separate graphs, including each document's own terminal symbol. Only additional pairs $(X,\beta)$ need to be counted. Keep $a=M_A,b=M_B$ and write $s=s(A),t=s(B)$. Such an $X$ must occur in both documents. A repeat containing a fresh separator is impossible.

**A document that branches on the right.** Consider any still-unpaid edge whose letter occurs after $X$ in $A$, where $|R_A(X)|\ge2$. Then $X$ has just one predecessor in $A$, since otherwise the edge was already paid locally.

* If $X$ is left-unextendible, use the suffix-antichain estimate once for all such $X$ in $A$. This costs at most $2s$.
* Otherwise the common predecessor is the unique one in $A$. Since $X$ branches on the left in the join, $B$ has another predecessor. Group these $X$ by their start class in $B$. Each class is a suffix antichain by the observation about starts, so each costs at most $2s$ in $A$.

Including the symmetric charge gives at most $2s(1+b)+2t(1+a)\le4st$.

**Remaining letters.** Any remaining letter comes from a document with a singleton right set. If there were a common right letter, it would be that singleton. The other document would have to branch on the right to make $X$ a joint maximal repeat. The letter would already have been counted. Thus these $X$ are right-unextendible, and at most two letters per word remain.

If they also have no common left extension, the preceding forest bound applies. Otherwise one document branches on the left, because together the two documents have at least two predecessors. Right-unextendible words form a prefix antichain, so there is at most one per start class, giving at most $a+b$ further words. The total additional charge is at most $4st+2(4st+a+b)\le14st$.

**More than two documents.** Every nonlocal joint edge $(X,\beta)$ has a witness in a pair of documents. Consider the occurrences with successor $\beta$ and those with a different successor. Both groups are nonempty. If no pair across the groups had distinct predecessors, all predecessors would be equal. Choose a pair with distinct predecessors. They belong to different documents since the edge is nonlocal, and they make $X$ maximal in that pair. The pairwise charge thus covers every additional edge. The global root degree is at most the sum of local root degrees. This proves the first sum bound. For the second, apply $e_i\le s_i^2$ and expand the square.

For two documents choose the orientation realizing the smaller graph for the document with larger $s_i$. If $s\ge t$, the local terms cost at most $s+t^2\le2st$. This proves the bound for $A\#B$. Deleting the separator is a single edit in that same orientation, keeping the unique end marker. [Theorem 1 of the sensitivity paper](https://doi.org/10.4230/LIPIcs.CPM.2026.8) gives the bound $5e+4$ for the edited graph. The edit is applied to the already padded string, so the two fresh outer markers stay in place. This is the only external sensitivity estimate used.

## A binary family with exact counts

Fix $m\ge2$. Use the following two words, where the bar interchanges zero and one.

$$
A=\prod_{j=1}^m 0^m1^j,\qquad
B=\overline{A^R}=\prod_{j=m}^{1}0^j1^m
$$

The second product runs downwards. Each length is $(3m^2+m)/2$. The edge counts in either orientation are

| Word | Edges |
| --- | ---: |
| $A$ or $B$ | $7m-3$ |
| $AB$ | $4m^2+m+1$ |
| $A\#B$ | $4m^2+6m-6$ |

The essential lower bound is short. For $1\le i,j<m$, the word $0^i1^j$ occurs between two zeros in $A$, using the block ending in exactly $j$ ones. It occurs between two ones in $B$ by reverse complementation. Hence all $(m-1)^2$ words are distinct maximal repeats after joining, even with no separator. [Lean](Product.lean) checks `grid` and `distinct` for a binary gap including the empty gap. The fresh third letter is covered by the same internal witnesses by hand.

### Exhausting the maximal repeats

Count runs as maximal constant-letter intervals. The following table gives **total outgoing degrees** for each class. The ordinary and separated joins are invariant under reversal followed by interchange of the bits. The separated join fixes its middle marker under this operation.

| Class | $A$ | $AB$ | $A\#B$ |
| --- | ---: | ---: | ---: |
| Root with outer markers | $4$ | $4$ | $5$ |
| One run | $5(m-1)$ | $5(m-1)$ | $6(m-1)$ |
| Two runs, starting with zero | $2$ | $2(m-1)^2+4$ | $2m^2+1$ |
| Two runs, starting with one | $0$ | $2(m-1)^2$ | $2(m-1)^2$ |
| Three runs | $2(m-2)$ | $4(m-2)$ | $4(m-2)$ |
| Four runs | $0$ | $2$ | $0$ |

* **One run.** Exactly the lengths below $m$ branch on both sides for each bit. In $A$ and $AB$, the zeros have two successors and the ones have three including the end marker. In the separated join the ones also precede the separator. A full zero run is always followed by one, and a full one run is always preceded by zero.
* **Two runs in $A$.** Only $0^m1$ qualifies. A shorter initial zero part has a forced predecessor. The full zero part has two predecessors only when the first block participates. A final zero part always has a forced successor.
* **Two runs in the joins.** For $0^i1^j$ and $1^i0^j$ with both exponents below $m$, each side has two contexts. In the second orientation the transitions from one to zero are after the shorter one runs in $A$ and before the shorter zero runs in $B$. Neither exponent can reach $m$ in that orientation while retaining two contexts on each side. For $0^i1^j$ in $AB$, the extra cases on the rim are $0^m1$ and $01^m$. At $i=m$ a second predecessor requires the initial block, and at $j=m$ a second successor requires the final block. In $A\#B$ the separator supplies these alternatives for the whole rim. Only $01^m$ has three successors there, namely zero and the two terminal symbols of the documents.
* **Three runs.** For $1^i0^h1^j$ the middle run must have length $m$, since every shorter zero run occurs just once. The lengths flanking a full interior zero run are $(u,u+1)$ for $1\le u<m$ in $A$. The unseparated join adds $(m,m)$. For two left contexts the left threshold $i$ must be met exactly and exceeded, subject to the right threshold. For $j=m$ only one pair in $A$ qualifies, and in $AB$ both possible occurrences have successor zero. For $j<m$ the right side similarly requires equality and strict excess. Thus $j=i+1$ and $1\le i\le m-2$. In particular $(m,m)$ cannot create a new equality with strict excess on the right. In $A$ a full interior one run cannot repeat. In either join the reverse complement contributes the other $m-2$ words. All these degrees are two.
* **Four or more runs.** Two consecutive interior runs must both have length $m$ to repeat. The adjacent full pair $0^m1^m$ occurs twice, once in each document. The reverse pair occurs at most once. In the separated case the equal pairs cannot both be extended on each side by a bit. In $AB$ the two flanking length pairs are $(m-1,m)$ and $(m,m-1)$, giving exactly $1^{m-1}0^m1^m0^{m-1}$. Three consecutive interior runs cannot repeat, since they contain the reverse pair.

Summing gives the formulas. For the reverse of $A$ the left degrees give the same total. In the one-run class the two bit roles exchange their degrees, and the other classes have the same left totals. This also settles both directions of $B$.

## Evidence and scope

The arguments are by hand. [Product.lean](Product.lean) proves the end-class and crossing lemmas, left-unextendible uniqueness, the local forest-root argument and the binary grid of distinct maximal repeats for the plain join. The forest counts, BWT charging, global bounds and exact edge formulas have not been formalized. Run `sh check.sh` to include the Lean proofs or `python3 -B ExactLength/product_check.py --extended` for the larger experiments. The latter uses literal factor tables, suffix-automaton degree sums and independently minimized suffix tries.

The [previous construction](join.md) separated the sizes over a growing alphabet. The increasing-prefix example in [Relating Left and Right Extensions of Maximal Repeats](https://arxiv.org/pdf/2410.15958#page=2) concerns reversal. The run-length lower bounds in [Minimal Absent Words on Run-Length Encoded Strings, §4](https://arxiv.org/pdf/2202.13591#page=8) use related varying runs and count minimal absent words. Our upper bound concerns joining distinct texts, and the binary lower bound controls the two input graphs as well as the result. See the [priority search](../research/log/2026-12-30.md#1800-utc05--a-product-bound-and-a-binary-separation). No optimal leading constant or established priority is claimed.
