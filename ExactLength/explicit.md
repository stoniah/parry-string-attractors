# Generalized minimal absent words with arbitrarily many positive documents

30 December 2026 · [Index](explicit.py) · [Independent checks](explicit_check.py) · [Lean core](Contexts.lean) · [Compressed-input version](collection.md)

[Okabe et al., Problem 1 and §7](https://arxiv.org/pdf/2307.01967#page=12) ask for an output-sensitive algorithm on a collection of strings with a prescribed membership vector, including when there are more than logarithmically many strings. The [known conditional barrier](masks.md) concerns unrestricted vectors. Here is a positive result for a range of vectors that includes the intersection of **all** the MAW sets with no restriction on the number of documents. It also gives an adaptive algorithm for general vectors.

**31 December update.** [The revised theorem](stars.md) gives deterministic $O(N+(m+1)1.2^r)$ time and space using Ye's partition theorem. The implementation uses $O(N+(m+1)3^{r/4})$ and a stronger local bound via vertex covers. It also repairs an overflow when counting a very large interval of missing symbols. The proof below preserves the earlier split algorithm for comparison, including its original selection criterion. The local tables and length queries still apply.

**Attribution.** [SPIRE 2018, Theorems 3, 6 and 10](https://kclpure.kcl.ac.uk/portal/files/99484331/extended_special_factors.pdf#page=5) already provides the principal single-text ingredients and a two-text intersection formula. Treat the all-positive and EBF cases as direct extensions. See the [referee report](../Audit2026/explicit.md).

## Original result

Let $P$ be the nonempty set of positive documents, $p=|P|$, and $r$ the number of other documents. A word qualifies if it is a minimal absent word (MAW) in every positive and is **not a MAW** in any negative. In particular a negative document may lack the word nonminimally. Put $N=\sum_i(1+|T_i|)$ and $m=\min_{i\in P}|T_i|$. Empty and identical documents are allowed. Specify $P$ at construction.

**Theorem.** For explicit input, deterministic preprocessing time and space in words are

$$O\!\left(N+(m+1)2^{\lceil r/2\rceil}\right).$$

A second bound on the same algorithm is $O(N+D)$, where $D$ counts only negative MAWs of length at least two whose one-letter truncations occur in every positive and whose middle is a maximal repeat in every positive, with the empty middle included. Count each rejecting document separately. The local bound below can be smaller than either global estimate.

Count answers in constant time, or report the $z$ answers in $O(1+z)$ time and $O(1)$ query workspace. Either query can restrict to an exact length. A result is one letter or two letters and a middle interval of a shortest positive document. Printing every symbol takes additional time.

**Linear regime.** Since $p(m+1)\le N$, construction takes $O(N)$ whenever $r\le 2\log_2 p+O(1)$. In particular this removes the document-bit-vector factor for any fixed number of negatives even if $p$ grows faster than $\log N$. One can replace $r$ here by the largest number of relevant negatives at a single center, defined below.

**EBF variant.** For extended bispecial factors (EBFs), the same query bounds hold with $O(N)$ preprocessing and space for **every** prescribed membership vector with a positive bit.

Use a word RAM with polynomial integer alphabet, addresses and positions fitting a word and constant-word arithmetic on polynomial counts. Alphabet compression by radix sorting takes linear time for fixed polynomial degree. The code expects observed symbols numbered densely from zero. It can also name an interval of extra letters missing from all documents. For an original universe of consecutive integers keep an inverse map for the observed codes and the nonempty gaps in sorted observed order, at most one more gap than observed codes. Charge for reading any separately supplied alphabet. The exponential expression is an upper bound. The algorithm never constructs a mask as long as an arbitrarily large document list.

## Local tables of total linear size

For a single document and a middle word $X$, let $L$ contain the real letters $a$ with $aX$ present, and $R$ the letters $b$ with $Xb$ present. Let $F$ list the distinct pairs with $aXb$ present. A MAW with this middle is exactly an element of

$$(L\times R)\setminus F.$$

The occurrence witnessing $aX$ cannot have successor $b$, and the one witnessing $Xb$ cannot have predecessor $a$. Therefore $X$ branches on both sides when we include the two document ends as contexts. Retain one table per such **local** center and always retain the empty center. An omitted table contributes no MAW and no EBF, even if its middle occurs many times. This is the step that allows a sparse representation across documents.

Here are construction details for each document, using its suffix tree terminated by a fresh letter. Include the suffix consisting of just that letter. An internal node represents a right-branching $X$. Its children give the successor letters. At every vertex keep the distinct predecessor letters of its suffixes, including a special left boundary. For a leaf the list has one entry. Compute each internal list as the union of child lists, deduplicating by a timestamp array. While visiting the child with initial $b$, each letter $a$ on its list gives the pair $(a,b)$. Keep only real letters in $L,R,F$. Branching on the left is tested **before** removing the boundary. The root handles the start and end gaps, including the empty document.

The total list lengths are linear. Vertices with just one predecessor cost one each. For any internal vertex with at least two predecessors, the reversed label is an explicit node of the terminated reversed document's suffix tree. Its outgoing degree is the list length, counting the boundary via the reverse terminator. Different vertices charge different reversed nodes. Each list is scanned once by its parent. This also bounds the total number of recorded pairs, independently of alphabet size. There is no need to build the reverse tree.

## Joining equal middles deterministically

Use one suffix array of the concatenation with a different end marker for each document. The common prefix of different suffixes never contains a marker. Filter the global order by document in a scan to get all local suffix orders. For two consecutive local suffixes use the minimum global adjacent LCP between their ranks to recover the local LCP.

To give centers canonical IDs, scan the global LCP array with a stack of increasing depths, rooted at zero. Pop larger depths before processing a new value and push a fresh ID only for a strict increase. Record the top ID for each position. Equal minima in one interval have the same ID because no smaller entry intervenes. At positive depth, two entries in different such components represent different prefixes because their suffixes are separated by a smaller LCP. Thus the ID of any minimum in the range gives the common global node for a local branching prefix. This works even if other documents introduce extra branching depths between local nodes.

Rebuild each local tree from its adjacent LCPs, keeping the rightmost path. Pop above the new LCP depth, inserting a node at that depth above the previous last child if needed, then append the new leaf. Each node enters and leaves the path at most once. Our [DC3 implementation](../Transversals/basis.py) follows [Kärkkäinen and Sanders](https://www.cs.cmu.edu/~guyb/paralg/papers/KarkkainenSanders03.pdf), followed by a Kasai scan and [linear-preparation range minima](index.py). All documents share the alphabet scratch space. At no point do we initialize a full alphabet array for each document.

## Positive candidates and negative vetoes

Process one global center $X$ at a time. If any positive document lacks its table, discard the center. Otherwise form

$$I=\bigcap_{i\in P}L_i,\qquad J=\bigcap_{i\in P}R_i.$$

Use letter occurrence counters, resetting only touched entries. Restrict every table to $I\times J$. A candidate pair must avoid all positive $F_i$. For a negative document let $A_i=L_i\cap I$, $B_i=R_i\cap J$ and $G_i=F_i\cap(I\times J)$. It vetoes exactly the pairs in $(A_i\times B_i)\setminus G_i$. Ignore any negative with an empty veto set, detected by the product of the two sizes and $|G_i|$.

Let $q=q_X$ count the remaining negatives. Set $\ell=|I|$, $s=|J|$ and

$$D_X=\sum_i (|A_i||B_i|-|G_i|).$$

Then $\sum_X D_X=D$. We choose the cheaper of two methods **separately at each center**. Beyond linear table work the total cost is

$$O\!\left(\sum_X\min\left\{D_X,\ \min_{0\le u\le q_X}(\ell\,2^{q_X-u}+s\,2^u)\right\}\right).$$

For the global bound, use a balanced split and charge the sum of $\ell+s$ to the corresponding tables of a shortest positive document. That sum is $O(m+1)$. There are at most $O(N)$ table entries over all documents and $\sum_X q_X=O(N)$.

### Direct veto enumeration

Use one row per $a\in I$ and the whole right list $J$. Block a pair once for every positive occurrence table containing it. For each relevant negative add one to all pairs of $A_i\times B_i$ and subtract one on $G_i$. Each net contribution is zero or one. Visiting the products takes only $D_X+\sum_i |G_i|$ iterations. Keep the gaps between distinct pairs with positive final scores. A dense product almost filled by $G_i$ is therefore affordable even when there are many negative documents.

### Split negative documents into two parts

For row $a$ let $A$ be the set of relevant negative IDs with $a\in A_i$. For column $b$ use $B$ defined by $b\in B_i$. Split the $q$ IDs into $H,K$ with $|H|=u$. The following copies implement disjointness.

* Copy the row to every bucket $(A\cap H,V)$ where $V\subseteq K\setminus A$.
* Copy the column to every bucket $(U,B\cap K)$ where $U\subseteq H\setminus B$.

They share a bucket exactly when $A\cap B=\varnothing$, and then share only $(A\cap H,B\cap K)$. Every pair in this product passes all negative tests. Block positive occurrences in its unique bucket.

If $A\cap B$ is nonempty, no bucket contains the pair. It can still qualify if it occurs in **all** those negatives and no positive. Inspect just the cells occurring in some restricted table. Group by pair and accumulate a flag for positive occurrence and the union of negative occurrence bits. Emit a single exceptional answer when the flag is clear and the union equals the nonempty intersection. No unobserved cell with a nonempty intersection can pass. In particular treating every negative co-occurrence of the truncations as a veto without checking $G_i$ would lose answers.

The split is used only if its copy bound is strictly below $D_X$. Since $D_X\le\ell\sum_i |B_i|\le\ell N$ and also $D_X\le sN$, both $2^u$ and $2^{q-u}$ are below $N$ in this case. Each half fits in a word. When $q$ exceeds twice the bit length of $D_X$, skip the split immediately. Otherwise compare the $q+1$ choices using constant-word integers. Submask iteration takes constant work per copy. The Python implementation uses integers with at most $O(\log N)$ bits in this branch.

### Indexing the answers

Per-letter lists of cell contributions and a reusable per-column scratch array suffice to combine scores or flags. Generate column headers, row headers and blocked pairs, each tagged with center and bucket. Sort these records by center, two half keys, row and column using stable counting passes. A reserved value smaller than any letter puts the column list first, then each row header before its blocked entries. Column ranks locate every gap in constant time. Each nonempty gap becomes a reference to a single ordered column list with two limits. This stores a full row without writing its answers. Single exceptional cells cost one record each.

For missing singleton letters, count documents containing each letter at the root. A letter qualifies if no positive contains it and all negatives do. Extra letters absent everywhere are returned in one interval only if there are no negatives. Group all output records by length with counts and a list of productive lengths. The number of retained intervals is linear in the construction budget. Every visited interval produces at least one result and each result has a unique middle and endpoints.

### EBFs

At a local center with at least two **real** extensions on each side, every pair in $F_i$ gives an EBF, and these are all EBFs. Radix sort these incidences by global center and the two letters. Each document contributes at most once to a group. Keep groups of size $p$ in which all contributing documents are positive. This takes $O(N)$ time for arbitrary $p,r$ and uses the same length index.

## Reproduction and limits

```python
from ExactLength.explicit import ExplicitIndex

# Okabe et al., Example 1. Codes 0,1,2 denote a,b,c. The extra letter is d.
docs = [(0, 1, 0, 0, 1), (0, 0, 2, 1, 1, 0)]
idx = ExplicitIndex(docs, [0, 1], extra=1)
assert idx.count() == 2 and idx.count(3) == 1
assert list(idx.report(1)) == [(3,)]
# For a longer descriptor (a,i,j,b), read (a,) + docs[idx.pivot][i:j] + (b,).
```

Run `python3 -B ExactLength/explicit_check.py --extended` and `lake env lean -t0 -DwarningAsError=true ExactLength/Contexts.lean`. The [Lean file](Contexts.lean) proves the table criterion from literal list occurrences, the two distinct contexts forced by a MAW, the local veto equivalence and the unique compatible bucket criterion. The construction, resource bounds, EBF theorem and code correctness are hand arguments with executable checks.

The [earlier formalization of Okabe et al.](https://github.com/google-deepmind/formal-papers-2023/blob/09f408b0d6873cef9935e7c48e509897f2ad6c49/arxiv/2307.01967/README.md) gives a packed-mask bound for zero or one negative, and an Orthogonal Vectors barrier for the unrestricted linear claim. The present result uses the sparsity of local extension tables and of the shortest positive text. It permits a larger linear-time regime while allowing a superlinear bound outside it. The [IWOCA 2024 paper](https://arxiv.org/pdf/2402.18090#page=11) supplies the MAW/EBF context and the single-text compressed problem. [Target-specific factors](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Grossi.14) use occurrence in a target collection and absence from a reference collection, which differs from per-document exact membership. See the [dated search and audit](../research/log/2026-12-30.md#1745-utc05--positive-documents-and-joined-graphs). No claim of established priority.
