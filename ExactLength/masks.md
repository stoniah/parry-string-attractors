# Generalized minimal absent words and the cost of negative documents

30 December 2026 · [Compressed upper bounds](collection.md) · [Lean lemmas](Orthogonal.lean) · [Finite checks](masks_check.py)

**Priority correction.** Both the failed charging argument and the Orthogonal Vectors barrier below were already identified in [Google DeepMind's formalization of arXiv:2307.01967v2, item 3](https://github.com/google-deepmind/formal-papers-2023/blob/09f408b0d6873cef9935e7c48e509897f2ad6c49/arxiv/2307.01967/README.md), public revision dated 8 December 2026. Its [reduction](https://github.com/google-deepmind/formal-papers-2023/blob/09f408b0d6873cef9935e7c48e509897f2ad6c49/arxiv/2307.01967/Papers/arxiv_2307_01967/OVReduction.lean) even gives a bijection. We found that record during citation checks after deriving the following variants. We retain them as independent rediscoveries and motivation for the parameterized index. We inspected the public notes and source, without rebuilding that separate project.

**Earlier revision located 31 December.** The same sources are in the [5 December commit](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2307.01967/README.md#L32-L52). Their bijection uses length three and $D+4$ texts. Our variant uses length two and $D+3$ texts. See [the audit](../Audit2026/exact.md) for the conjecture and model differences. The [new upper bound](adaptive.md) applies rectangle partitions to one target.

## What the scan must pay for

[Okabe, Mieno, Nakashima, Inenaga and Bannai, SPIRE 2023](https://arxiv.org/abs/2307.01967v2) ask for words that are MAWs in every positive document and fail to be MAWs in every negative one. The mask is nonzero. For total length $n$ and $k$ texts, [Theorem 3, §6](https://arxiv.org/pdf/2307.01967v2#page=12) claims $O(n\lceil k/\log n\rceil+z)$ time over polynomial-size integer alphabets, with $z$ outputs. We discuss the specified preprint version.

Take $m\ge2$ and an ordered alphabet $1,\ldots,m,\star$ with the spacer greatest. Use positive text $1\cdots m$ and negative texts $1\star 2\star\cdots m\star$ and $m$. Order all unique terminal markers above the real letters. The earlier guard $1$ ended the row $i=1$ in a third text. Using $m$ keeps every inspected row $i<m$ away from every text end. There are no answers. The missing singleton is absent from the last text. Every missing pair of ordinary letters is a MAW of the spaced text. A text with distinct letters cannot have a MAW of length at least three, since the nonempty overlap of the two present factors would have to occur at two positions.

Yet the united skip list at the source includes all $m$ ordinary letters. For $i<m$ the letter $i$ has outgoing real initials $i+1,\star$ and suffix link to the source. Before the first match, the character-by-character scan encounters $1,\ldots,i$. Each passes (A′) and fails (C′) in the spaced negative text. This gives at least $m(m-1)/2$ discarded comparisons on linear input with zero output. Unique end markers leave this prefix of the comparisons intact for these rows. Bit parallelism for individual tests does not pay for the number of tests. This is a counterexample to that scan cost. A different algorithm can give a linear bound for fixed $k$, as in the [joint graph construction](collection.md).

## Reduction with two guards

Take two lists of $m\ge1$ Boolean vectors of dimension $D\ge1$. Give every index its own letter, forming two disjoint strings $A=A_1\cdots A_m$ and $B=B_1\cdots B_m$. Use a fresh spacer $\star$.

* The only positive text is $AB$.
* Two negative texts are $A$ and $B$.
* For each $1\le t\le D$ begin a negative text with $t$ spacers. List each index whose vector has bit $t$ set, in the order of $AB$, writing one spacer after each such letter.

The texts are nonempty and distinct even with repeated or empty columns. The sole absent singleton of $AB$ is killed by the guards, and distinct letters again rule out longer MAWs than pairs. Each same-side pair missing in $AB$ is a MAW of its own guard. A cross pair is never a guard MAW and is a coordinate MAW exactly when both bits are set, because no two ordinary letters are adjacent there. Every $B_jA_i$ is missing from $AB$. The other orientation is missing except for $A_m B_1$.

Thus **each orthogonal pair yields one or two answers**, all of length two, and there are no other answers. There are $D+3$ documents of total length $O(mD+D^2)$ and alphabet size $2m+1$.

Use the [logarithmic-dimensional Orthogonal Vectors conjecture, Conjecture 1.1](https://cseweb.ucsd.edu/~dakane/OrthogonalVectors.pdf#page=2) in its two-list version. For every fixed $\epsilon>0$ some constant $c$ precludes $O(m^{2-\epsilon})$ worst-case decision time at $D=\lceil c\log m\rceil$. A uniform deterministic reporter with a fixed truly subquadratic exponent in $n$ plus output time for $k=O(\log n)$ would contradict this conjecture. Simulate through its guaranteed zero-output budget. An output or a timeout certifies YES, and completion with no output certifies NO. The polylogarithmic overhead is absorbed by reducing the exponent saving. The same test applies to length two alone.

For the larger-$k$ question in §7, add $\lceil\log^2(m+1)\rceil$ negative texts consisting only of spacers with successive lengths above $D$. This adds polylogarithmic length and changes no answer. The barrier for unrestricted algorithms is conditional. It does not bear on the two-text bound or rule out linear time for each fixed number of documents.

## Verification scope

`python3 -B ExactLength/masks_check.py` verifies the paper's Example 1, computes the discarded prefix lengths and compares the full answer sets of 8,208 vector instances with the reduction, including optional padding. It enumerates distinct factors literally. [Orthogonal.lean](Orthogonal.lean) proves the distinct-letter overlap lemma, guarded pair criterion, reverse-order absence and nonemptiness equivalence given separated coordinate documents. The Lean proof uses document membership as the vector bits. The concrete serialization, singleton case, complexity and conjectural implication are hand arguments.

## Literature comparison for the upper bounds

The [IWOCA question](https://arxiv.org/pdf/2402.18090#page=11) and Okabe et al.'s Problem 1 motivate the membership definition. The earlier Lean project includes positive results for at most one negative document under its Word-RAM conventions. The candidate contributions here concern compressed preprocessing, query length, and the extension to more negative documents. The split into halves is elementary set disjointness. The useful additional step is batching compatible paths across centers without expanding the document-by-extension tables.

[Discriminative absent words for collections, DLT 2026](https://iris.unipa.it/handle/10447/721128) require occurrence on the other side. That leaves out the nonminimal absence case. The [SPIRE 2026 specific-words paper](https://doi.org/10.1007/978-3-032-42866-0_18) was initially screened at the bibliographic level. The [follow-up](separate.md#evidence-and-scope) checks the publisher’s abstract and the distinction between occurrence and failure of minimal absence. We also screened the [November 2026 survey and algorithms preprint](https://arxiv.org/abs/2611.35294) and [CPM 2026 hardness results for elastic-degenerate strings](https://doi.org/10.4230/LIPIcs.CPM.2026.14). The latter considers a different input model. The [search record](../research/log/2026-12-30.md#1729-utc05--document-masks) gives limitations. Priority for the compressed upper bounds remains unresolved.
