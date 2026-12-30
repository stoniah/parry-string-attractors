# Synchronizing marks in the dynamic suffix oracle

31 December 2026 · [Executable checks](marks_check.py) · [Block tradeoff](../BBWT/notes/tradeoff.md)

## A scan in the cited proof needs a correction

We checked the [4 January 2022 arXiv v1 of Kempa and Kociumaka](https://arxiv.org/abs/2201.01285v1), including the rendered [page 65](https://arxiv.org/pdf/2201.01285v1#page=65). Its PDF SHA-256 was `fdd733e634635385ec6cd0c06153ca6616514f63452d86428625b01557108fd5`. The proof of Proposition 9.7 uses a different level criterion from [Construction 9.2](https://arxiv.org/pdf/2201.01285v1#page=64), has a boundary range ending at $n-2\tau-\alpha_k$, and prints a containment test with endpoints in reverse order.

Take `ab` and $\tau=1$. The upper endpoint is nonpositive and there are no short-period runs, so the literal scan emits nothing. Construction 9.2 uses level zero and selects the only legal start. Density alone forces it, since the length-two word has period greater than $1/3$. This is a failure of a displayed algorithm in that version. It does **not** refute the theorem. No inference about other versions or implementations is intended.

The dependency is wider than the explicit use of marks in [the BBWT tradeoff](../BBWT/notes/tradeoff.md). [Lemma 10.9](https://arxiv.org/pdf/2201.01285v1#page=70) uses Proposition 9.7 for concatenation. Its mark maintenance feeds Lemma 10.10, Proposition 10.11 and ultimately [Proposition 10.15](https://arxiv.org/pdf/2201.01285v1#page=74). The [cut index](../BBWT/notes/cut-index.md) and [ordinary dynamic BWT](../DynamicBWT/README.md) use that suffix oracle. Here is the implementation assumed by this project, specifying only polylogarithmic overhead. We do not certify every internal lemma or exact logarithmic exponent of the external paper.

## Enumerate the set in Construction 9.2 directly

Use zero-based half-open coordinates for a string of length $m$. Skip $m<2\tau$. A cut $c$ means a boundary after $c$ letters.

1. Choose the largest level $k$ with $3\alpha_k\le\tau$ and enumerate its phrase cuts $c\in[\tau,m-\tau]$. Insert $s=c-\tau$ when the context $[s,s+2\tau)$ is contained in no $\tau$-run. Equivalently test that its least period exceeds $\tau/3$.
2. Enumerate **all** maximal periodic intervals $[p,q)$ of length at least $\tau$ and least period at most $\tau/3$. Add $p-1$ and $q-2\tau+1$ whenever in $[0,m-2\tau]$. Deduplicate.

These are precisely the three membership clauses. Sorted cuts and intervals permit the containment test by a sweep. The output costs $\widetilde O(1+m/\tau)$ to construct, as follows.

* Traverse the [Section 8 grammar](https://arxiv.org/pdf/2201.01285v1#page=58) down to the indicated parse level, visiting the paths to its phrases. A symbol already below that level is a single phrase. Power nodes need expansion only down to this stopping level. [Lemma 7.12 and Fact 7.13](https://arxiv.org/pdf/2201.01285v1#page=56) bound the phrase count by $O(1+m/d_k)$ and give $\tau<3\alpha_{k+1}=O((1+h_k)d_k)$, with $h_k=O(\log^*(n\sigma))$ as in Lemma 9.3. Height is logarithmic. At level zero $\tau$ is 1 or 2 and a scan fits.
* For $b=\lfloor\tau/3\rfloor=0$ there are no runs. Otherwise use consecutive pairs of complete aligned length-$b$ blocks as in Proposition 9.6. Test the length-$2b$ piece for a period at most $b$ using [§8.9](https://arxiv.org/pdf/2201.01285v1#page=62). Extend at its least period by forward and backward longest common extensions, clip to the string and retain intervals of length at least $\tau$. Each required interval contains such a pair since $\tau\ge3b$. Its pair has the same least period by Fine–Wilf, since the two candidate periods are at most $b$ and equality to a smaller cyclic period on a full primitive period is impossible. Deduplicate. There are $O(m/\tau)$ pairs and polylogarithmic work per pair.
* For Lemma 10.9, splitting removes marks whose length-$2\tau$ contexts straddle the cut. For concatenation apply this scan to the last at most $2\tau-1$ letters on the left followed by the first at most $2\tau-1$ on the right. Every valid context in that fragment crosses the seam and all crossing contexts are present. Translate each local position by the fragment's starting coordinate. Only polylogarithmic work is required. All wholly internal marks persist by Observation 9.4 and Corollary 9.5. This suffices at the soft-O precision of our reductions.

## A tempting shortcut fails

A preliminary repair considered keeping only runs of length at least $2\tau-1$ for the two edge marks. A fresh review rejected it. For $\tau=4$ the length-11 word `bbbaaaaabbb` has no level-one cut from 4 through 7 and no such long run. Its middle run $[3,8)$ contributes starts 2 and 1 under the correct rule. The prefix needs a mark because it has no period at most $4/3$. This matters on an actual local block. Use $U=2$ and `0bbbaaaaabbbcccc` with `0<a<b<c`. It is Lyndon, $m=16$, $\tau=4$, $D=11$, $B=16$. The suffix at 1 is its own finite threshold and crosses there. Without a mark the nonperiodic search misses it. This failed shortcut was never an assumption of the frozen draft.

## Lifetime in the tradeoff index

For explicit BBWT anchors we can avoid dynamic successor queries. Keep a single permanent grammar for the current text within an epoch. Extract each eligible factor by temporary splits and compute its marks as above. At query time do the same for the length-$D$ prefix. Since $D=3\tau-1$, only polylogarithmic time is needed on the query side. Retain the actual positions, never temporary signatures.

[Observation 8.1](https://arxiv.org/pdf/2201.01285v1#page=58) fixes the parse of a permanent string under extension of the signature assignment. In **each** temporary extension, [Observation 9.4 and Corollary 9.5](https://arxiv.org/pdf/2201.01285v1#page=65) identify the fragment marks with restrictions of the permanent text marks. Undoing temporary allocations therefore permits different assignments to transient symbols. Permanent updates extend the epoch grammar and preserve equality of marks at unchanged contexts. Rebuild and exchange the grammar and dependent tables together on refresh. The epoch argument in the cut index bounds retained operations. No cross-epoch comparison of assigned names is required.

The [tests](marks_check.py) check the small scales, grid coverage and independent BBWT answers. They do not build a balanced signature grammar or dynamic suffix array.
