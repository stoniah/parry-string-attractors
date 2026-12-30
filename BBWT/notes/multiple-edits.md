# BW-distance after several edits

30 December 2026 · [Finite checks](multiple_edits_check.py) · [Research log](../../research/log/2026-12-30.md#2032-utc05--output-intervals-and-sliding-windows)

[Relative FM-indexes, conclusion](https://citeseerx.ist.psu.edu/document?doi=9bb08f60b6b3328406574e12a50d1ada843d9f1f&repid=rep1&type=pdf#page=10) asks about two different comparisons. BW-distance is the insertion/deletion distance of the two transformed words. A BWT-invariant subsequence must also preserve source order. The common-word argument for [output queries](output-runs.md) suggests the following partial answer.

## A context bound

Take two nonempty words, using either circular BWT or a common fresh least sentinel on both. Write $n$ for the larger length including any sentinel. Suppose an alignment has $k\ge1$ single-character edits, counting substitutions as one. Use matched sentinels. With $D\ge1$, the BW-distance is at most

$$2k+2(k+1)D+\frac{2n\lfloor\log_2 n\rfloor}{D+1}.$$

There are at most $k+1$ matching stretches. On each side at most $k$ letters lie outside those stretches. Keep positions inside each stretch except its first and its last $D-1$ letters, clipping to its length. This discards at most $D$ positions per stretch. Each remaining pair of starts has identical preceding letter and identical length-$D$ forward context. Choose one modal preceding letter per context among these pairs and discard all mismatches. Their number is bounded by the optimum error on the full first cycle, since one can restrict that cycle's predictor to the kept sample. Apply the [context lemma](optimal.md#2-few-rows-need-exact-ranks).

Within each surviving context all emitted letters are identical, and distinct contexts are ordered identically on both sides. Reading only the retained positions in each transform gives the same word. Counting the deletions proves the bound. Taking $D=\lceil\sqrt{n\log_2(2n)/k}\rceil$ and also using the trivial bound gives $O(\min\{n,\sqrt{nk\log(2n)}\})$. This concerns ordinary BWT. It does not assume stability of a Lyndon factorization under edits.

For one edit, [Inenaga, Theorem 18](https://hexagonmath.org/pdf/2612.04353v1#page=18) gives a stronger common-subsequence estimate. The interest of this argument is the simultaneous dependence on multiple edits.

## Amplifying a lower bound for circular BWT

[Giuliani et al.](https://arxiv.org/pdf/2404.10426#page=22) give length-$m$ families where a substitution changes the run count by $\Omega(\sqrt m)$. Each single insertion or deletion changes the number of runs by at most two, so BW-distance is also $\Omega(\sqrt m)$.

Take the $k$-th power of each input. They differ in $k$ positions. Every circular BWT letter expands to $k$ consecutive copies, since each rotation contributes $k$ copies with unchanged order up to equal keys. Uniform expansion multiplies LCS length exactly by $k$. The lower bound follows by expanding a matching. Conversely, split an expanded matching by its pair index modulo $k$. In each part, matched positions increase by at least $k$ on both sides and therefore project to distinct increasing original slots. Each part is bounded by the original LCS length.

Thus BW-distance also scales by $k$, giving $\Omega(\sqrt{nk})$ for $n=km$ along these families with a budget of $k$ edits. The run count itself does not scale under this operation. The [follow-up proof](bw-distance.md) closes the gap with a weighted upper bound and a different lower construction for both conventions.

## Why source order matters

Use [the invariant alignment definition](https://users.dcc.uchile.cl/~gnavarro/ps/tcj18.pdf#page=6) excluding endmarkers. Compare $a^m$ and $a^m b$ for $a<b$. With a least endmarker, their transforms are respectively `a^m $` and `b $ a^m`, where spaces are for readability. For $m\ge1$ the ordinary LCS has length $m$. In the first transform the rows emitting $a$ occur in decreasing source order, since shorter suffixes reach the endmarker earlier. In the second they occur in increasing order, since longer runs of $a$ sort before $b$. No two matched occurrences can have the same relative source order. The maximum invariant length is exactly one after one insertion.

These are hand arguments. Run `python3 -B BBWT/notes/multiple_edits_check.py` for small checks. The related literature search is preliminary, particularly for the invariant example. No priority claim.
