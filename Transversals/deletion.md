# How many marks can a string attractor lose?

31 December 2026 · [Balanced index](centroid.py) · [Deletion index](deletions.py) · [Scalar proof](marked.md) · [Priority comparison](../Audit2026/mk-res-prior.md)

For a factor $x$ let $S(x)$ consist of the marked positions lying inside **at least one** occurrence. A mark meeting ten overlapping occurrences contributes one. A deletion set $D$ uncovers $x$ precisely if $S(x)\subseteq D$.

**Theorem.** Assume the [two-sentinel CDAWG input](compact.md) of $w$ with $e$ edges, initials and lengths, $N=|w|+2$. Deterministic preprocessing costs $O(e\log(e+1))$ time and $O(e)$ working words, or linear time given ordered incoming arcs. Given a stream of $g$ distinct positions and integer $0\le K\le |w|$, one can compute all of the following in **total** $O((K+1)e+g\log N)$ additional time and $O((K+1)e)$ words, including building the optional query index.

* For each real-initial edge, the exact support of its [candidate](marked.md#one-candidate-per-edge) if of size at most $K$, otherwise an overflow flag. For each reported position give the rightmost occurrence crossing it.
* For every $j=0,\dots,K$, a shortest nonempty factor that can be uncovered by deleting at most $j$ marks, or certify none. Among ties take the leftmost first occurrence. Return that interval, frequency, and a sufficient deletion set.
* For an attractor and $K\ge1$, one shortest private factor for each indispensable mark. The attractor is inclusion-minimal iff there are $g$ such marks.
* For any subsequent choice of $r\le K$ distinct original marks to delete, answer the shortest-failure question for **that** deletion set in $O(r\log(r+1)+2^r\log(e+1))$ time. Each query starts from the original marks.

Use a word RAM with a constant number of $\Theta(\log N)$ bits per quantity, sufficient to address all records. The graph is promised valid. Distinctness and deletion membership are preconditions. Graph construction and spelling out factors are excluded. Copying out a support costs its size, at most $r$ in the last query.

```python
from Transversals.rare_check import graph
from Transversals.centroid import BalancedMarks
from Transversals.deletions import Deletions

edges, _ = graph((0, 0), lengths=True)
index = BalancedMarks(edges)
d = Deletions(index, iter([1]), budget=1).prepare()
assert d.profile[0] is None
a, = d.essential()
assert (a.start, a.stop, a.copies, a.marks, a.crossings) == (0, 1, 2, (1,), (1,))
assert d.after([1]) == a
```

Here the leftmost copy of the private factor misses its only supporting mark. The separate crossing coordinate matters. All intervals are zero-based, half-open, in the unpadded word. For a token in `index.targets`, `d.by_token[token]` is its record or `None` for overflow. Other slots have no query meaning.

## Keeping distinct supports

Use the [decorated grammar and gap recurrence](marked.md#sparse-marks-on-a-binary-grammar). For each symbol and each mark $p$ to the right of some copy, consider the minimum number $d$ of position leaves strictly between that copy and $p$. Keep the first $C=K+1$ distinct marks by $(d,p)$, or all if fewer. Descend to each marked position by width, seeding its left siblings on right turns. In parent-before-child order send each retained pair to both children, adding the right width for the left child only.

Every offer describes a real copy. For any copy followed by a mark, their first separating split seeds its left child with the correct gap. Expanding further adds exactly the prescribed widths. At every merge take the minimum per position. Discarding an offer is safe. Either the same mark already has a better offer, or $C$ **distinct** positions precede it. All receive the same shift to a given child and their minima elsewhere can only improve. A better offer for the discarded position can enter independently. Thus taking truncated minima commutes with each shift and merge, proving the invariant by induction over the DAG.

At a candidate token of length threshold $h$, select $d<h$. If $C$ pass we have overflow. Otherwise every supporting position is present, and $p-d$ gives its latest crossing start. The shortest-miss reduction holds for every residual mark set, even an empty one. Thus minimizing over candidates with support contained in $D$ suffices. For a budget alone bucket by support size and take prefix minima by (length, first start). Each winning support is itself a certificate. An already missed factor participates with empty support. When initially valid, deleting $p$ fails iff some candidate has support exactly $\{p\}$, and the shortest such candidate is a shortest private factor.

**Streaming cost.** Each input position creates one shared object. Place offers in per-symbol buffers. At $2C$ entries coalesce by using a temporary best-distance field on the mark object, listing touched objects and resetting only these fields. Select the first $C$ distinct pairs in linear time by median of medians on groups of five. The two recursive sizes are at most $m/5$ and $7m/10+O(1)$ on $m$ distinct keys. A full trim frees at least $C$ slots, paying for the work from the preceding offers. Final trims and forwarding cost $O(Ce)$. Descents add $O(g\log N)$ offers and time. Only buffered objects, the current mark, temporary lists and the bounded output need stay live. There is no array indexed by all text positions or by the full stream.

## Specified deletions

Record the incident small supports on each participating mark. Sort just these marks once, in $O(g\log N)$ time. In that order append their dense ranks to each incident support. This produces sorted keys in $O(eK)$ additional work for memberships. Build a trie by partitioning each group into bins by next rank. Clear only touched bins, and at each terminal retain the earliest record by the tie rule. Empty supports terminate at the root. Each key participates once per membership plus one terminal visit. Collect arcs by label and sweep labels globally to emit sorted child arrays. The space and work after sorting are $O(e(K+1))$.

Sort the deletion positions and visit matching prefixes. From each reached prefix try each remaining later position by binary search in the child array of degree at most $e$. Each attempted probe, even a failed one, corresponds to a different nonempty subsequence of the query, hence at most $2^r-1$ probes. Every contained key is reached. Minimize over visited terminals. The stack is bounded by the trie size.

## Balancing the decorated grammar

The implementation adapts [Ganardi, Jeż and Lohrey, Proposition 2.3 and §2.3](https://arxiv.org/pdf/1902.03568#page=7). See the [independent derivation of the depth constants](../Audit2026/mk-balance.md). Count **all** leaves for balancing, including zero-width tokens. Raw binary concatenations use $O(e)$ rules and expanded length $M\le N(N+1)$. Every raw symbol is reachable. Compute expanded lengths and copy multiplicities in opposite topological passes.

Rank a symbol by floor log length minus floor log multiplicity, offset to be nonnegative. Rank decreases weakly down edges. Equality forces both exponents unchanged. Two equal-rank children would double the length threshold, and two equal-rank incoming edges would double the multiplicity threshold. Thus equal-rank edges form disjoint chains. Process them in increasing rank buckets. There are $O(\log M)$ buckets, linear in the rule bound since binary rules at most double the maximum length at each step. For each chain entry concatenate the suffix of left siblings below it, the bottom expansion, then the corresponding right siblings in reverse order. This exactly restores every entry.

For weighted suffixes scan from right to left in runs of equal ceiling log suffix weight. The last letter of each run is a pivot joined to the following suffix. Pair the preceding letters within the run from the left, leaving a final singleton if needed. Recurse on those pairs to get all suffixes starting on pair boundaries. At an odd offset prepend one letter to the next pair suffix. Append the pivot suffix. Reverse joins throughout for the right side. The total recursive sequence length is at most half the input length. For $L(x)=\lceil\log_2 x\rceil$, the depth from a suffix of weight $W$ to a letter of weight $w$ is at most $2+3(L(W)-L(w))$. A pivot or directly exposed letter costs at most two edges. A later suffix drops a level. The part before the pivot weighs less than half the level's upper bound, so recursion drops a level too, with at most three extra edges including unpacking a pair. This proves the bound inductively. Each strict rank drop adds at most four edges plus three times the decrease in ceiling log length. At most $2\lfloor\log_2 M\rfloor$ drops give height at most $11L(M)$ by telescoping. Work and size are linear.

Incoming blocks span lengths from the shortest predecessor length plus edge length to the longest plus edge length. Comparison sorting by decreasing upper endpoint is the default. Trusted `incoming[v]` rows of (tail, initial, length) in this order avoid sorting. Alternatively `method='chain'` follows upper endpoints from the longest length, stepping to one below the last lower endpoint. Its linear cost requires constant-time dictionary operations. No such worst-case guarantee is claimed for Python dictionaries. Bit lengths may be tracked alongside sums as in the balancing review. Timings on Python integers are outside the RAM analysis.

## Reproduction and scope

Run `python3 -B Transversals/marked_check.py --centroid --extended` and `python3 -B Audit2026/deletion_check.py`. The [audit](../Audit2026/marked.md) lists independent grammar tests, mutation checks, and the scope of [Lean](Marked.lean). Earlier work gives the candidate reduction, grammar balancing, and private-edge criterion. The contribution under review is bulk computation of distinct supports on compressed input with the stated stream and space bounds. Priority remains open.
