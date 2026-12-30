# Reporting minimal absent words and extended bispecial factors of exactly one length

30 December 2026 · [Reference index](index.py) · [Independent checks](check.py) · [Research log](../research/log/2026-12-30.md#1714-utc05--exact-length-queries-and-occurrence-counts)

**Follow-up.** The [joint graph construction](collection.md) builds the index directly from compressed input and handles symmetric differences for a fixed number of documents. See also the [explicit-input algorithm](explicit.md) for arbitrarily many positive documents and the [separation between separate and joint graph sizes](join.md). The literal builder below remains available as a reference.

**Question.** Inenaga, Mieno, Arimura, Funakoshi and Fujishige give output-sensitive queries on either side of a length threshold in [Theorem 4 of their IWOCA 2024 paper](https://arxiv.org/pdf/2402.18090#page=9). Their [first future-work question](https://arxiv.org/pdf/2402.18090#page=11) asks for length *exactly* $\ell>1$ in the same space. Here is a proposed solution.

**Theorem.** A finite word $S$ admits an index of $O(1+e_{\min})$ words reporting either all minimal absent words or all extended bispecial factors of a supplied length $\ell\ge2$ in $O(1+\mathrm{output})$ worst-case time and $O(1)$ query workspace. Here $e_{\min}=\min(e_r,e_l)$ is the smaller CDAWG edge count of $S$ and its reversal. We use a word RAM with word-sized text positions. Each result is one constant-size descriptor, with no duplicates.

The index groups answers by the length of their middle word. Storing all left extensions at each middle word could exceed the space budget. We store the ones with a single continuation as **paths**, and retrieve just the paths passing through the requested middle words.

**Scope.** Exact MAW queries with explicit linear space go back at least to [SPIRE 2018, Theorem 6](https://kclpure.kcl.ac.uk/portal/files/99484331/extended_special_factors.pdf#page=5). For bounded alphabets the IWOCA cardinality bounds already allow direct storage by length. The issue here is compressed space on a growing alphabet. See the [audit](../Audit2026/exact.md) and [joint graph construction](adaptive.md).

## Definitions and output

Write a result as $aXb$ with letters $a,b$ and possibly empty $X$. It is a minimal absent word (MAW) if $aX$ and $Xb$ occur but $aXb$ does not. It is an extended bispecial factor (EBF) if $aXb$ occurs and $X$ has at least two distinct actual left extensions and two distinct actual right extensions. These are the [paper's definitions](https://arxiv.org/pdf/2402.18090#page=3). Return $a$, a reference to $X$, and $b$. With read-only text the reference can be an interval. Otherwise retain the CDAWG grammar and the node of $X$ for [linear-time spelling via Lemma 3](https://arxiv.org/pdf/2402.18090#page=5). Spelling the letters is extra.

Work in the orientation with smaller edge count and write $e$ for that count. Reversal reverses the output descriptors and preserves both problems. The empty input gives an empty index. In the proof use two new, distinct boundary symbols. These serve to detect branching and are excluded from the output alphabet. The padded CDAWG still has $O(1+e)$ edges. Its nonempty internal longest representatives are exactly the maximal repeats with the usual prefix and suffix convention. Each has at least one real right extension, and gains at most one right boundary edge. The source gains at most two edges. This agrees with the extension-count convention of [§2.4](https://arxiv.org/pdf/2402.18090#page=3).

A **center** is a maximal repeat including the empty center. Equivalently it has at least two left contexts and two right contexts when boundaries count. For a MAW, an occurrence of $Xb$ lacks predecessor $a$, and an occurrence of $aX$ lacks successor $b$, so $X$ is a center. EBFs have this property by definition. Centers are the longest words of branching nodes, including the source. They form a rooted tree by longest proper center prefix. Two children of one node have different next letters, since a common longer branching prefix of two children would inherit distinct left contexts from a child and would itself be a center.

## Store the rows with several continuations explicitly

At $X$ keep an array $R_X$ of its real right extensions, in any fixed order. The total size is $O(e)$. For every real $a$ with $aX$ present, its row consists of the real $b$ with $aXb$ present.

**Branching rows.** If $aX$ has two or more right contexts counting the terminal boundary, it ends at an explicit branching node. Moreover $aX$ is the shortest representative of that node. Otherwise deleting $a$ preserves the set of ends, impossible because $X$ has another left context. For empty $X$ use the source's empty word. Thus the rows inject into nodes and the total size of their present lists is $O(e)$. Store these lists and the runs of missing entries in $R_X$ as nonempty index intervals. A list of size $s$ needs at most $s+1$ missing intervals. For MAWs store just the nonempty intervals with their row letters, so completely full rows cost nothing at query time.

**Boundary-only rows.** If the sole right context of $aX$ is the end boundary, all entries of $R_X$ are missing. There is at most one such row per center. Store its missing interval in the same way.

## The other rows occupy only linearly many paths

Call a row soft if $aX$ is always followed by one real letter $c$. The soft rows for any fixed $a$ induce disjoint downward paths in the center tree. They cannot fork, since a descendant reached through a child must start its extension by $c$. There are only $O(e)$ paths in total, even if the total number of soft rows is much larger.

To prove the count, charge each soft row to the compact edge whose interior contains the locus of $aX$. If that edge leaves node $v$, the part read before it must be the shortest word reaching $v$. Indeed, if deleting the first letter of that part preserved its ends, it would preserve ends after reading the rest too. Then every $X$ would be preceded by $a$, impossible. If the edge leaves the source, the part is empty.

Consequently two soft rows charged to one edge use the same $a$, and their centers are nested prefixes. Every intermediate center on their tree path also gives an implicit locus on that very edge, hence a soft row. Thus all rows on any one edge belong to one connected path. The path count follows. This is a direct version of the virtual soft Weiner link argument in [§4.1 of Inenaga et al.](https://arxiv.org/pdf/2402.18090#page=7).

Store a record for each path giving its letter $a$, the tree depth of its top and its bottom node. At the bottom also store the unique real continuation $c$. At any earlier node on the path this continuation is simply the next letter towards the path's bottom.

## Report paths at one node

Arrange records by preorder of their bottom nodes. Write $A[i]$ for the top depth of record $i$. For a center $X$ we need exactly the following rows.

* Output the records ending at $X$ from its own list, with the stored continuations.
* For a child $Y$ of $X$, the records ending in the subtree of $Y$ form one interval $I_Y$. A record in it visits $X$ exactly when $A[i]\le\operatorname{depth}(X)$. Every answer in this group has continuation equal to the first letter towards $Y$.

Retain a child group only if its interval is nonempty and its minimum top depth passes the threshold. This takes at most one group per tree edge. There is no scan over unsuccessful children. Thus soft rows at a node are reported in time linear in their number plus one, given the following elementary range reporting procedure.

### Reporting with constant auxiliary space

Use a [linear-space constant-time range minimum structure](https://ae.iti.kit.edu/download/rmq.pdf) on keys $(A[i],i)$. In a query interval, report its minimum if it passes the depth threshold and then examine both sides. A failed minimum prunes the entire interval. This visits at most twice the number reported plus one nonempty intervals.

To avoid a recursion stack, store each index's nearest strictly smaller key on either side, with sentinels. Clip these neighbors to the positions just outside the original query interval, calling the clipped positions $l,r$. In the Cartesian tree restricted to that query, the subtree at $i$ spans $(l,r)$, because this is the maximal interval containing $i$ with $i$ its minimum. Its parent is the larger key among the two smaller neighbors inside the query, or the only such neighbor, or absent at the root. This follows by expanding the interval until it first joins a smaller minimum in the Cartesian tree. The child roots are range minima on $(l,i)$ and $(i,r)$ if nonempty. Hence the traversal needs only the previous and current index and a constant number of temporaries. [The implementation](index.py) uses this traversal. Its range minima use monotone stack masks inside logarithmic blocks and a sparse table over block minima.

## Finish the length query

Build separate static dictionaries for the two modes keyed by $|X|+2$. Each value lists **only centers with a nonempty answer in that mode**. There are $O(e)$ entries overall. Use [static perfect hashing](https://www.cs.princeton.edu/courses/archive/fall09/cos521/Handouts/storingasparse.pdf) for worst-case constant lookup, with randomized construction allowed.

* For MAWs, expand the stored missing intervals. If $|R_X|\ge2$, also enumerate the soft rows and output $R_X$ except for their single present letter. Each such row produces $|R_X|-1$ outputs, paying for the scan. With at most one real right extension skip the soft rows entirely.
* For EBFs retain only centers with at least two real extensions on each side. Output the explicit present entries and one present pair for each soft row. Boundary-only rows add nothing.

One may also store the two output counts for each occupied length to answer counting queries in constant time, using a constant number of words per length. Each visited center, interval and soft group produces output. All dictionary lookups, enumerator state and loop counters take constant query workspace. This proves the theorem, including lengths for which there are no results. This original traversal argument bounds total time. The [31 December refinement](adaptive.md#constant-delay-with-a-clipped-cartesian-tree) gives worst-case constant delay by alternating output on entry and exit, now implemented. The optional count table is omitted in `LengthIndex` and included in `CollectionIndex`.

## Construction and checks

The theorem concerns retained space and query cost. No fast construction bound is claimed. For instance, with read-only input one can find the centers by repeated scans, keeping one interval per distinct center, and determine each context set by scanning occurrences. Process the letters $a$ one at a time to identify path bottoms and tops, using at most one temporary row per center for that $a$. Keep only the explicit lists and path records above. This also permits $O(1+e)$ working words with slow preprocessing.

[The reference implementation](index.py) deliberately builds literal substring tables before discarding them. Its construction uses more temporary space, its orientation is selectable, and it uses ordinary Python dictionaries in place of static perfect hashing. Both query modes return tuples `(a, i, j, b)` for $a\,S[i:j]\,b$ in the original orientation.

```python
from ExactLength.index import LengthIndex
w = "ababa"
index = LengthIndex(w)
def spell(row):
    a, i, j, b = row
    return a + w[i:j] + b

assert set(map(spell, index.report(2))) == {"aa", "bb"}
assert set(map(spell, index.report(2, absent=False))) == {"ab", "ba"}
```

Run `python3 -B ExactLength/check.py --extended` from the repository root. It tests the exact two definitions independently, checks reversal and duplicate freedom, and separately stresses range reporting. The separate [path audit](charge.py) verifies the charge to compact edges on independently minimized suffix tries. This is a hand proof with executable checks. The [dated log](../research/log/2026-12-30.md#1714-utc05--exact-length-queries-and-occurrence-counts) records the priority search.
