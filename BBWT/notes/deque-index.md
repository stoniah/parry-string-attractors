# An online BBWT index with edits at both ends

30 December 2026 · [Implementation](deque_index.py) · [Independent checks](deque_check.py) · [Lean lemmas](DequeIndex.lean) · [Dated log](../../research/log/2026-12-30.md#2202-utc05--online-bbwt-index-at-both-ends)

The [internal edit follow-up](switch.md) gives a conditional separation. Under OMv even access on the entire BBWT precludes polylogarithmic times for both arbitrary substitutions and queries.

Research draft. The construction and complexity proofs are by hand. The priority review is provisional.

## 1. Statement

[Bannai, Köppl and Lipták, §3.1](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) ask about receiving the text one character at a time from the right. Known online BBWT construction receives **whole Lyndon factors** from the left. Here is a proposed solution for an **implicit index** that answers queries for the exact current BBWT after every letter.

Let a deque over an ordered alphabet have capacity $N\ge2$ and let $\lambda=\log_2(2N)$. A deterministic structure using $O(N\lambda)$ words supports the following **worst-case** times, including on highly periodic inputs.

| Operation | Time |
| --- | --- |
| Insert or remove one character at either end of the text | $O(\lambda^3)$ |
| Open a view of the BBWT of any nonempty interval, including the entire current text | $O(\lambda^5)$ |
| Strict rank of a source row by its infinite key, given the view | $O(\lambda^4)$ |
| Access an output character, count a character in an output prefix, or select an occurrence | $O(\lambda^5)$ |
| LF or inverse LF at a specified row | $O(\lambda^5)$ |

A view lasts until the next edit. The same bounds hold for circular BWT without an endmarker. The data structure maintains enough information to answer queries immediately. It need not write the whole output or a sequence of changes after each letter. The [explicit update result](suffix-paths.md) gives a worst case of $\Theta(n^{4/3})$ single-letter output edits over $n$ prepends. For a fixed-width window one deletion and one insertion suffice to advance. The number of runs in the current transform is a separate problem.

The model is a word RAM with comparisons of alphabet symbols and ordinary operations on word-size indices. We allow a preallocated workspace of the stated size. Caller-retained views beyond the current query are excluded from working space. Section 2 specifies direct addressing and deterministic dictionaries. The Python implementation illustrates the algorithm and schedule. Its dictionaries, memory management and list resizing do not guarantee the worst-case machine bounds.

### Example

In `BBWT/notes`, all positions and occurrence numbers below start at zero.

```python
from deque_index import DequeIndex

text = DequeIndex()
for c in reversed("banana"):
    text.appendleft(c)
    v = text.fragment()
    print("".join(v.access(j) for j in range(len(text))))

# a, an, ana, anan, annaa, annbaa
assert v.rank("a", 4) == 1
assert v.select("a", 1) == 4
assert v.lf(5) == 2 and v.psi(2) == 5
text.append("s")
text.popleft()
v = text.fragment(0, 5)           # anana
assert "".join(v.access(j) for j in range(5)) == "annaa"
```

## 2. Storing only completed blocks for queries

Use consecutive integer coordinates. The text interval is $[L,R)$. On a prepend decrease $L$, on an append increase $R$, and reverse these operations for deletions. A descriptor $(i,a,b)$ represents the infinite repetition of the rotation of the current text interval $[a,b)$ starting at $i$. Its label is the preceding letter within that cycle. BBWT sorts the rows of all factors in the nonincreasing Chen–Fox–Lyndon factorization. Equal infinite keys have equal labels, by looking one letter before a common period boundary.

**Equality names.** Store an identifier for the substring of length $2^j$ at every valid start, for every $j$. Intern its two half names in a balanced dictionary for the level, using the character itself as the bottom key. Keep reference counts and remove entries when their last occurrence disappears. An edit changes at most one start per level. Initialize new names bottom up. Deletion can use the saved dictionary entry of each disappearing start. This takes $O(\lambda^2)$ time. The identifiers need only test equality. A surviving occurrence of a longer substring keeps both of its half names in use.

Direct lookup by level and coordinate costs constant time. For example let $P$ be the least power of two strictly larger than $N$. Use the start modulo $P$ at each level, since all live positions and the right boundary occupy distinct slots. Recycle names per level. The coordinate origin may be shifted by a multiple of $P$ by interpreting all saved coordinate residues relative to the live left end. Block alignment is unchanged. Alternatively use signed coordinates with words large enough for the edit stream. In particular no array needs to be shifted when an end changes.

Greedily test equal blocks from large to small to compare two raw pieces in $O(\lambda)$ time. To compare a raw piece with a periodic row compare at most the first period directly, in at most two pieces. Beyond it test the raw string against itself shifted by one period. The first mismatch against this shift is the first mismatch against the continuation. To compare two periodic rows the sum of their periods suffices by Fine–Wilf. Split the longer-period side into at most three raw pieces and use the preceding test. We can cap a comparison at any depth or compare against a single letter followed by a periodic key by first comparing one character and shifting. All these operations take $O(\lambda)$.

**Block contents.** For every aligned dyadic interval $[a,a+m)$ entirely present, maintain a completed or partially built index. Alignment means $m$ divides $a$. Construct two sorted row lists on that block, one for its single cycle and one for the cycles of its own Lyndon factors. Build the factors by stacking singletons and merging the last two while strictly increasing. This uses the Lyndon concatenation lemma and uniqueness of the final factorization. There are fewer than $2m$ pushes of a singleton and joins combined.

Each list also indexes the source offset in key order. Use a wavelet tree with a balanced split by source position. More explicitly, merge the sorted child lists bottom up. At each internal node retain a bit per row indicating which child supplied it. Keep the least row at each node and the complete sorted list at the root. Ties are arbitrary but the merge preserves the order within each child. Store the bits in chunks of $\lfloor\log_2 m\rfloor+1$ bits with cumulative counts at chunk boundaries. Even scanning a partial chunk takes only $O(\lambda)$ time. All bitvectors and counts combined take $O(m)$ words. Release temporary child lists after merging. At a given time the live temporary lists use $O(m)$ words as well, since the partial parent adds at most the size of its two children.

A key interval is a root rank interval by binary search. This includes all rows starting with a given length-$h$ prefix, by testing only $h$ letters. Project each end of the rank interval into either child by counting the two bit values before it. A range of source starts visits $O(\lambda)$ nodes when we stop on fully included subtrees. Hence in $O(\lambda^2)$ time we can count matches and recover the extreme matching starts by two further descents inside the first and last nonempty subtrees. We can also minimize a key on a source range by comparing the stored minima at the canonical nodes.

**Work schedule.** A new insertion completes at most one aligned block per size. Begin its job immediately. Stop using a block and cancel any job the instant it ceases to be fully present. Subsequent reinsertion creates a fresh job. All comparisons within an uninterrupted job remain valid because there are no edits in the interior.

For $m=2^j$, a job has at most $2m-1$ stack steps and $2m(j+1)$ row steps, counting the leaves and every level of both merges. Give each active job $2(j+2)$ steps on each deque update, including the one that created it. This includes a final completion check. One step costs $O(\lambda)$, including a constant number of comparisons and bookkeeping operations. In the RAM implementation use preassigned contiguous slices for the bits and lists, constant-time cursors for merges, and scratch storage recycled as each level finishes. Each size can reserve $O(P/m)$ slots of $O(m)$ words addressed by left endpoint modulo $P$. Cancelling or resetting a job takes constant time by resetting its cursors. No large table is cleared on an edit.

A job finishes within $m$ updates if it survives. An unfinished block must be less than $m$ positions from the end that created it, because the gap started at zero and grows by at most one per update. Disjoint blocks of the same size therefore give at most **two unfinished blocks per size**, one per side, plus at most one newly created job before the work step. Keep these short job lists explicitly. Summing over levels gives $O(\lambda^3)$ time per edit and $O(N\lambda)$ words. Singletons finish immediately.

For any requested interval use the usual aligned dyadic cover, splitting each unfinished node into its children recursively. At most two unfinished nodes occur per level, so the resulting ordered cover has $O(\lambda)$ ready blocks. Only this cover is used by a query.

## 3. Recovering the factors across block boundaries

Fix a query interval $[l,r)$. All suffixes in this section end at $r$. The starts of its Lyndon factors are exactly the successive strict record minima of suffix order, scanning starts from left to right. Within a factor any proper nonempty suffix loses at a strict mismatch to the factor start. At the next boundary the remaining text $V$ is smaller than $F V$ where $F$ is the previous factor. Indeed $V<F^\omega$ by inserting factors from right to left into the empty word, since their periodic repetitions are at most $F^\omega$. Cancelling common initial copies gives $V<F V$. This uses the usual agreement of finite and periodic order on Lyndon words.

**Minimum on part of one block.** For $[x,y)$ inside a ready block, minimize the finite suffixes starting there. Partition the starts into bands

$$
h\le y-i<2h,\qquad h=1,2,4,\dots .
$$

Find the smallest block-cycle key in each band. Its first $h$ letters are the smallest raw prefix there since the block contains $[i,i+h)$. Count and find the extreme starts with that prefix in the band.

These starts form one arithmetic progression by the [short-window occurrence fact](https://arxiv.org/pdf/1311.6235#page=2). Their span is less than $h$. If two consecutive gaps differ, their sum is less than $h$ and both are periods of the prefix. Fine–Wilf gives their gcd as a period. The aligned three occurrences then give another start in the larger gap, a contradiction. Thus count and extremes describe the progression.

Moving one step toward earlier starts prepends the same word, namely the initial segment of the common prefix of length equal to the step. The finite suffixes are monotone in that direction, since prepending preserves order. The minimum occurs at one of the two extremes. Minimize over bands for $O(\lambda^3)$ time in one block.

**Crossing factors.** Compute the winning suffix start at the end of each block, considering all starts through that block. The winners are nondecreasing as integer positions. At a cut $b$, let $x$ be the winner immediately before $b$. If the suffix starting at $b$ is smaller, this is a factor boundary. Otherwise the factor starting at $x$ crosses $b$. For each distinct such $x$, find the first subsequent block whose winner exceeds $x$ in position. If absent, the factor ends at $r$. Otherwise binary search prefixes of that block for the first containing a suffix smaller than the suffix at $x$, using the preceding minimum query. Its first such position is the factor end. At most $O(\lambda)$ searches of cost $O(\lambda^4)$ are needed.

Intersect these factors with the cover blocks. In a block the affected starts consist of at most a prefix and a suffix, possibly the entire block. All remaining starts use the local BBWT list unchanged. To see this, concatenate the local factorizations and repeatedly merge adjacent strictly increasing factors. Each original block starts in nonincreasing order. Every merge therefore crosses an original cut or includes a previous merge already crossing one. Thus an unmerged global factor wholly internal to a block is exactly a local factor. Only the crossing factors require new keys.

A piece below is a nonempty intersection $[x,y)$ of a crossing factor $[u,v)$ with a block. There are $O(\lambda)$ pieces. For circular BWT simply use one factor $[l,r)$ and all its pieces, skipping the suffix minima. This completes the view in $O(\lambda^5)$ time.

## 4. Counting keys

Let $C(Q)$ count all rows strictly smaller than $Q$, a periodic key or one character followed by a periodic key. For unchanged portions query the local BBWT list by source range. For each piece, begin with a count on the **single cycle of its block**, restricted to $[x,y)$.

Correct this count using the bands of Section 3 with right end $y$. Rows in a band agree with their true factor readings for at least $h$ letters. Only starts matching the first $h$ letters of $Q$ can need correction. Recover the arithmetic progression of these starts using the block-cycle list. Both sequences of keys on this progression are monotone, possibly in opposite directions. In either cycle moving to the preceding occurrence prepends the same step word to the previous infinite key, without encountering a wrap on that step. By binary search subtract the number below $Q$ on the block cycle and add the number below $Q$ on the true factor. Ties are counted strictly throughout.

There are $O(\lambda)$ pieces and $O(\lambda)$ bands each, with $O(\lambda^2)$ time per band. Thus $C$ takes $O(\lambda^4)$. A source row's own key comes from either a leaf in the local BBWT list or its assigned crossing factor. Taking $C$ of this key gives strict row rank.

## 5. Selecting a key with two searches

Suppose $K$ is the zero-based $j$-th key in the view. For any proposed key $Q$ we can test

$$
Q\le K\quad\Longleftrightarrow\quad C(Q)\le j.
$$

We want the neighbors of this cut in a union of sorted lists. Searching each list independently would repeat many expensive calls to $C$.

**Weighted median search.** In each nonempty remaining list take the midpoint and give it weight equal to the remaining list length. Pick a weighted median $M$ by sorting these representatives. Test it once. If $M\le K$, save it as a possible lower neighbor and discard the prefix through the midpoint in every list whose midpoint is at most $M$. Otherwise save it as a possible upper neighbor and symmetrically discard suffixes from midpoints at least $M$. No discarded key improves on the tested pivot on its side. Keep the greatest saved lower and the least saved upper. At least half the total weight belongs to the affected lists and at least half of each affected list disappears. Thus at most three quarters of the total length remains. This works with ties, empty lists and missing neighbors.

**First search.** Use the whole single-cycle lists of all blocks and the local BBWT lists of blocks with unchanged starts. Extraneous rows are harmless. If $K$ is supplied by an unchanged start, the lower neighbor equals $K$. Otherwise let its start $i$ belong to a piece $[x,y)$. The block-cycle row at $i$ agrees with $K$ for $y-i$ letters. Prefix classes are convex, so at least one of the two neighbors shares these letters.

**Second search.** Include both neighbors when present. For each neighbor and each piece find the progression of starts in each band matching that neighbor through $h$ letters. Use the **true factor** to form the sorted keys along the progression, orienting by the extremes. This includes $K$ by the first search. Each progression can be indexed by arithmetic on its starts without expanding the rows. The greatest admissible key in this second search must be $K$.

There are $O(\lambda^2)$ lists, of total length $O(N)$ since each start belongs to one band per neighbor. There are $O(\lambda)$ rounds. Sorting representatives per round costs $O(\lambda^3\log(2\lambda))$ time, below the $O(\lambda^4)$ rank-test budget. Thus selection takes $O(\lambda^5)$. The returned descriptor may be an equivalent key from a different interval. Its label and both cyclic shifts are nevertheless exact.

## 6. Letter queries and ties

For a selected key $Q$ at position $j$, let $Q^+$ drop the first letter. Let $Q^-$ shift one position backwards on its cycle. The equal-key offset is $j-C(Q)$. Shifting a group gives an entire group, because infinite equal periodic keys have equal predecessors. Stable matching of repeated letters thus gives

$$
\mathrm{LF}(j)=C(Q^-)+j-C(Q),\qquad
\Psi(j)=C(Q^+)+j-C(Q).
$$

Access reads the predecessor. Write $A_c$ for the number of characters strictly below $c$ in the input interval, found by first-letter searches in the block lists. Select occurrence $k$ of $c$ in the output as $\Psi(A_c+k)$, after checking the multiplicity.

For prefix rank before $j$ with key $Q$, one lookup of the eventually periodic probe $cQ$ avoids a binary search on occurrence number:

$$
\operatorname{rank}_c(j)
=C(cQ)-A_c+[\,\text{label}(Q)=c\,]\,(j-C(Q)).
$$

Indeed putting the preceding letter in front of every key permutes the multiset of keys. Of the keys below $cQ$, exactly $A_c$ start with a smaller letter. The rest correspond to rows labelled $c$ with key strictly below $Q$. Add the partial equal-key group. At the full output length return the input multiplicity instead. All letter queries take $O(\lambda^5)$ time.

## 7. Scope and verification

[Online indexing by factor](https://koeppl.github.io/bin/paper/cpm19indexing.pdf#page=3) has a smaller total time in its input model. [Köppl and I, page 4](https://arxiv.org/pdf/2611.02969#page=4) discuss intermediate transforms in batch construction. [Kempa and Kociumaka](https://arxiv.org/abs/2201.01285) already give a polylogarithmic dynamic ordinary suffix array, and [Kociumaka](https://arxiv.org/abs/1601.08051) gives static minimal-suffix queries. The proposed contribution concerns indexed periodic rotations of the current substring's own Lyndon factors under character updates. We make no priority claim for the component techniques. See the [literature log](../../research/log/2026-12-30.md#2202-utc05--online-bbwt-index-at-both-ends) and [earlier static BBWT index](rotation-index.md).

Run `python3 -B BBWT/notes/deque_check.py --extended` and `lake env lean -DwarningAsError=true BBWT/notes/DequeIndex.lean` from the repository root. [Lean](DequeIndex.lean) checks the age-to-gap implication, uniqueness near each end, local pruning safety and contraction, and the counting identity for the strict part of prefix rank. The Lyndon, interval, data structure and algorithm arguments remain hand proofs. No peer review or priority determination is implied.
