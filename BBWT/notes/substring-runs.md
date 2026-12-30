# Run counts for the transform of any substring

30 December 2026 · [Python](substring_runs.py) · [Checks](substring_runs_check.py) · [Lean core](SubstringRuns.lean) · [Log and priority review](../../research/log/2026-12-30.md#2002-utc05--substring-run-counts)

**31 December follow-up.** The [algebraic grid](algebra-grid.md) gives a faster construction for arbitrary substrings. The Python sentinel mode reserves `None` for the terminal symbol and now rejects it in the input.

**Question.** Preprocess a text $T$. Given any nonempty interval $[l,r)$, how many maximal equal-letter runs are in the transform of $T[l:r]$? Each interval gets its own transform. Count runs linearly, including any sentinel, with no merging of the first and last runs.

**Proposed theorem.** Write $n=|T|\ge 1$, $m=r-l$ and $L_u=\log_2(2u)$. A deterministic index for each of the following conventions takes $O(n^{3/2}L_n^2)$ preprocessing time and $O(nL_n^4)$ words. It gives these worst-case query bounds.

| Mode | Rows | Query time |
| --- | --- | ---: |
| `bbwt` | Infinite periodic rotations of the nonincreasing Lyndon factors | $O(\sqrt m\,L_m^5)$ |
| `circular` | Rotations of the substring itself | $O(\sqrt m\,L_m^4)$ |
| `sentinel` | Rotations after appending one new least letter | $O(\sqrt m\,L_m^4)$ |

The model allows constant-time letter comparisons and arithmetic on word-sized indices and counts. Use $O(\log(2n))$-bit words. The index trades preprocessing for repeated queries. The Python implementation favors straightforward verification. No practical speedup is claimed.

```python
from substring_runs import RunIndex, batch

assert [RunIndex("abacabad", mode).count(1, 5)
        for mode in ("bbwt", "circular", "sentinel")] == [4, 3, 5]
assert batch("banana", [(0, 6), (1, 5), (0, 5)]) == [4, 2, 3]
```

**Closest precedent.** For sentinel BWT, [Babenko, Gawrychowski, Kociumaka and Starikovskaya, §§3.5.2–3.5.3](https://arxiv.org/pdf/1408.6182#page=25) already report the entire run-length encoding of any substring in $O(s\log(2m))$ time for $s$ output runs. That can be much faster when $s$ is small. Here the answer is one integer and the bound is independent of $s$, even for $s=\Theta(m)$. Substring compression and the idea of using overlapping scales have clear precedents in that paper.

The main idea is to keep **one number per sampled rectangle**. The transform it describes may use the wrong cycles. We identify a small set of rows whose removal leaves exactly the same letter sequence in the sample and in the requested transform. Once that is proved, only neighbors of the gaps where rows are inserted matter.

## 1. A catalog of temporary rows

First work in one window of length $N$ and put $L=L_N$. Let $B,D$ be positive integers, both $\lceil\sqrt N\rceil$ by default. A row $(i,a,b)$ has the infinite key $(T[i:b]T[a:i])^\omega$ and emits the predecessor of $i$ inside that cycle. Its context is the first $D$ letters of the key. Use window-relative coordinates throughout.

At cut $t$ take one row per position $i\ge t$. The default is the **raw** row $(i,0,N)$. For the two ordinary BWT modes keep these rows. For BBWT use the [suffix lifetime lemma](rotation-index.md#1-compressing-the-collection-of-suffix-factorizations). A factor $[a,b)$ in the Lyndon factorization of $T[t:N]$ has a consecutive lifetime of cuts ending at $a$ inclusive. Store every row of this factor if its length is at most its lifetime length, and use those rows in place of the raw ones throughout its lifetime. Otherwise defer the factor and keep its raw rows.

The lemma bounds the total stored length by $N\lfloor\log_2(N+1)\rfloor$ and the deferred factor count at any cut by $O(L)$. Split each position's raw lifetime $[0,i+1)$ around its disjoint stored lifetimes. We get $M=O(NL)$ records, each with a cut interval, a source position and a row. At each cut, every eligible position has exactly one record. Sort them by context, then letter, then stable record ID. [Periodic comparison](optimal.md#3-strict-rank-among-the-rotations-of-one-interval) takes $O(L)$ time. Keep a second list per position ordered by lifetime start for lookup.

At a cut $t>0$ the cost of the step from $t-1$ is one plus the number of positions listed at births and deaths of stored factors. Include repeated entries. The total is $O(NL)$, or $O(N)$ for ordinary BWT. Sample cut zero. Whenever adding a step would exceed $B$, sample its destination and reset the accumulated cost to zero. A crossing step may be arbitrarily expensive. Each new sample pays for more than $B$ disjoint units of cost including that step. There are $O(1+NL/B)$ samples. For any $l$, the steps from its preceding sample $s\le l$ through $l$ cost at most $B$.

## 2. What to save at a sample

For each sampled $s$, use the rows active at $s$, sorted in catalog order. Insert them in **source** order into a temporary segment tree on catalog coordinates. A node stores the letter run count and boundary letters, so merging subtracts one exactly at equal boundaries. At each positive multiple $R$ of $B$ up to $N$, and at $N$, save the count for the positions in $[s,R)$. Treat $R\le s$ as empty. Discard the temporary tree.

For the entire suffix at $s$ also list the positions whose letters differ from the upper median letter of their context, in the order by letter. Keep this one list for all right endpoints.

**Why this list is short.** The active rows may be fragments of cycles, so the cyclic halving argument cannot be applied directly. Enlarge them to a multiset of **complete cycles** by including the whole raw window once and each active stored cycle once. This has at most $2N$ rows. By the [context lemma](optimal.md#2-few-rows-need-exact-ranks), the best constant letter per context makes at most $2N\log_2(2N)/(D+1)$ errors on this multiset. Restrict its predictions to the sampled suffix. Its optimum is at least as good. On this restriction a median makes at most twice the optimum number of errors since any strict majority is a median. Hence the saved list has size $O(NL/(D+1))$. Restricting this same list to a shorter prefix still leaves a single letter per context among survivors.

### Rank and select shared by the grid

Use a segment tree over cut times. Send each record to the $O(L)$ disjoint canonical nodes of its lifetime. At each node insert its records in source order into a persistent frequency tree over the global catalog coordinates. Copy only the search path and retain each prefix root. This costs $O(NL^3)$ words and time after sorting.

At $(s,R)$, follow the path to $s$. At each node take the root immediately before source position $R$ by binary search. The resulting $O(L)$ trees contain each sampled row with source below $R$ exactly once. Their coordinates agree. Summing left counts during a simultaneous descent therefore gives the rank of a given active record, or selects a record by rank, in $O(L^2)$ time. This avoids keeping an entire persistent index per sampled start.

## 3. Delete down to a common word

For $[l,r)$ choose $s$ as above and round $r$ up to the nearest sampled end $R$. Mark these positions in $[s,R)$.

1. Mark the fringes $[s,l)$ and $[r,R)$.
2. Inside $[l,r)$ mark the saved nonmedian positions and all sites mentioned by steps from $s$ to $l$.
3. For each block specified below, mark its **first** position and its last $\min(D-1,\text{length})$ positions. Deduplicate all marks.

For circular and sentinel BWT there is just one block $[l,r)$. For BBWT find the factor $[x,y)$ containing $r-1$ in the suffix factorization at $l$. Use every deferred factor before $x$ and each power group of the factorization of $T[x:r]$ as blocks. By the [clipped factor proof](rotation-index.md#2-cutting-the-last-factor), all factors before $x$ are unchanged and there are $O(L)$ power groups, retrievable in $O(L^4)$ time. A group $v^e$ behaves exactly like one cycle of length $e|v|$ for each row's key and emitted letter. Thus thousands of identical copies can cost just one boundary.

**Claim.** Deleting all marked rows in the sample and the corresponding rows in the query leaves the same word of letters. For sentinel BWT also delete the extra row starting at the sentinel.

Indeed, unmarked positions have unchanged temporary descriptors from $s$ to $l$. Whole stored factors before $x$ have exact descriptors. In each remaining block $[a,b)$, an unmarked $i$ satisfies $a<i$ and $i+D\le b$. The predecessor and the context lie entirely inside the block. The old row is either raw or comes from the full enclosing factor, so these observed letters agree. This reasoning also applies before a new sentinel. The true order respects all strict context inequalities. Within each surviving context all letters agree by step 2. Positions may change order, but the letter sequence is identical.

In total at most $O(B+DL+NL/(D+1))$ positions are marked, with $D$ replacing $DL$ for the ordinary modes.

## 4. Count by changing gaps

Number a gap by the number of residual letters preceding it. Compute two sorted lists of insertions into the common residual word.

* For the sample, sort the marked rows by their zero-based catalog ranks **within the rectangle**. The $j$-th deletion with rank $p$ goes in gap $p-j$, numbering deletions from zero. Let $G$ be the resulting sorted list of gaps. To read residual letter $k$, select sample letter $k+|\{g\in G:g\le k\}|$. This skips exactly the deleted rows preceding that survivor.
* For the query, use the actual letter and **strict** rank of each marked row inside $[l,r)$. For a group of equal ranks $p$ beginning at list index $j$, put the entire group in gap $p-j$. Exactly $j$ marked keys are strictly smaller. Place the group before any tied survivors. Equal periodic keys emit identical letters, as seen at the end of a shared multiple of their periods.

For a nonempty inserted block, add the unequal adjacencies inside the block and across its two present boundaries. Subtract the old unequal adjacency if both neighbors exist. Add one once if an empty word becomes nonempty. Call this change $\Delta$. The answer is

$$\mathrm{sampleCount}-\Delta_{\rm sample}+\Delta_{\rm query}.$$

Different gaps replace disjoint edges even if they share an endpoint. Only two residual letters per occupied gap ever need retrieval. [Lean](SubstringRuns.lean) checks the identity for two arbitrary lists of insertion blocks over the same surviving letters.

### Exact ranks for each convention

Use [substring strict row rank](rotation-index.md#2-cutting-the-last-factor) for BBWT in $O(L^4)$ time per row and [one-interval periodic rank](optimal.md#3-strict-rank-among-the-rotations-of-one-interval) in $O(L^3)$ for circular BWT. Always obtain the current row at the source position. The sampled key can be wrong past depth $D$.

For sentinel BWT add the sentinel row at rank zero emitting $T[r-1]$. Position $l$ emits the sentinel. Every other original position emits its ordinary predecessor. An original position $i$ has rank one plus the rank of $Q=T[i:r]$ among the nonempty suffixes of $T[l:r]$.

Here is the elementary $O(L^3)$ implementation of finite rank. Count starts $j\in[l,r)$ with $T[j:N]<Q$ by suffix-array search and rectangle counting. Truncating at $r$ can change this comparison only if $j>i$ and $T[j:r]$ is a proper prefix of $Q$. For each dyadic band $h\le r-j<2h$ of these shorter candidates, collect the starts matching the first $h$ letters of $Q$ by a suffix-array interval and range counting. This includes all possible changes. As in the [periodic rank proof](optimal.md#where-a-wrap-can-change-the-answer), the matching starts form an arithmetic progression in this short window, determined by count and extremes. At successive starts from right to left one prepends the same word, both for the raw suffixes and for the truncated suffixes. Each sequence is monotone in its own direction, by comparing the first pair and prepending the same word again. Subtract the raw contribution and add the truncated one by binary searches. Each band costs $O(L^2)$ including the substring comparisons. Finite substring suffix rank itself is well studied. [Babenko et al., Theorem 3.3](https://www.mimuw.edu.pl/~kociumaka/files/soda2015b.pdf#page=14) already give $O(\log N)$ queries.

## 5. Costs

In one window the [underlying index](rotation-index.md) and shared rank trees cost $O(NL^3)$ time and space. Each sample takes $O(NL)$ time, including initializing a temporary tree on $M$ slots, inserting at most $N$ rows and sorting those coordinates for the median scan. The retained grid and lists use

$$O\left((1+NL/B)(1+N/B+NL/(D+1))\right)$$

words. With the default $B,D$, the whole window takes $O(N^{3/2}L^2)$ preprocessing time and $O(NL^3)$ words. There are $O(\sqrt N L)$ marked positions. Sorting them, recovering the exact ranks, and consulting the shared trees take $O(\sqrt N L^5)$ time for BBWT or $O(\sqrt N L^4)$ for either ordinary convention. The temporary lists fit in the stated space.

For each power of two $w$ through the first one at least $n$, build windows $[jw,\min(n,(j+2)w))$ for $0\le jw<n$. Choose the least $w\ge m$ and $j=\lfloor l/w\rfloor$. This window contains the query and has length at most $4m$. Each scale covers at most $2n$ positions with multiplicity. Space sums over $O(L_n)$ scales. Time sums geometrically as $O(n L_n^2\sum_w\sqrt w)$. This proves the claimed online bounds.

**Batch variant.** For $q\ge1$ queries, use one whole-text window and $B=\max(1,\lfloor n/\lceil\sqrt{\min(n,q)}\rceil\rfloor)$ with unchanged $D$. Now $B=\Omega(\sqrt n)$ and there are $O(\sqrt{\min(n,q)}L_n)$ samples. Total time is $O(nL_n^3+n\sqrt q\,L_n^4+q\sqrt n\,L_n^5)$ with $O(nL_n^3+q)$ words, directly from the mark bound and the $O(L_n^4)$ cost per changed row. Repeated queries are allowed. With word-size addressing, either take a polynomial number of queries or stream the requests and answers using only the saturated count $\min(n,q)$ to set the budget. A single query may be cheaper by direct construction.

## Evidence and limits

Run these commands from the repository root with Python 3 and Lean 4.19.

```sh
python3 -B BBWT/notes/substring_runs_check.py --extended
lake env lean -t0 -DwarningAsError=true BBWT/notes/SubstringRuns.lean
```

The [tests](substring_runs_check.py) compare with explicit transforms, exercise very large and very small sampling budgets and context depths, inspect the rank and select structures and test gap changes for every deletion mask on short binary words. Lean checks the transfer identity, sample budget, boundary arithmetic and window containment. The data structures, rank algorithms and time estimates rely on hand proofs. The [dated review](../../research/log/2026-12-30.md#2002-utc05--substring-run-counts) records overlaps and unresolved priority. This is a proposed extension of the [earlier substring index](https://github.com/stoniah/parry-string-attractors/commit/236b49d47e2304fcccec396a270dfaff48bc0cc1).
