# When every choice of one mark per letter works

30 December 2026 · [Extremal theorem](README.md) · [Enumeration](counting.md) · [Recognizer](transversals.py) · [Lean lemmas](Coverage.lean)

A **transversal** chooses one occurrence of each distinct letter. It is an attractor if every nonempty substring has at least one occurrence containing a chosen position. We ask when **all** transversals are attractors.

**Theorem.** Start with the empty word available. Introduce each letter $x$ once, in some order. Its rule creates one new word, using earlier words $U,V$ (possibly empty or equal), by either operation

$$
UxV \qquad\text{or}\qquad U(xU)^p,\quad p\ge2.
$$

Earlier words may be reused. Require that every rule contributes to the final word. These are precisely the words for which every transversal is an attractor. Moreover one can decide membership without searching over orders.

For example, `01020102010` uses the rules $0$, $010$, then $010(2\,010)^2$. All $6\cdot3\cdot2=36$ transversals work. If the least frequency in a single word is $m\ge2$, **there is a unique least frequent letter** $x$, the word is $U(xU)^m$, and all other frequencies are multiples of $m+1$.

## Coverage in a collection of words

Allow a finite collection of blocks. Positions specify a block and an index. Factors cannot cross between blocks. A transversal chooses one position per letter across the entire collection. For a factor $t$ let $C(t)$ be the set of all positions covered by all its copies, taking the union.

Every transversal hits $t$ if and only if $C(t)$ contains the whole position set of some letter. Otherwise choose a position outside $C(t)$ for each letter. Thus every transversal works if and only if the inclusion-minimal nonempty factor coverages are exactly the individual letter classes. This uses the coverage viewpoint of [Faro, Marino and Pavone, §1.4](https://arxiv.org/pdf/2610.10950#page=3). Repeated identical blocks can be merged and empty blocks discarded. For any fixed letter and factor, coverage of every position of the letter is unchanged.

## The least frequent letter forces equal gaps

Assume every transversal works. Pick any letter $x$ of minimum positive frequency $m$, after merging duplicates.

At each occurrence of $x$ read rightward up to the next $x$ or the block end, **excluding** the next $x$. These $m$ strings starting with $x$ have disjoint position sets. They must be identical. Otherwise take a shortest prefix $t$ of one row that is missing as a prefix of some other row. Its one-letter-shorter prefix appears at the start of every row. Every occurrence of $t$ starts at $x$ and stays inside its row, so at most $m-1$ rows supply copies.

Each letter in the common shorter prefix occurs outside $C(t)$ in the failing row. A letter absent from that prefix can be covered only at the last positions of the successful copies, fewer than $m$ positions in all. No letter class is covered, a contradiction. [Lean](Coverage.lean) checks the transversal criterion and this last counting implication, conditional on the positional facts. Reflection gives the corresponding leftward equality.

If each block containing $x$ has only one copy of it, the two equalities make all such blocks identical. Otherwise the common gap between consecutive copies is some $U$. Both the initial and final gaps at every block containing $x$ must equal $U$ by the two equalities. These blocks therefore have form $U(xU)^j$.

The exponents must agree too. A longest such block, considered as a factor, cannot occur in a shorter one. Every letter of it occurs in the shorter one, so its coverage could contain no entire letter class. Consequently **only one distinct block contains $x$**. For $m\ge2$ that block is $U(xU)^m$.

## Exact reduction and reconstruction

For $m=1$ split the unique block at $x$ into two parts. For $m\ge2$ replace $U(xU)^m$ by $U$. Merge duplicates and discard empty blocks. Factors avoiding $x$ have the same coverage criterion in the new collection, since the replacement just separates the pieces and coalesces equal copies.

Conversely, assuming the specified form, every factor containing $x$ can use **any** marked copy of $x$. This is automatic for $m=1$. Otherwise if the query contains $h$ copies of $x$, its first and last fragments fit in the two flanking copies of $U$. It can use every consecutive group of $h$ copies of $x$, one of which contains the mark. Thus each reduction preserves the property in both directions. Failure of either form certifies rejection. The [algorithm](transversals.py) repeats until no blocks remain and takes $O(kn)$ time for $k$ letters and length $n$ under the usual expected constant-time hashing model for individual letters. Each pass handles at most the original total length.

Recording the reductions and reading them backward gives the displayed rules. For the converse with arbitrary reuse, take any factor of the final word and descend the construction into a child as long as it avoids the letter introduced at the current rule. At the stopping rule the factor contains the introduced letter and can hit any of its positions there. Every position of that letter in the final word is inside a copy of the same rule, so any mark of that letter works. This proves the theorem.

In a single word with minimum frequency $m\ge2$, all other letters lie in $U$, which occurs in $m+1$ disjoint copies filling the remaining positions. This proves the frequency assertion.

## Faster recognition

[The accelerated implementation](fast.py) takes $O(n\log n)$ expected time and $O(n\log n)$ space without assuming a fixed alphabet. It uses exact comparisons. It assumes the usual hash-table cost model, including constant expected cost for individual letter keys.

1. Store a rank for every substring of power-of-two length by interning the ordered pair of ranks of its two halves. By induction the ranks are equal exactly for equal substrings of the same length. For any interval take the largest such length that fits. The prefix and suffix of this length together cover the whole interval. Their ranks and the interval length form a constant-size equality key.
2. Keep the active distinct blocks as intervals in the original word, keyed as above. Track their positions in an owner array. Maintain letter counts in a minimum heap, ignoring obsolete entries. A deleted position is marked inactive and its letter count updated only once. The original list of positions of a letter is scanned only when it is selected for elimination. These scans total $O(n)$. They also supply the cuts for checking repeated gaps.
3. For a repeated separator, keep only the first gap and discard the rest of the block. When splitting at a singleton, reuse the old owner for the larger piece. Relabel only the smaller piece. Discard any duplicate by equality key. Each position changes owners at most logarithmically often because its block length at least halves on each relabeling. Equal blocks may retain either representative.

Thus the heap and rank preparation take $O(n\log n)$ expected time, and the total remaining work is within the same bound.

## Checks and limits

Run `python3 -B Transversals/check.py --extended`. The program generates words independently by the forward rules and compares the sets with direct substring tests and the recognizer. The [research log](../research/log/2026-12-30.md) records the ranges and the priority search. The structural reduction and grammar equivalence are hand proofs with local Lean checks.
