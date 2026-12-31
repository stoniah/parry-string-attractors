# All smallest string attractors of every period-doubling prefix

Research note, 30 December 2026. [Lean proof](../PeriodDoubling.lean) · [Enumeration and automaton comparison](check.py) · [Research log](../research/log/2026-12-30.md)

Let $D=0100010101000100\cdots$ be the fixed point starting in $0$ of $0\mapsto01,\ 1\mapsto00$. Positions start at **one**. A string attractor marks positions so that every distinct nonempty factor has at least one occurrence meeting a mark.

The set of all smallest pairs is already known by a finite automaton. We give a six-row arithmetic description, a proof by halving the prefix, and a Lean formalization. There are never more than six smallest pairs.

## The formula

**Theorem.** For $n\ge2$ the smallest attractors of $D[1..n]$ have two marks. They are exactly the following pairs $(i k,j k)$, where $k$ runs over $1,2,4,8,\ldots$ and the endpoints are inclusive.

| Pair | Condition on $2(n+1)$ |
|---|---|
| $(3k,6k)$ | $14k\le 2(n+1)\le24k$ |
| $(2k,3k)$ | $8k\le 2(n+1)\le12k$ |
| $(k,2k)$ | $5k\le 2(n+1)\le8k$ |
| $(2k,5k)$ | $12k\le 2(n+1)\le16k$ |
| $(5k,10k)$ | $26k\le 2(n+1)\le32k$ |
| $(6k,11k)$ | $28k\le 2(n+1)\le32k$ |

For $n=1$ the only smallest attractor is the singleton $\{1\}$.

To list all pairs, in each row with lower coefficient $L$ take the largest power of two at most $2(n+1)/L$, if any. Test its upper bound. The upper coefficient is strictly less than $2L$, so no other scale in that row can work. Equivalently, given a pair, divide both coordinates by two until at least one is odd. The resulting pair must be one of the six seeds in the table. This also proves uniqueness of its row and scale.

At length 15 the six pairs are $(4,8),(4,10),(5,10),(6,11),(6,12),(8,12)$. Appending the sixteenth symbol leaves just $(6,12),(8,12)$.

**Corollary.** Six pairs occur exactly at $n=2^s-1$ with $s\ge4$. For necessity let $h$ be the scale in the last row, giving $28h\le 2(n+1)\le32h$. The second row requires a power of two between $2(n+1)/12$ and $2(n+1)/8$. The only possibility is $4h$, which requires $2(n+1)=32h$. Conversely at that endpoint the six scales in table order are $2h,4h,4h,2h,h,h$.

## Proof by halving

Write $A(n)$ for all increasing pairs of positions that attract the prefix of length $n$. Both symbols occur for $n\ge2$, so an attracting pair necessarily marks one of each and is smallest. Existence also follows from the table. The second and fourth rows together cover $8k\le2(n+1)\le16k$ at every dyadic scale, and the third row covers $n=2$.

### Why the marks must be even

We have $D[2i-1]=0$ and $D[2i]=1-D[i]$. Thus there is no $11$, and every occurrence of $000$ starts at an odd position. A start at an even position would require two consecutive ones in the shorter word. In particular there is no $0000$.

For $n\ge16$, suppose the zero mark $x$ is odd. It must hit $000$, so it is the first or the last zero of a triple. Let $y$ mark a one. The first 16 symbols contain each of
$000,001,100,10101,10100,00101,00100$.
This list is closed under reversal, so we may read the word in the direction in which $x$ is the first zero of the triple.

* The mark $x$ cannot hit $001$. Thus $y$ has two preceding zeros.
* The mark $x$ cannot hit $10101$ either. Its occurrence through $y$ must start there, since $y$ has two preceding zeros.
* Now $y$ cannot hit $10100$ or $00100$. In the former it would have to be the first letter, where $10101$ is already forced. In the latter the letter two places past $y$ would have to be zero.
* Both factors must therefore meet $x$. In either one $x$ must start the final two zeros. The three letters immediately before $x$ would have to be both $101$ and $001$.

This contradiction proves that both marks are even.

### The recurrence

For $n\ge16$ we claim

$$
A(n)=2\left(A(\lfloor n/2\rfloor)\cap A(\lfloor(n-1)/2\rfloor)\right),
$$

where doubling acts on both positions. Put $m=\lfloor n/2\rfloor$ and $m'=\lfloor(n-1)/2\rfloor$. The distinction between $m$ and $m'$ records whether there is room for a trailing zero.

**Projection.** Suppose $(2a,2b)$ attracts the length-$n$ prefix. To check a factor of the length-$m$ prefix, take its substitution image. For a factor of the length-$m'$ prefix take the image followed by the next zero. If the factor contains a zero, its image contains a one, so every occurrence of the chosen image has its start aligned to an odd position. The attracting occurrence projects onto an occurrence meeting $a$ or $b$ by reading and complementing its even positions. The optional trailing zero cannot contain an even mark. When required, that zero ensures the projected occurrence ends by $m'$.

The only nonempty factor containing no zero is $1$. Take an occurrence of $000$ meeting an even mark. Its middle position is the mark and projects to a one. The final zero ensures this works even for $m'$. This also forces both projected marks inside each shorter prefix, since we have covered both singleton factors.

**Lifting.** Conversely let $(a,b)$ attract both shorter prefixes. For a factor in the original prefix, read its even positions and complement them. If the list is nonempty, it is a factor of the length-$m$ prefix. If the original occurrence ends at an odd position, use the length-$m'$ prefix instead. Lift an attracting occurrence by reinserting the intervening zeros and restoring the original end parities. The optional leading zero always fits. A trailing zero fits by the choice of $m'$. The lifted occurrence meets $2a$ or $2b$. The only missing case is a singleton at an odd position, necessarily zero. A projected mark on a one provides a marked zero upstairs.

### Solving the recurrence

For $2\le n\le15$ direct factor checks give the table. For a short reproducible base calculation, enumerate the pairs $a<b\le n$ and the intervals $[r,s]\subseteq[1,n]$. For every interval compare its word with each equal-length interval meeting $a$ or $b$. Retain the pair if every word finds a match. Both the Lean proof and the [Python check](check.py) perform finite checks independently.

At $n\ge16$ each row requires $k\ge2$, so it gives even coordinates. Halving them gives the same row at scale $k/2$. For odd $n=2m+1$ the inequalities simply halve. For even $n=2m$ the parent interval must contain both $2m$ and $2m+2$ to work at lengths $m-1$ and $m$. The original row condition after division by two asks that it contain $2m+1$. These tests agree because the parent endpoints are even, except for the third row at parent scale one, whose upper endpoint 8 is already too small. Uniqueness of the row and scale ensures that the shorter tests concern the same interval. Induction proves the theorem.

## Verification

The [Lean 4.19 proof](../PeriodDoubling.lean) reuses the definitions of factors and attractors from [TwoMarks.lean](../TwoMarks.lean). Its equations for the zero-based stream specify the same fixed point. The declaration `PeriodDoubling.characterize` equates the attractor predicate on an increasing pair with the six-row test. `PeriodDoubling.minimumTwo` establishes minimality and existence. The maximum-count corollary above is a hand deduction.

For the local parity step Lean enumerates 512 possible assignments to the unknown bits in two nine-position neighborhoods, one about an odd mark and one about an even mark. No assignment covers even the factors of length at most five in the first 16 symbols. Endpoints are padded, which can only add apparent coverage. This check and the short-prefix base cases use kernel reduction. The three main axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

From the repository root run

~~~sh
lake build
lake env lean -t0 -DwarningAsError=true PeriodDoubling.lean
python3 -B PeriodDoubling/check.py
~~~

### Independent comparison with the published automaton

The [published Walnut file](https://github.com/hdbn/allstringattractors/blob/e15f617ce4ab9d74aea3cbd2c7ebcbcc57def8b3/automata/pdfa2.txt) accepts triples $(x,y,n)$ with **zero-based** marks in increasing order. The optional check compares **all** lengths. Save that file without changing line endings and pass it to the script, which checks its SHA-256 digest.

~~~sh
python3 -B PeriodDoubling/check.py --walnut pdfa2.txt
~~~

The script reads binary triples low bit first. It traverses the published machine backwards from the set of accepting states, testing for membership of its original start state. In parallel it guesses a row $(i,j,L,H)$ and a single set bit of $k$. It tracks the carries for

$$
x+1-ik=0,\qquad y+1-jk=0,\qquad
2n+2-Lk\ge0,\qquad Hk-2n-2\ge0.
$$

At each bit the two equalities must have even partial sums. Divide all four updated carries by two with floor rounding. Final equality carries must vanish and inequality carries must be nonnegative. One set bit must have been used. No larger scale is needed since $j\ge2$ and $jk=y+1$. This construction also handles zero padding. Breadth-first search checks agreement at all 82 reachable product states and explores all eight outgoing symbols from each.

## A limitation for internal factors

The factor $D[48..64]=00100010101000100$ needs three marks. The relative positions $1,7,12$ work. The [small checker](check.py) compares the set of all distinct factors against those hit by each of the 136 pairs, and separately checks the displayed triple. A second test intersects bit sets of possible marks. The [follow-up proof](factors.md) formalizes this example in Lean and proves that three always suffice for arbitrary factors.

## Priority and scope

[Schaeffer and Shallit, Section 3](https://arxiv.org/abs/2012.06840) proved the minimum size and computed the 14-state automaton for all pairs. [Banbara et al., CPM 2026](https://doi.org/10.4230/LIPIcs.CPM.2026.33) give an explicit description at lengths that are powers of two. Their [expanded paper, Appendix A](https://arxiv.org/pdf/2602.16152v3#page=21) describes the arbitrary-prefix automaton and their [repository](https://github.com/hdbn/allstringattractors/tree/e15f617ce4ab9d74aea3cbd2c7ebcbcc57def8b3) supplies its transitions.

The [priority audit](../Audit2026/pd-priority.md) derives the six rows directly from 31 accepting paths after removing loops from the published machine. We present the formula as an explicit evaluation of that known relation. The halving proof and formal verification give a separate derivation. The [research log](../research/log/2026-12-30.md) records the searches and limitations. These results concern prefixes. The [classification for internal factors](factors.md) uses both endpoint conditions. The corresponding bidirectional macro scheme questions remain separate problems here.
