# Minimum string attractors of arbitrary period-doubling factors

30 December 2026 · [Lean proof of the sharp bound](Factors.lean) · [Finite proof and algorithms](factors.py) · [Lean projection](Projection.lean) · [Pair distribution and sliding windows](spectrum.md) · [Research log](../research/log/2026-12-30.md)

Write $D=0100010101000100\cdots$ for the fixed point of $0\mapsto01,\ 1\mapsto00$, indexed from one. A string attractor of a finite word marks positions so that each distinct nonempty substring has some occurrence containing a mark. Write $\gamma$ for the minimum number of marks.

**Theorem 1.** Every nonempty factor of $D$ has $\gamma\le 3$. The bound is sharp. In fact one set of at most three positions works simultaneously for the word and for each word obtained by deleting the first letter, the last letter, or both. Ignore marks outside the interval under consideration.

**Theorem 2.** A unary factor has $\gamma=1$. All other factors have $\gamma=2$ except for the following precisely specified family, which has $\gamma=3$. For $n\ge16$ choose the unique power of two $h$ with $16h\le n<32h$. For a factor $D[L..R]$ of length $n$, form

$$
Q=D[\lceil L/h\rceil..\lfloor R/h\rfloor].
$$

Optionally delete its first letter if $h$ does not divide $L-1$, and independently its last letter if $h$ does not divide $R+1$. The factor needs three marks exactly when **some** permitted choice, including no deletions, gives a row of this table.

| Length | Word | Example start in $D$ |
|---|---|---|
| 17 | `00100010101000100` | 48 |
| 17 | `10100010001000101` | 8 |
| 21 | `101010001000100010101` | 6 |
| 25 | `0010001000101010001000100` | 44 |

There are at most **44** distinct minimum two-element attractors of any factor. This is attained at exactly one distinct word per length $32h-1$, for every dyadic $h\ge1$, and at no other lengths.

**Theorem 3.** For $n<16$ no factor needs three marks. For $n\ge16$ put $T_h(t)=\max(0,\min(t+1,4h-3-t))$. The number of **distinct** length-$n$ factors with $\gamma=3$ is

$$
2T_h(n-16h-1)+T_h(n-20h-1)+T_h(n-24h-1).
$$

For example, there are two such words at length 17, none at 18, one at 21 and six at 35. Over $16h\le n<32h$ there are $4(2h-1)^2$ such words in total.

## Proof of Theorem 1

We have $D[2i-1]=0$ and $D[2i]=1-D[i]$, or equivalently $D[i]=v_2(i)\bmod 2$. There is no $11$. Every $000$ starts at an odd position, since an even start would give $11$ after halving and complementing the even positions. Thus there is no $0000$.

For an interval $I=[L,R]$ and flags $A,B\in\{0,1\}$ call a set of positions in $I$ **shared** if it attracts each $[L+a,R-b]$ with $0\le a\le A,\ 0\le b\le B$. Each interval is tested separately, with marks in absolute coordinates. The ordinary problem has flags $(0,0)$.

### Lifting shared marks

Let $n\ge10$. Read the even positions of $I$, complement their letters and divide their indices by two. This gives the parent interval

$$
J=[\lceil L/2\rceil,\lfloor R/2\rfloor],\qquad
A'=A\lor [L\text{ even}],\quad B'=B\lor [R\text{ even}].
$$

Any shared set on $J$ with these flags lifts to a shared set on $I$ by doubling all positions.

Indeed, fix an allowed child interval $[s,t]$ and a substring occurrence inside it. If the occurrence meets an even position, let $d,e$ indicate whether it starts and ends, respectively, at odd positions. Its projection lies in

$$
[\lceil (s+d)/2\rceil,\lfloor (t-e)/2\rfloor].
$$

This is an allowed trim of $J$. Each endpoint moves at most one place, and if $L$ is odd and $A=0$, the left endpoint cannot move at all. The right endpoint behaves symmetrically. Choose a marked occurrence of the projection there. Reinsert the fixed intervening zeros and the $d,e$ outer zeros after complementing the letters back. The interval ensures room for them, and a doubled mark hits the resulting occurrence.

The remaining case is a singleton zero at an odd position. The chosen child interval has length at least eight, so its even positions project to at least four consecutive letters. They contain a one. A marked occurrence of that one lifts to a marked zero.

With both flags set, the parent also has both flags set. Strong induction now reduces the bound to lengths 1 through 9. For each length and start parity take all binary fillings of the even absolute positions, fixing odd positions at zero. Try each triple from the short list `menu` in [Factors.lean](Factors.lean), allowing repeats. For every occurrence require an equal occurrence meeting a mark and avoiding each endpoint avoided by the original. This is equivalent to passing all four tests, by taking the smallest allowed interval containing the original occurrence. Lean checks the finite cases by kernel reduction in `baseOdd` and `baseEven`.

For sharpness take the first row of the table. The occurrences of `001000`, `101` and `000100` are confined, respectively, to relative intervals $[1,6]$, $[7,11]$ and $[12,17]$. These are disjoint, so three marks are necessary. Positions $1,7,12$ suffice.

## Proof of Theorem 2

### Every shared pair projects when the length is at least 32

Each of the 48 distinct length-32 factors contains all seven words
`000`, `001`, `100`, `10101`, `10100`, `00101`, `00100` (finite check below). The [parity argument for prefixes](README.md#why-the-marks-must-be-even) now applies to the whole interval. To recall it, a pair must mark a zero and a one. If the zero mark were odd it would have to be an end of a zero triple. Read in the direction in which it begins the triple, possible since the list is closed under reversal. The one mark must then meet both `001` and `10101`, hence has two preceding zeros and starts `10101`. It cannot meet `10100` or `00100`. In each of these the zero mark would have to start the final two zeros, forcing incompatible preceding triples. Thus both marks are even.

Take any allowed trim of $J$ and any substring there containing a zero. Lift its letters to complemented bits at even positions separated by zeros. If the left parent endpoint was deleted, prepend a zero and take the child interval to start at the first even position of $I$. This is allowed because either $L$ is even or $A=1$. The prepended zero fits because the first parent position was excluded. With no left deletion use $L$ and no prepended zero. Use the symmetric rule on the right.

The constructed substring contains a one, so every occurrence has the same parity alignment. In a marked occurrence inside the chosen child interval the outer zeros enforce the requested exclusions and the even mark projects into the substring. The only other parent substring is `1`. Choose an occurrence strictly inside the trimmed parent, possible since that interval has length at least 14 and every four consecutive letters contain a one. This leaves room to lift it with a zero on **both** sides in the chosen child interval. Every occurrence of the resulting `000` starts odd, so a marked occurrence projects via its middle position to a marked one satisfying both exclusions.

Together with lifting this gives equality of the child pair set with twice the shared parent pair set, in absolute indices. The parity step only used the untrimmed interval.

### Stopping and checking the finite cases

Iterate from flags $(0,0)$ for $\log_2 h$ steps. Before each step the length is at least 32. The final length is between 16 and 32. The left flag stays zero exactly when all earlier left endpoints are odd, equivalently $L\equiv1\pmod h$. The right flag stays zero exactly when $R\equiv-1\pmod h$. Indeed these parity tests inspect the low bits of $L-1$ and $R$ respectively.

For completeness the following finite lemma is proved by exhaustive computation in [factors.py](factors.py), function `finite_proof`.

* Generate all words of length $m$ by taking the substitution images of `01`, `10`, `00` at block length the least power of two at least $m$. Use every start within the first block. The three pairs occur at positions 1, 2 and 3, and every window spans at most two blocks, giving both inclusions.
* Check the seven words above at length 32. For each table row $w$ check that the only two-sided extension by one letter each way is $0w0$. No row starts the infinite word.
* For lengths 2 through 15 test the ordinary problem. For lengths 16 through 32 test all four flag settings. For each trim and each distinct substring, union the positions of all its occurrences within that trim. Keep exactly the pairs meeting every such union. Over 833 words and 2,765 tests, 36 tests admit no pair, exactly those with a permitted trim equal to a table row. A second procedure assigns each position the set of tests on substrings it satisfies and checks every pair by union.
* The only case with at least 44 pairs is `0100010101000101010001010100010` with neither deletion allowed. It has 44 and occurs at position 17.

For a nonunary word a pair is automatically minimum if it attracts. This proves the classification by Theorem 1. Equality at 44 requires the 31-letter word above and both flags zero, hence exactly $h-1$ letters on each side of its sampled positions. These letters are determined by their residues modulo $h$, since away from multiples of $h$ the valuation is fixed. This gives a unique word of length $32h-1$, realized starting at $16h+1$.

## Proof of Theorem 3

Fix a table row of length $c$. The interval between its first and last sampled positions, inclusive, has length $(c-1)h+1$. Let $x,y$ be the numbers of additional letters on its left and right. Without deleting the first sample, $0\le x\le h-1$. With a deletion, $h\le x\le 2h-2$, since the last possible remainder $h-1$ would disable the deletion. The same ranges apply to $y$.

Every such choice occurs. Use the occurrence in the table, take the indicated multiples of $h$, and extend by $x,y$. There is enough room on the left. The resulting word is fixed by the choice. At multiples of $h$ we read the row, with its forced zero neighbors if needed, complemented $\log_2 h$ times. Between multiples the residues determine the letters.

Conversely, from the word recover its starting parity using any one, then project and repeat at every level before stopping. This recovers the start modulo $h$ and the word $Q$. Its length determines $c$, since the ranges $[c,c+2]$ are disjoint for distinct row lengths. For length $c+1$ the only possible ambiguity is which end to drop. Every occurrence of every row starts at an even absolute position, by the example starts and the parity of any one in the row. Hence rows cannot start at adjacent positions. We have recovered the row and both deletions, and thus $x,y$.

Counting splits of $t=n-(c-1)h-1$ into $x,y\in[0,2h-2]$ gives $T_h(t)$. Summing over the four rows proves the formula. Each row contributes $(2h-1)^2$ words across the block of lengths.

## Verification and scope

Run from the repository root with Lean 4.19 and Python 3.11 or later.

```sh
sh check.sh
python3 -B PeriodDoubling/factors.py --independent --through 128
```

Lean proves Theorem 1 in `PeriodDoubling.Factors.sharedThree`, `three` and `sharp`. The latter two use lists of marks, where repetitions can be discarded. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The [formal projection](Projection.lean) added on 31 December proves both directions of the one-step equivalence with both flags (`PeriodDoubling.Projection.halving`). A direct parity check avoids the length-32 factor table. Each interval of length at least 32 contains the first 15 letters in an aligned block. It also contains `00100`, beginning or ending at a position congruent to 16 modulo 32. This supplies every needed prefix test of length at most five. The threshold is sharp. At length 31 the factor starting at 17 has the relative pair (5,10) with odd first absolute mark.

Iteration, the finite classification and the distinct-word count in Theorems 2 and 3 remain hand arguments with a Python step. See [the audit](../Audit2026/period.md) for reproduction. Both pair and size queries take constant arithmetic given bit length, shifts and division with words large enough for endpoints and intermediates. Python big integers incur bit costs. The pair algorithm materializes at most 32 letters. The longer run compares all 13,067 distinct factors through length 128 directly with the size, pair and exceptional-word formulas, checks the constructed triples and tests 10,408 projections for lengths 32 through 65.

Given an occurrence and length, `minimum`, `minimum_marks` and `smallest_pairs` use a bounded number of operations on indices and words of at most 32 letters. Positions returned are relative to the factor, starting at one. This does not account for the bit cost of long indices. The algorithm gives one minimum triple when needed. The [follow-up on minimum triples](triples.md) gives exact maxima and identifies the unique maximizing word in each dyadic block.

[Schaeffer and Shallit, §3](https://arxiv.org/abs/2012.06840) and [Banbara et al., Appendix A](https://borowiecki.dev/pdf/2602.16152) already characterize pairs for prefixes by automata. Their methods motivate the question about arbitrary factors. The [earlier prefix formula](README.md) provides the parity argument. The new claims here concern arbitrary intervals, including a common set for four trims and an exact count of exceptional words. The [search record](../research/log/2026-12-30.md) documents the limits of the priority check. These are research drafts without independent peer review.
