# Exposure by cutting a minimum run

31 December 2026 · [Graph and notation](exposure.md#the-graph) · [Audit and limits](../../Audit2026/minimum-runs.md) · [Replay](../../Audit2026/runs_check.py)

In [Zheng's auxiliary graph](https://doi.org/10.5281/zenodo.25117531), a word is exposed when at least one end is strictly above its minimum $b$. We give paths of at most **three edges** for families with unbounded numbers of minima, larger letters and distinct symbols. A particularly simple case is a word whose second letter is the maximum and which has at most one run of consecutive minima of length at least two.

## Statement

Assume some letter exceeds $b$. Exposed words cost zero. Initial or final $bb$ costs at most two edges by [Zheng's Lemma 6](exposure.md#three-useful-routes). Hence suppose the first and last letters are isolated copies of $b$. Call each maximal nonempty string of letters above $b$ a block. Use finite lexicographic order, with a proper prefix smaller. Write $A$ for the first block, $q$ for its first letter, and $H$ for the greatest whole block. A repeated run is a maximal run of at least two copies of $b$. Count runs by occurrence.

**Theorem 1.** Count the repeated runs followed by a block $Y\ge A$.

* If the count is zero, two edges suffice.
* If the count is one, three edges suffice provided its $Y$ starts with $q$ or equals $H$. When $Y<H$ and $Y$ starts with $q$, just one edge suffices.

There is also a one-edge criterion for any count. It suffices that some block $X$ after the first satisfies $X\ge A$ and $X<Y$ for every counted run.

**Theorem 2.** Choose a repeated run followed by $H$. Suppose every **other** repeated run is followed by a block strictly greater than $A$. Three edges suffice if the list of lengths of those other runs is

* empty,
* all twos, or
* all at least three, excluding the one-element list $(3)$.

For example, arbitrarily many double minima are allowed if every block after a double beats the first block and one of them is greatest. The [least-first-block corollary](#a-test-on-the-other-side-of-the-marker) handles long runs even when no repeated run precedes $H$. The [seven-minimum argument](seven.md) uses reverse edges to move a double. Unrestricted exposure and the forward-only BBWT diameter remain open here.

## How to read the cuts

Let $p<b$ be the marker, $B$ the BBWT, $I$ its inverse, and $R$ a right shift by one. For a marked word $U$ write $I(RU)=D'pC'$ and $S(U)=C'D'$. A cut $z=CD$ gives $W=R^{-1}B(DpC)$, with $S(W)=z$. The reverse marked edge goes to $S(B(W))$. The final factor of $DpC$ is $pC$. The first row contributes the last symbol of $C$ for nonempty $C$, so $W$ ends in that symbol. The row starting $Cp$ contributes $p$.

When the next row is another $b$-row with high predecessor, $p$ is followed by a high symbol in $W$. By the [marker test](blocks.md#two-marker-tests), $S(B(W))$ then begins high unless $B(W)$ ends in $p$. In that wrap case $B(W)=Up$ and $S(B(W))=I(U)$ ends in the last letter of $W$. If $W$ ends in $bb$, then $I(U)$ also ends in $bb$. The rows starting $p$ and $bp$ both contributed $b$, so the first two rows of $U$ are LF fixed points. The [Lean proof](Exposure.lean) checks this wrap implication for the concrete BBWT.

In $D$, all Lyndon factors from the first $b$ onward start with $b$. A high-starting factor cannot contain a smaller letter, and factor order is nonincreasing. Thus blocks following $b$ survive intact. A nonsingleton factor starting with $b$ ends high. In particular a run before a nonempty block cannot split across a factor boundary, since a singleton $b$ can only be followed by further singleton minima in $D$. A $b$-row followed by a nonempty block therefore contributes a high predecessor whenever that $b$ is isolated, except for the initial row $Cp$ in the marked factor.

## The first block and a clipped block

If no later block reaches $A$, then $z$ is greatest among its $b$-starting suffixes. The [initial-row test](blocks.md#two-marker-tests) costs at most two edges.

Given $X$ in the one-edge criterion, cut at $C=bA$. The row beginning $bAp$ loses to a row of $D$ starting $bX$, even for $X=A$ since the next symbol is $b>p$. Any row between them, including the upper endpoint, starts with $b$ followed by a nonempty block. None can start at the last $b$ of a repeated run. Such a block would be smaller than $A$ or greater than $X$. Hence the successor contributes a high symbol. The cut ends high, so the marker test succeeds. This completes the count-zero case as well.

Suppose now that just one counted run occurs and $Y<H$ starts with $q$. Cut **through the first letter of $Y$**. In the marked factor the competing row now starts $bqp$, strictly below $Cp$ even when $A=q$. The third letter in $Cp$ is at least $b$. Another block $H>Y\ge A$ remains intact on one side of the cut. Its $b$-row beats $Cp$. This works also when $D$ starts with the remaining high letters of $Y$. Every $b$-row above $Cp$ has a high predecessor, and the cut ends high. One edge suffices.

## Splitting before a greatest block

Let $T$ be the greatest nonempty suffix of any block. If $T>H$, every maximal row in $B(z)$ starts at a proper block suffix. Its predecessor is high, so the [empty cut](exposure.md#three-useful-routes) exposes in one edge.

Take $H=T$ and choose a repeated run followed by $T$. Split immediately **before its last** $b$. Then $C$ ends in $b$ and $D$ begins with the entire factor $bT$. Indeed the first factor cannot end inside the block. If it continued beyond $bT$, its suffix starting at its last $b$ would be $bX$ for $X\le T$, possibly empty, and would be smaller than the factor. This contradicts the Lyndon property.

The row $(bT)^\omega$ beats $Cp$. Compare blocks successively, including empty blocks between consecutive minima. The first smaller block or the marker decides the comparison. Likewise $(Tb)^\omega$ is a greatest row overall. Every first high suffix is at most $T$, and after each tie the next block is at most $T$. A marked row eventually meets $p$. Equal periodic rows have equal predecessors, so the last contribution is $b$. Thus **$W$ ends in $bb$**.

When no other repeated run is counted, every $b$-row above $Cp$ contributes a high predecessor. In particular the row of the first $b$ of $D$ now wraps inside the factor $bT$. So $p$ has a high follower in $W$. The marker test gives exposure or a $bb$ ending, costing at most three edges including the fallback. This proves Theorem 1 and handles the empty list in Theorem 2.

## A test on the other side of the marker

**Lemma.** Let $W$ end in a maximal run of $r\ge2$ copies of $b$, and let $t$ count consecutive copies of $b$ immediately **before** $p$ in $W$, with zero allowed. If $t\ne1$, then $S(B(W))$ ends high or ends in $bb$.

Use zero-based indices. Put $L=R B(W)$. The first $r+1$ rows for $W$ start with $p,bp,\ldots,b^rp$, giving contributions $b^r x$ for $x\ne b$. Next come exactly $t$ singleton $b$ rows. These are precisely the trailing minima of the prefix before the marker. If any further $b$-row exists, the first such row starts a full run, since extending a proper part to the left gives a smaller ordinary $b$-row. Its predecessor differs from $b$.

If $L[0]\ne b$, rows 1 and 2 are LF fixed and give two singleton minima immediately before the marker factor. Otherwise
$$
L=b^{r+1}x b^t\cdots .
$$
Stable LF sends $0\to1\to\cdots\to r+1$, all on the marker cycle. The next $t$ indices, starting at $r+2$, are fixed. For $t\ge2$ these supply the required $bb$.

For $t=0$ another $b$-row in the table for $W$ must exist after the $b^rp$ row, since the final contribution was an additional $b$. Therefore the symbol after $x$ in $L$ also differs from $b$. Every remaining $b$ maps strictly left under LF since two non-$b$ symbols precede it and the first column has only one letter below $b$. No $b$ is fixed. With several cycles the final factor before the marker factor must end high. With one cycle its first two LF steps give a final $bb$ in the projected word. This proves the lemma.

**Related case.** If $W$ ends high and $t\ge2$, the same conclusion holds. Here $B(W)$ begins with a high symbol $x$ followed by $t$ singleton contributions $b$. If $L$ starts with $b$, its first step is $0\to1$ and the next $t$ rows after $x$ are fixed. Otherwise the first two symbols are both different from $b$, so no $b$ is fixed. Multiple cycles give a high ending as above. With a single cycle the final symbol is $L[0]$, which must be high since an initial marker would be fixed.

**Corollary for a least first block.** Suppose $A$ is a least whole block, ties allowed. If all repeated runs have length at least three, with at least two such runs or a sole run of length at least four, three edges suffice. Cut at $C=bA$. Every row of $D$ starting with $b$ followed by a nonempty block lies above $bAp$, since even equality at $A$ gives $b>p$ next. With two or more repeated runs, the two greatest rows below $bAp$ both begin with exactly two minima followed by a high symbol. With just one long run, these rows begin with two and three minima followed by a high symbol. In both cases each contributes $b$, so $t\ge2$ and $W$ ends high. Apply the related case and the doubled-end route.

## Many repeated runs

Return to the split before $T$. Suppose another repeated run exists, as in Theorem 2. Consider the row immediately **before** $Cp$ in the table for $DpC$. Each intact repeated run supplies a row beginning $bbX$ with $X>A$, above every $b^j p$ row and every singleton $b$, and below $Cp$. If the immediate predecessor starts with $b$ followed by a high letter, that $b$ must be isolated since all intact repeats have their $bX$ rows above $Cp$. Thus it contributes a high symbol and $t=0$.

Otherwise the preceding row starts $bbX$. If all the other runs are doubles, it contributes a high symbol. If at least two other runs exist and all have length at least three, the two greatest rows below $Cp$ both start with two minima followed by a high symbol. They come from different intact runs, and both contribute $b$. If the sole other run has length at least four, the two greatest rows there begin with $bbX$ and $bbbX$. Both again contribute $b$. In these last cases $t\ge2$. The lemma now gives the claimed three edges.

The excluded length matters for the cut. With $p=$ `a` and $z=$ `bcbbbdbbbdb`, splitting after four symbols gives $W=$ `bcbdbabdbbbb` and $S(B(W))=$ `bdbdbbbbbcb`, still closed with isolated ends. This is a failure of that route alone.

**Cost.** A scan of blocks, direct comparisons and a constant number of transforms suffice. Even trying each distinguished run against the length and block conditions by a quadratic number of comparisons costs at most cubic character work. One can choose any passing run before computing the transforms. Least-suffix factorization, sorting explicit periodic keys of length twice the input size and stable inversion give conservative $O(m^3)$ character work and $O(m^2)$ space, $m=|z|$. No claim of optimality is intended.
