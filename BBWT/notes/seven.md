# Exposure with seven minima

31 December 2026 · [Graph](exposure.md#the-graph) · [Earlier tests](blocks.md) · [Repeated runs](minimum-runs.md) · [Audit](../../Audit2026/seven.md)

**Theorem.** In [Zheng's auxiliary graph](https://doi.org/10.5281/zenodo.25117531), suppose the minimum $b$ occurs at most seven times and some symbol exceeds $b$. There is an undirected path of length at most **six** to a word beginning or ending above $b$. With at most four maximal blocks of symbols above $b$, **four** edges suffice under the same hypothesis.

The point of the proof is a change of position of a double minimum. A reverse $J$ edge can place it before block three. If a second such reduction is needed, a specific letter becomes too small for the same obstruction to recur.

## Reductions and notation

Use $B$ for BBWT and $p<b$ for the marker. Assume seven minima by the [six-minimum result](blocks.md). Exclude exposed words, doubled ends, isolated minima throughout, at most three high blocks, and words greatest among their $b$-starting suffixes by the same result and its proof. We are left with four or five nonempty high blocks and isolated minimum ends. Compare blocks in finite lexicographic order.

Write $T$ for the greatest nonempty suffix of any block, $t$ for its last symbol, and $M$ for the greatest symbol. By [the two largest-row tests](tail.md) and [the comparison of winners](blocks.md#why-the-order-of-the-two-winners-matters), we may assume all of the following.

* The greatest periodic row of the unmarked factors starts at a **whole** block $T$.
* The greatest ordinary suffix begins at a **proper** occurrence of $T$, in a later block $XT$ with $X$ nonempty. This block is not last.
* The first winner beats the second in periodic order, and loses in finite order. Equal periodic rows have equal predecessors.

In particular the two winners cannot both lie in a final Lyndon factor followed only by the terminal singleton $b$. For the later suffix to beat the earlier, it must do so before its factor ends. Otherwise at the next letter it sees the terminal $b$ against a letter at least $b$, and loses even in a tie by exhaustion. Such a strict mismatch inside the factor would also decide the periodic order.

For a cut $z=CD$ use $W=R^{-1}B(DpC)$ with $R$ a right shift. The row beginning $Cp$ contributes $p$. Its successor's contribution follows $p$ in $W$. Apply the [marker test](blocks.md#two-marker-tests). A high follower exposes in one edge if it is below $M$, if $W$ starts with that same letter, or if $W$ ends high. If $W$ ends in $bb$, even a wrap gives at most three edges by the [wrap argument](minimum-runs.md#how-to-read-the-cuts). At a cut between the letters of a double, $W$ starts with the high letter just before the double, contributed by the $bp$ row.

## Four high blocks

Write
$$
z=bA\,b^a U\,b^c V\,b^d H\,b,\qquad a+c+d=5 .
$$

Suppose first $A=T$. A later whole $T$ must beat the initial $b$-row and cannot be final. Thus the middle two blocks are a whole and a proper occurrence. At most one repeated run precedes a whole $T$. Indeed two would force doubles before the middle whole and before a final whole $T$. The proper occurrence would see $bb$ and lose to a whole occurrence seeing $b$ followed by a high symbol. [Theorem 1 on repeated runs](minimum-runs.md#statement) now applies.

Otherwise $A<T$, so $U=T$ and $V=XT$ is the proper winner. The marked comparison gives $d\le c$, with $H>V$ if $d=c$. If $a>c$, the unique longest run at $b^a$ starts one Lyndon factor extending through $H$. This is incompatible with the two winners. If $a=c=2,d=1$, the factors after $bA$ are $bbT,bbVbH,b$, and the proper occurrence wins in periodic order since $bH$ beats $bb$. Hence the only triples are $(1,2,2)$ and $(1,3,1)$. In both, $bA bT$ is the first factor and $A$ cannot end in $T$, since that occurrence would see $bT$ and beat the whole winner seeing $bA$.

**Two doubles.** Here $H>V$.

* If $V>A$, split the first double. The factors of $D$ are $bV,bbH,b$. The $bV$ row follows $Cp$ and contributes $t$, also the start of $W$.
* Equality $V=A$ would make $A$ end in $T$. If $V<A$, the cases $H\le A$ and $H=T$ follow from the repeated-run theorem. In the remaining case $A<H<T$, split the last double. The row of the factor $bH$ follows $Cp$, contributing the last letter of $H$. If $H$ ends in $T$, this is $t$, the start of $W$. Otherwise the only two occurrences of the greatest high suffix are in $U,V$. The first sees $bb$, the second $bp$, so the greatest row contributes $b$. As the marker row also contributes $b$, $W$ ends in $bb$.

**One triple.** Here $H\le A$ since in unmarked order the proper occurrence sees $bH$ and the whole one sees $bA$. We may take the first letter of $V$ strictly above that of $A$ by the repeated-run theorem.

Write $z=bLb$. One reverse edge gives $bB(L)b$ by Zheng's Lemma 3. The factors of $L$ are those of $A$ followed by $bT,bbbVbH$. The five $b$-rows begin $bbbV,bbV,bH,bV,bT$ in that order. Their contributions are
$$
h,\ b,\ t,\ b,\ t,\qquad h=\operatorname{last}(H).
$$
Exactly three high rows contribute $b$, at the starts of $H,V,T$. Two other rows separate them.

1. The periodic row starting at the first letter of $A$ beats the $H$ row and loses to the $V$ row. Indeed the first factor repeated dominates finite $A\ge H$, with a high symbol after any prefix tie against $Hb$. Its first letter is smaller than the first of $V$. [Lean checks this comparison](RowOrder.lean).
2. The proper $T$ in $V$ beats $V$ and loses to the whole $T$ because it sees $bH$ against $bT$.

Both separating rows contribute high symbols. Hence $B(L)$ contains no $bb$. It starts high. A final $b$ gives a doubled end after adjoining the outer minima, and otherwise all minima are isolated. Either takes at most two further edges. This argument allows a periodic row inside $A$ to beat the whole $T$.

## Five high blocks

There is exactly one double. Write the blocks as $A,U,C_3,C_4,E$, call the block following the double $Y$ and its index $r$ (one-based). By [Theorem 1 and its intervening-block criterion](minimum-runs.md#statement) assume
$$
A<Y<T,\qquad Y[1]>A[1],\qquad
\text{every later block is either below } A\text{ or at least }Y .
$$
Here $[1]$ denotes the first symbol. The factor starting at the unique double extends through the final high letter. Thus the whole winner lies before the double and $r\ge3$. When a row starts at a whole block, its initial comparison is by that block. For the two occurrences of $T$, compare their continuations after $T$.

**Double before block three.** We have $U=T$ and the factor $bA bT$ wraps to $bA$. Put $D_4=C_4$.

* If the proper winner is in $Y$, then $D_4<A$ by periodic comparison and exclusion of equality. Split the double. The first factor of the remainder is $bY$ since $D_4<Y$. Its row immediately follows the marked row unless $E=Y$, and contributes $t$, also the start of $W$. In the tie case instead cut at $bA$. The remaining factors are $bT,bbY bD_4 bY,b$. The later $bY$ sees $bb$ next against $bD_4$, so follows the marked row and contributes a high letter. The cut ends high.
* Otherwise the proper winner is in $D_4$ and $E<A$ by periodic comparison. If $D_4\ge Y$, split the double. The first factor after the split is $bY bD_4$ for strict inequality, or there are two factors $bY$ for equality. The next row after the marked row contributes $t$ in both cases. If $D_4<Y$, then $D_4<A$ and $bY$ stands alone after the split. Its row contributes the last symbol of $Y$. This works unless that symbol is $M$ and $t<M$. Retain this last case for the reverse edge below.

**Double before block four.** The proper winner must be in $Y$. A proper winner in block three would see $bb$ against $b$ followed by a high symbol after block two. The last block $E$ is below $A$. To see this if $C_3=T$, the factor containing this whole occurrence wraps to a block at most $A$ when it wins. If $U<T$ and $U<A$, the factor is $bU bT$. If $U\ge Y$, then $bA bU bT$ is one factor. If $U=T$ too, its earlier occurrence sees $bT$ and cannot lose in marked order to the shorter continuation after $Y$. Thus $E>A$ would contradict periodic comparison and equality is excluded. Split the double. The factor $bY$ follows the marked row, even if $U=Y$, because that other row sees $bT$ versus $bY$. It contributes $t$, also the first letter of $W$.

In the other case $U=T$ and $C_3<T$. Marked order forces $E>C_3$. If $C_3\ge Y$ then $bA bT bC_3$ is Lyndon and the proper winner beats the whole one in periodic order as well. If $C_3<A$ then $bA bT$ wraps to $bA$, forcing $E<A$ as before. Retain the latter case.

**Double before block five.** The proper winner cannot be fourth since it would see the double. Thus $U=T$ and the proper winner is in $C_3$. Marked order forces $C_4>C_3$ (equality favors the longer continuation). If $C_3\ge Y$, the prefix through $C_4$ is one Lyndon factor and the proper winner still wins cyclically. If $C_3<A$, then $bA bT$ is a factor, followed by $bC_3 bC_4$. The whole winner wraps to $bA$, forcing $C_4<A$. Retain this case too.

## Why the reduction stops

In all retained cases the blocks after $A$ are $T$ in second position, $Y$, and two blocks below $A$. Again write $z=bLb$ and move to $z'=bB(L)b$. The high factors of $A$ cannot cross the first $b$ of $L$. The next factor $bT$ stands alone since it starts at the greatest block. The five $b$-rows consist in order of the full double, the starts before the two low blocks, the start before $Y$, then the start before $T$. Their contributions have the form
$$
+,\ +,\ +,\ b,\ t ,
$$
where $+$ denotes any high letter. Only the penultimate row begins partway through a run.

The four high rows contributing $b$ are at the two low blocks, $Y$ and the whole $T$, in that order up to interchanging the low pair. The first periodic row of $A$ separates the low pair from $Y$ as above. The proper $T$ in the marked winner's block separates $Y$ from the whole $T$. Indeed it beats $Y<T$ and then sees a block strictly smaller than $T$ after the separator, against the repetition of $bT$. These two separating rows contribute high symbols.

The first three contributions to $B(L)$ are high, the fourth is $b$, and the fifth is $t$. If the two low rows are adjacent, they therefore supply the next two minima. Consequently $z'$ either has a double ending, has isolated minima, or has exactly one double, now **before block three**, with block two starting with $t$. For $r=3$ we retained only $t<M$. A new hard case at block three would require block two to equal the new greatest high suffix and hence start with $M$. Therefore the earlier tests cost at most four more edges, giving at most five from $r=3$. For $r=4,5$ the new case at block three costs at most five more, giving six in total.

A bounded list of cuts and transforms suffices, including at most two successive reductions before the earlier tests. Explicit minimum-suffix factorization, periodic keys truncated to twice the current length and stable inversion give conservative $O(m^3)$ character work and $O(m^2)$ space. The result gives no lower bound, no uniform constant for arbitrary minimum multiplicity, and no polynomial bound for forward-only paths.
