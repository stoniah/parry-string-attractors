# Exposure with up to six minima

31 December 2026 · [Definitions](exposure.md#the-graph) · [Earlier tests](tail.md) · [Verification and sources](../../Audit2026/blocks.md)

**Theorem.** In [Zheng's auxiliary graph, §7](https://doi.org/10.5281/zenodo.25117531), suppose the minimum $b$ occurs $k$ times and there are $h\ge1$ larger letters, counting occurrences. If $k\le6$, the distance to exposure is at most **four**, or **two** when $h$ is even. The same bounds hold for any $k$ when there are at most three maximal contiguous blocks above $b$. With no consecutive copies of $b$, **two** edges always suffice.

This answers restricted cases of a question about linear arrangements of a fixed multiset. The path is undirected. No bound independent of both parameters has been proved here. The [next proof](minimum-runs.md) gives three edges under restrictions on repeated runs, including some words with arbitrarily many high blocks and minima.

## Two marker tests

Write $B$ for the BBWT, $I$ for its inverse and $R$ for a right shift by one. The marker $p$ is unique and below $b$. For $I(RU)=DpC$ write $S(U)=CD$. We assume $z$ starts and ends with $b$, since otherwise it is exposed. Dispose of initial or final $bb$ by [Zheng's doubled-end route](exposure.md#three-useful-routes), costing at most two edges.

**Initial row.** If the full suffix $z$ is greatest among the suffixes starting with $b$, take
$$
z\longrightarrow J(z)=S(pz)\longrightarrow S(B(pz)).
$$
The word $pz$ is Lyndon. Its $b$-rows are ordered by ordinary suffixes since $p$ breaks prefix ties. Thus $p$ is at position $k+1$ in $B(pz)$, counting from one. Right shift moves it to $k+2$, the first high row, because $h\ge1$. In the inverse the symbol following $p$ is high. This is the first letter of the target.

**Cut.** For $z=CD$ put $W=R^{-1}B(DpC)$. The reverse marked edge takes $z=S(W)$ to $S(B(W))$. Suppose $p$ is followed in $W$ by a high symbol $x>b$. In $B(W)$ the marker lies in the row beginning at this $x$. Right shift leaves it in the high rows unless it moves from last to first. The latter requires $x$ to be the maximum. If $W$ begins with $x$ as well, wrap is impossible since a leading maximum is a singleton factor and $B(W)$ ends in the maximum. If $W$ ends high, even a wrap succeeds. Indeed for $B(W)=Yp$ we have $I(pY)=I(Y)p$. Thus $S(B(W))=I(Y)$ ends with the first symbol of $Y$, which is the final symbol of $W$.

In particular it suffices that $p$ is followed by $x>b$ and **either $W$ ends high or $W$ starts with $x$**.

Let $z$ start with $bq$ for $q>b$. If the initial-row test fails, some later $b$ is followed by a letter at least $q$. Suppose every such later $b$ is preceded by a high letter. Cut at $C=bq$. At least one row of $D$ starts with $b$ followed by a letter at least $q$, so the rotation $bqp$ is followed in the table by another $b$-row. Indeed $bqp$ loses even if the second letter ties, and singleton $b$ rows come earlier. The next row has high predecessor by hypothesis, also when it starts a nonsingleton Lyndon factor. The symbol contributed by $bqp$ is $p$. Consequently $W$ has the required high follower and ends in $q$. This proves the two-edge claim for isolated minima and a slightly broader condition.

## Why the order of the two winners matters

The following invariant is closely related to existing suffix-array constructions. See the [priority discussion](../../Audit2026/blocks.md#priority). For position $i$ let $r_i$ be the infinite periodic rotation of its Lyndon factor starting at $i$. For $i<j$,
$$
r_i<r_j \quad\Longrightarrow\quad z[i..]<z[j..].
$$

Let the factors containing the positions be $F,G$ respectively, possibly the same. We have $F^\omega\ge G^\omega$. Write $\ell$ for the remaining length from $j$ through the end of $G$. If the periodic rows agreed for $\ell$ symbols, the next comparison would pit a rotation of $F^\omega$ against $G^\omega$. The former is at least $F^\omega$ by the Lyndon property. Thus $r_i$ loses within those $\ell$ symbols and $r_i<z[j..]$. Finally $z[i..]<r_i$. At each subsequent factor boundary continuing with the periodic version of the next factor can only decrease the extension, and the actual finite ending is smaller. This argument permits repeated equal factors. [Lean proof of the comparison](RowOrder.lean).

Apply the [two previous tests](tail.md#path-and-parity). If $B(z)$ ends high or $B(pz)$ ends in $b$, the required four- or two-edge bound already holds. Otherwise let $T$ be the greatest nonempty suffix of any high block. Every unmarked factor starts with $b$ by nonincreasing factor order. Hence the high blocks are intact, and all maximal rows of either transform start with $T$, since block ends are followed by $b$. An unmarked winner uses a **whole** block $T$ because its predecessor is $b$. The marked winner uses a **proper** suffix $T$ because its predecessor is high. It is the greatest ordinary suffix of $z$.

The whole winner must occur **earlier**. Otherwise the invariant applied to the earlier proper winner contradicts its ordinary suffix maximum. Periodic equality cannot intervene since equal periodic rows have identical predecessors. The proper winner cannot lie in the final block, where $T$ would be followed only by the final $b$ and then $p$, losing to the earlier occurrence.

With at most three blocks this leaves only the first block $T$, the second $XT$ with $X$ nonempty, and a final block. The initial-row test now succeeds. In particular $XT<T$, and even a final block equal to $T$ loses because it sees $bp$ after $T$ instead of $b$ followed by a symbol at least $b$.

With $k\le5$ either the minima are isolated or there are at most three blocks. With six minima one further case remains.

## Four high blocks separated by six minima

Exactly one internal pair $bb$ occurs. Assume both previous tests and the initial-row test failed. Write $t$ for the final symbol of $T$.

**First block equal to $T$.** A later whole $T$ must beat the initial $b$-row. The last block cannot do this because it sees $bp$ after $T$. Therefore the two middle blocks are $T$ and $XT$ in some order, one beating the initial $b$-row and the other giving the marked winner. The double minimum must follow the first block. Otherwise if the second block is $T$, the initial row sees $bT$ after $T$ and beats the second block, which sees either $bb$ or $bXT$. If the third block is $T$, a double after block two makes the proper winner lose to block one, and a double after block three makes the third $b$-row lose to the initial one.

Cut **between the two minima**. The prefix is $bTb$ and the remaining word $D$ begins with $b$. The row $bTbp$ contributes $p$. Its successor is a $bT$-row from $D$, since a whole $T$ remains and all such rows beat $bTbp$. Each contributes $t$. If $D$ begins with $bT$, that block is a factor by itself since $T$ is greatest. For a later whole $T$ the preceding block ends in $T$, or the rotation wraps inside a singleton block factor $bT$. Indeed a factor starting with the largest block cannot extend across another block and still be Lyndon. Hence $W$ starts with $t$ from the $bp$ row and the marker is followed by $t$. The cut succeeds.

**First block smaller than $T$.** The two winners must now occupy blocks two and three respectively. The double cannot follow block three, since the proper winner would then see $bb$ and lose to the whole winner. Nor can it follow block one. In that case everything from the double through the last high letter forms a single Lyndon factor, since the only $bb$ is initial in this factor. For the third block to win in marked order the last block must be greater than the third, as equality favors the longer continuation after the second. But then the third wins over the second in unmarked order as well.

We are left with
$$
z=bA\,bT\,bbV\,bH\,b,\qquad V=XT,\quad A<T,\quad H\le A .
$$
Indeed the unmarked factors are $bA bT$, $bbV bH$, and $b$. The first factor is Lyndon by $A<T$, the second by the unique initial double. They are in descending order. After the whole $T$ the periodic row sees $bA$, while after the proper $T$ it sees $bH$. Thus $H>A$ is impossible.

* If $V>A$, cut between the two minima. In $D=bV bH b$ the factor $bV$ stands alone since $V>H$. Its row immediately follows $bA bTbp$ among $b$-rows. The $bH$ row loses to that marked row even for $H=A$ because it repeats $bH$. The $bTbp$ row comes later since $V<T$. The successor contributes $t$, and $W$ starts with $t$ as before.
* If $V\le A$, cut **before** the double. The marked row $bA bTp$ is followed by $bTp$, which contributes the final high symbol of $A$. All $b$-rows of $D=bbV bH b$ come earlier. For a tie $V=A$ the next block $H$ is smaller than $T$, and for $H=A$ the next two symbols are $bb$. Here $W$ ends in $t$, so the cut succeeds even if the marker wraps.

This completes the six-minimum proof. A bounded list of candidate paths suffices without computing the winners. Try the earlier routes, the initial-row test, the length-two cut, and in the four-block case both cuts at the double. Using explicit rotations and stable inversion costs $O(m^3)$ character work and $O(m^2)$ space for $m=|z|$. No optimality claim is made.
