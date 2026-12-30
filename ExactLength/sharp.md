# Joining CDAWGs with a unit product coefficient

31 December 2026 · [Earlier bounds and model](product.md) · [Unequal sizes](scale.md) · [Review](../Audit2026/product.md)

For a word $T$, pad it on the left and right with two distinct fresh letters. Count edges of the compact minimal automaton of **nonempty suffixes** of this padded text. Write $e(T)$ for that number and $s(T)=\min(e(T),e(T^R))$. Each input can choose its own direction. This is a representation-size theorem over any alphabet, allowing empty inputs.

**Theorem.** With $s=s(A)$, $t=s(B)$ and a fresh separator,

$$
s(A\#B)\le st-1,\qquad s(AB)\le 5st-1.
$$

For $J$ joining $d\ge1$ documents with pairwise distinct fresh separators, in the given orientation,

$$
e(J)\le \sum_i e(T_i)+\sum_{i<j}(s_i-1)(s_j-1)
\le \tfrac12\left(\sum_i s_i\right)^2,\qquad s_i=s(T_i).
$$

No optimality of the constants is asserted. The second two-document inequality uses an external edit bound. Everything up to that step uses only the [context description](product.md#facts-about-contexts).

## Counting excess degrees

Count boundary letters as contexts. Write $\ell(X),r(X)$ for the numbers of distinct predecessors and successors in the document under discussion. A nonempty word with both degrees at least two is a maximal repeat. Use $a,b$ for their counts in $A,B$, $\alpha,\beta$ for the alphabet sizes and $c$ for the common alphabet size. Put $u=s-\alpha-2$, $v=t-\beta-2$. Then $2a\le u$, $2b\le v$. The source contributes $\alpha+2$ in $A$ and the maximal repeats contribute their right degrees. Thus

$$
e(A)\le\alpha+2+(\alpha+1)u/2\le s^2/2.
$$

The same holds for $B$. Each right-branching factor belongs to an end-position class ordered by suffix whose longest member is a maximal repeat. Dually the left-branching factors form start-position classes ordered by prefix. Each start class is also a suffix antichain, since a proper suffix would have an occurrence starting later than the last start of the longer factor.

**Lemma.** On a suffix antichain of nonempty right-branching words in $A$ the sum of $r(X)-1$ is at most $u-a$ and the sum of $r(X)$ is at most $u$.

There are at most $a$ terms by end classes, and summing the excess over those classes proves the forward bound. For the reverse bound expand leftwards using

$$
r(X)-1\le\ell(X)-1+\sum_{d\in L(X)}(r(dX)-1).
$$

Indeed the successor set is a union of the successor sets for the different predecessors. The initial boundary gives zero excess. Recurse only into right-branching terms. Lengths increase, different initial suffixes have disjoint extension trees, and within a tree the parent is unique. All positive $\ell(X)-1$ charges occur at distinct maximal repeats. Their total is at most $e(A^R)-\alpha-2-a$. Take the smaller bound. This proof also explains why the subtraction by $a$ works whichever direction is cheaper.

## Extra edges in one pair

Cover the source and all edges already present at local maximal repeats by the two local counts. Use distinct document markers on each side. The two roles of a separator are on opposite sides, so this preserves degrees. Each extra edge is a pair consisting of a common nonempty word and a successor. Let $N$ count them. If $c=0$ then $N=0$. Otherwise partition the common words into $F$ with no common predecessor and $G$ with a common predecessor.

* $F$ is a suffix antichain. It is also a forest with children obtained by appending any common successor. Each non-root has a unique parent by truncation. For $\rho$ roots the sum of the intersection sizes of successor sets is $|F|-\rho$. The sum of **union sizes minus one** is therefore the two sums of local excesses plus $\rho$. A branching degree is at most twice its excess. Even including previously paid edges at joint maximal repeats in $F$, their cost is at most $2(u-a+v-b+\rho)$ by the lemma, omitting zero excess terms.
* In $G$, an unpaid successor contributed by a right-branching $A$ requires a unique predecessor in $A$. This is a shared predecessor, so the joint left fork requires a left fork in $B$. Group the words by start class in $B$. Each group is a suffix antichain costing at most $u$. This pays at most $ub$, and the other direction at most $va$.
* Any successor still unpaid in $G$ comes from a singleton right set. A common successor would equal this singleton and be paid by the other document, which would have to branch on the right. Thus the remaining words have no common successor. They form a prefix antichain and each costs at most two edges. Write $h$ for their number.

Consequently, with $w=\rho+h$,

$$
N\le ub+va+2(u-a+v-b+w). \tag{1}
$$

## Sharing a charge between the roots and the remaining words

At most $c$ roots have length one. For every other root $Xz$, its nonempty parent word $X$ has a common predecessor. Fix **one** such $d$ per $X$ for all choices of $z$. In at least one document $dXz$ is absent. Assign the root there. Since $dX$ and $Xz$ occur, $X$ is a local maximal repeat. At most $\min(c,r(X)-1)$ roots can be assigned at $X$. Indeed one successor following $dX$, possibly the end marker, is unavailable for assignment.

Assign each remaining word $Y$ counted by $h$ to the start class of a document where it branches on the left. Such a document exists since there is a shared predecessor and a joint fork. There is at most one assignment per class by prefix incomparability. If the class representative $X$ already paid for a root $Xz$, then $Y$ is a prefix of $X$ and hence a proper prefix of the common word $Xz$. This contradicts the lack of common successor. So the same capacity $\min(c,r(X)-1)\ge1$ covers both kinds of assignment. [Two local implications in Lean](Grid.lean) check this exclusion and the spared successor.

Thus $w\le c+ca+cb$, giving from (1)

$$
N\le uv+(c+1)(u+v)+2c\le(s-1)(t-1). \tag{2}
$$

For several documents each nonlocal edge has a two-document witness. Compare the occurrences with that successor to the occurrences with another successor. Some pair across the partition differs in predecessor, or all predecessors would be equal. The pair must come from different documents, since otherwise the edge would be local. Sum (2) over pairs, then use $e(T_i)\le s_i^2/2$.

## Choosing the output direction

Name the larger minimum $s\ge t$. Choose the direction cheap for that document, denoted by $A$ irrespective of its position in the join. When $c=0$ the two source degrees sum to one more than the joint source degree. Thus $s(A\#B)\le s+t^2/2-1\le st-1$.

For $c\ge1$ the chosen direction permits the stronger charge

$$
w\le c+\min(ca,u-a)+cb.
$$

Only $A$ needs to be cheap. For $v\ge4$ use $u-a$ in the minimum. In (1) the coefficient of $a$ is now $v-4\ge0$. Substituting $a\le u/2,b\le v/2$ gives $N\le uv+2u+(c+1)v+2c$. Add the local bound $s+\beta+2+(\beta+1)v/2$ and subtract $st$. The difference is at most

$$
(1-\beta)u+(c-\alpha+(\beta-1)/2)v-\alpha\beta-\alpha-\beta+2c
\le (c-\alpha-(\beta-1)/2)v-\beta^2-2(\alpha-c)\le-1,
$$

using $u\ge v+\beta-\alpha$. For $v\le4$ use (2). The first expression now has $(c-\beta)u$ in place of $(1-\beta)u$. It is at most $2(\beta-1)-(2\beta-1)=-1$ because $\alpha\beta+\alpha+\beta-2c\ge2\beta-1$ by $1\le c\le\min(\alpha,\beta)$. This proves the marked inequality.

Delete the separator inside that padded orientation. The unique terminal survives. [Hamai, Fujimaru and Inenaga, CPM 2026, Theorem 1 and §7 Lemma 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol369-cpm2026/html/LIPIcs.CPM.2026.8/LIPIcs.CPM.2026.8.html) give $5e+4$, hence $5(st-1)+4=5st-1$ for the plain minimum.
