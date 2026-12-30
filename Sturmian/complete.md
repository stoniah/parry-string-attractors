# A product formula for all complete standard words

30 December 2026 · [Implementation](complete.py) · [Verification](partner_check.py) · [General interval recursion](README.md)

Take $S_{-1}=1$, $S_0=0$ and $S_i=S_{i-1}^{d_i}S_{i-2}$ for **positive** integers $d_1,\ldots,d_k$. Equivalently $S_k=\sigma_{d_1}\cdots\sigma_{d_k}(0)$ with $\sigma_p(0)=0^p1,\ \sigma_p(1)=0$. An initial zero directive simply exchanges the starting letters. Write $N$ for the number of minimum string attractors of $S_k$.

**Theorem.** For $k\ge4$ let $d,a,b$ be the final three entries in that order. Define

$$
(A,B)=
\begin{cases}
(da,a) & b=1,\\
((d+1)ab(b-1),(d+1)(b-1)) & b>1,
\end{cases}
$$

$$
P=\prod_{i=1}^{k-3}(d_i+1),\qquad
Q=\prod_{\substack{1\le i\le k-3\\ i\equiv k\pmod 2}}(d_i+1).
$$

Then with empty product one,

$$
\boxed{N=AP+B\left((1+[k\text{ even}])Q+[k=5,\ d_2=b=1]\right).}
$$

Brackets are indicators. At depth five the exceptional contribution really occurs. The directive $(1,1,1,2,1)$ gives 14 pairs and omitting the correction gives 12.

For $k=1$ the answer is $d_1$. For $k=2,3$ use the same last two letters $a,b$ of the directive and put

$$
X=\begin{cases}a& b=1,\\(b-1)(ab+1)&b>1,\end{cases}
\qquad Y=\begin{cases}b(b+1)&a=1,\\X&a>1.\end{cases}
$$

For $k=2$ the answer is $Y$ if $a=1$, and $X+b-1$ otherwise. For $k=3$ it is $dX+Y$. The two initial one-letter words each have one minimum attractor.

For the all-one directive this gives $2^{k-3}+2^{\lfloor(k+2)/2\rfloor-2}$ for $k\ge6$, recovering the [published Fibonacci result](https://doi.org/10.4230/LIPIcs.CPM.2026.33). For all twos the count for $k\ge4$ is $12\cdot3^{k-3}+(1+[k\text{ even}])3^{\lfloor(k-1)/2\rfloor}$. More generally permuting the entries of the first $k-3$ places within parity classes leaves the count unchanged. The word length need not stay fixed.

## Proof

Use the [boundary rule](README.md#2-five-choices-at-each-end). The left run always has length equal to the current outer directive, so the left state stays undeleted. At the right write $*$ for no deletion. Otherwise test both the word and its last-letter deletion. A permission $Z$ or $O$ allows a marked zero or one, respectively, immediately after a chosen occurrence in the deletion. Write $0$ for deletion with neither permission.

We may apply the rule with parameter $p$ whenever all complete gaps have length $p$ or $p+1$ and at least one internal long gap occurs. The [proof](README.md#3-proof-of-the-reduction-rule) needs no internal short gap.

### The two-entry base

Write $F=(0^a1)^b$ and $G=F0$. We first compute the counts for $F$ with states $0,Z,*$. If $b=1$ all $a$ choices work. Suppose $b\ge2$.

* For any one except the last, every zero works. Any query with a single one fits there with its required paddings, including after deletion. The other queries follow from the [equal-gap rule](README.md#4-constant-size-stopping-rule).
* For the last one, the ordinary test `10` forces the zero to be first in a noninitial block. These $b-1$ choices suffice. For positive right padding use the center just before that zero. After deleting the last one the singleton `1` requires permission $Z$ at the same center, which suffices for zero right padding as well.

Thus the strict count is $ab(b-1)$ and the $Z$ and $*$ counts add $b-1$. In particular the ordinary count for $F$ is $X$.

For $G$ with $a>1$, the final zero cannot be marked by the test $0^a$. Now if the last one is marked and $b\ge2$, the shortest excluding test is `100`. It permits the first **two** zeros of any noninitial block, which suffice by the same padding argument. This gives $X+b-1$. If we require deletion as well, even with $O$, `10` in $F$ restores the first-zero requirement, since a following neighbor there is a zero. This leaves $X$ choices. The case $b=1$ is immediate.

When $a=1$, $G$ alternates with zeros at both ends. Every pair works ordinarily and also with $O$. After deletion the patterns `0` and `10` when present may use the zero preceding the marked one via $O$ if needed. The patterns `1` and `01` use the one itself. These four tests suffice by [alternation](partners.md#alternating-words). Strict deletion instead requires the zero to be retained and gives exactly the ordinary pairs of $F$. Thus the counts for $G$ under $0,O$ are $X,Y$ respectively.

For three entries the image $\sigma_d(G)$ ends in a one. Its right padding is zero. Only offset $t=1$ of the marked zero in its long run passes $O$ to $G$. The remaining $d$ offsets give strict deletion, proving $dX+Y$.

### Deleting the last letter of a standard word

Let $H_j$ denote the standard word on the **last** $j$ entries with its final letter removed. In particular $H_2=F$. At $H_3$ the counts under $0,O,*$ are $A,A+B,A+B$ respectively.

Indeed, if $b>1$, the parent is $F$ and the trailing padding is $d+1$. Every offset gives the same state on $F$, passing $O$ to $Z$ and ignoring $Z$ in the child. Multiplying the counts for $F$ by $d+1$ proves the assertion. If $b=1$ then $H_3=(0^d1)^a0^{d+1}$. Ordinary pairs use the trailing run and any one. After deleting the last zero, all centers have $d$ zeros on both sides. Strict deletion loses exactly the $a$ choices with the deleted zero. Either permission restores them, using the deleted zero or the $d$ zeros immediately before the marked one. **Here $Z$ alone also gives $A+B$.**

For $j\ge4$, $H_j$ reduces to $H_{j-1}$. With outer entry $p=d_{k-j+1}$, the trailing padding is zero for even $j$ and $p+1$ for odd $j$. This follows from the alternating last two letters of standard words. Removing the terminal zero of an even word drops the image of the final one of its parent. Removing the terminal one of an odd word leaves $p$ zeros preceded by the image of a one. There is an internal long gap since $H_{j-1}$ has an internal one.

Write $A_j$ for the strict count and $B_j$ for the extra count under $*$, beginning with $(A_3,B_3)=(A,B)$. The right-boundary rule gives

| $j$ | $A_j$ | $B_j$ | When deletion is enabled, which permission gives the extra count? |
|---|---|---|---|
| even | $(p+1)A_{j-1}$ | $B_{j-1}$ | $Z$ |
| odd | $(p+1)A_{j-1}$ | $(p+1)B_{j-1}$ | $O$ |

At zero padding only $t=1$ with $*$ or $Z$ passes $O$ to the parent. At padding $p+1$ all offsets pass $*$ unchanged, or turn $O$ into $Z$. This proves the table inductively.

### Restoring the complete word

For even $k\ge4$, $S_k$ has padding one and parent $H_{k-1}$. If $d_1>1$, offsets 1 and 2 give $O$ and the others give strict deletion. If $d_1=1$ both offsets give $*$. Either way the result is $(d_1+1)A_{k-1}+2B_{k-1}$.

For odd $k\ge5$, $S_k$ has padding zero. Its parent is the complete even word on the last $k-1$ entries. Only $t_1=1$ passes $O$, and all other offsets pass strict deletion. At this even word, with padding one, the state on $H_{k-2}$ contains $O$ exactly when $t_2=1$. It also contains $Z$ precisely when $d_2=1$ and $t_1=1$. Thus each first offset gives $(d_2+1)A_{k-2}+B_{k-2}$ choices except that $Z$ alone contributes another $B$ for $k=5,b=d_2=1,t_1=1,t_2=2$. Expanding the table gives the two products in the theorem.

## Checks and scope

`python3 -B Sturmian/partner_check.py --extended` compares [the formula](complete.py) with the general interval recursion on 10,590 directives, including all directives through depth eight over $1,2,3$ and 750 seeded larger cases. On 666 small complete words the checker independently enumerates the pairs. This is a hand proof using the earlier reduction. The [priority record](../research/log/2026-12-30.md) distinguishes earlier Fibonacci results and the question about other standard words.
