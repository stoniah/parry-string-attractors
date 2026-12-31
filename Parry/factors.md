# Three marks suffice for every factor of a binary non-simple Parry word

30 December 2026 · [Construction and tests](factors.py) · [Lean proof of the recursive step in gap coordinates](GapLift.lean) · [Shortest examples](shortest.md) · [Research log](../research/log/2026-12-30.md)

A **string attractor** of a finite word is a set of positions meeting some occurrence of each distinct nonempty substring. Write $\gamma$ for its smallest size. Can an internal factor require more marks than any prefix?

Take any infinite list of integer pairs $p_i>q_i\ge1$. Let $\varphi_i(0)=0^{p_i}1$ and $\varphi_i(1)=0^{q_i}1$. Write $X_i$ for the infinite word with nested prefixes $\varphi_i\cdots\varphi_j(0)$ for $j\ge i$, applying the rightmost substitution first. Thus $X_i=\varphi_i(X_{i+1})$. The constant case gives a binary non-simple Parry word.

**Theorem.** For every nonempty factor $W$ of $X_1$ one can find at most three positions in $W$ in linear time that attract $W$ and simultaneously attract each of the three words obtained by dropping the first letter, the last letter, or both. Keep positions in the original coordinates and ignore marks outside each shorter word. In particular

$$
\max_{W\text{ a nonempty factor of }X_1} \gamma(W)
=
\begin{cases}
2 & p_i=q_i+1\text{ at every level},\\
3 & \text{otherwise}.
\end{cases}
$$

The maximum here is for ordinary attractors. The algorithm takes just the finite factor, with no starting index or substitution parameters. Its output need not be minimum.

For instance, take $p=3,q=1$. The [prefix theorem](../two-marks.md) gives at most two positions on every prefix. The internal word `001000101000100` needs three, and [the next note](shortest.md) shows that it is the only shortest such word. The same worst-case bound holds for arbitrarily large, varying block lengths.

## 1. A stronger induction hypothesis

Call an occurrence **hit** if a mark lies inside it, with one restriction. When the occurrence has length at least two and starts with zero, a mark on that initial zero alone does not count. We prove that the same at most three marks give such hits for every substring of every allowed trim. This direction matters when a long run of zeros can be used only in part.

Work at any level, suppressing the subscript and writing $p,q$ for its parameters. Each word at the next level has no `11`. Number the ones in $W$ from $1$ to $m$ and write $u_i$ for their positions. Write $a,b$ for the lengths of the initial and final zero runs. Gap $i$ between ones $i$ and $i+1$ has length $p$ or $q$. Code these complete gaps as `0` and `1` respectively. Their code $C$ is a factor of the next word. In particular there are no two consecutive short gaps. Both $a,b$ are at most $p$.

First suppose $C$ contains `01`. Include gap 0, the initial partial run, as an extra `0` exactly if $a>q$. Include gap $m$ on the right similarly if $b>q$. Each such extension is forced by its length. The resulting parent $V$ is still a factor at the next level, including when $W$ starts at the beginning of the infinite word. Its inclusive gap indices are

$$
A=1-[a>q],\qquad B=m-1+[b>q].
$$

Here brackets denote an indicator. Since $m\ge3$ and $W$ has at least $m-1$ separating zeros, $|V|\le m+1<|W|$. Apply strong induction on length, simultaneously over all levels, to get shared marks on $V$.

For each marked gap $d$ use the following rule in $W$.

| Parent mark | Child position |
|---|---|
| $d=0$ | Omit it |
| Short gap $d$ | $u_d$ |
| Long gap $d>0$ | $u_d+2$, the second zero following one $d$ |

Even a retained partial long gap has at least two zeros. One parent mark gives at most one child mark.

## 2. Why the rule works

The complete code on $[1,m-1]$ is an allowed trim of $V$. Applying the parent property to `0` there gives a marked complete long gap. Its $p$ zeros survive every child trim. Its second zero hits each pure zero substring, using the singleton at the mark or a prefix of that gap of length at least two. Applying the property to `01` there forces a mark on the short gap of some such occurrence. Its preceding one has $p$ zeros to its left and $q$ to its right, intact in every child trim. This hits every substring $0^l1 0^r$ with $r\le q$.

Now fix a child trim and a remaining substring containing the letter 1. Let $i,j$ be the indices of its first and last ones. Let $l,r$ count its leading and trailing zeros, both between 0 and $p$. Let $f,g$ be the first and last surviving one indices of the entire trim and $x,y$ its available initial and final zero lengths.

The substring specifies complete gaps $i,\ldots,j-1$. When $l>q$ it also forces the preceding gap to be long. When $r>q$ it forces the following gap to be long. Put $\delta=[l>q]$, $\eta=[r>q]$. The parent interval of the substring is

$$
[i-\delta,j-1+\eta].
$$

It is nonempty since a single one with $r\le q$ was handled above. Search for this code in the following trim of the parent,

$$
L=f-\delta+[x<l],\qquad R=g-1+\eta-[y<r].
$$

To see the left formula, the first one can be $f$ precisely when it has room for $l$ preceding zeros. At a later one the preceding gap has enough zeros automatically when $l\le q$, and otherwise the forced long code ensures it. The right formula follows by reading from the right. Consequently every occurrence of the specified code within $[L,R]$ gives a copy of the required substring with the same $l,r$. The original occurrence projects there too.

We need $L\in\{A,A+1\}$, and likewise $R\in\{B-1,B\}$. There are three left cases.

* If the first one was removed, $a=0$, $f=2$ and $x$ is a complete gap length. For $l\le q$ we have $L=2$. For $l>q$ we get 1 or 2.
* Otherwise $f=1$. When $a>q$ we have $x\ge q$ and $A=0$. Thus $L=1$ for $l\le q$ and $L\in\{0,1\}$ for $l>q$.
* When $f=1$ and $a\le q$, $x\le q$ and $A=1$. For $l>q$ the insufficient padding cancels the subtraction of $\delta$. For $l\le q$ the lower index is 1 or 2.

Reflection proves the right bound. These bounds are independent, so the shared parent property applies.

Take a hit in the parent and denote the corresponding new one indices again by $i,j$. If the marked gap were $i-1$, it would be the initial long letter of a code of length at least two. Indeed $\delta=1$ and either $j>i$ or $\eta=1$. The stronger induction hypothesis excludes that hit. Thus the marked gap has index $d\ge i$, so gap 0 is never needed. If $d<j$, the short-gap rule hits a one or the long-gap rule hits an internal zero. If $d=j$, then $r>q$ and the second zero fits. Each hit is on or after the first one of the occurrence, establishing the stronger condition.

## 3. All stopping cases

Use all positions for lengths at most three. For longer words the following choices finish the induction. Each argument allows the two endpoint deletions independently.

* **No ones.** Mark position 3. In each trim it has a predecessor. All lengths from two through the length of the trim can be realized around this adjacent pair.
* **Exactly one occurrence of 1.** Mark it. For nonempty left and right runs mark respectively the last zero on the left and the second zero on the right, using the first on the right if $b=1$. If $b=2$ and $a\le1$, instead mark both right zeros and the one. The left mark, whenever its run survives, hits every length in that run. The same holds on the right except when its length drops from two to one. In that case the left run still supplies a marked zero if $a\ge2$, and the exceptional choice handles $a\le1$.
* **Two ones.** Write $d$ for the complete gap length. If $b\le d$, mark both ones and the last zero of the left run if $a>d$, otherwise the last zero of the complete gap. The chosen run remains longest, possibly tied. If $b>d$ and $a\le d$, mark the second one, the last zero of the complete gap and the second zero after the second one. A substring using only the first one can be copied to the second, since even the trimmed right run has length at least $d$. When the right mark is lost the right run has shrunk to one and the complete gap suffices. Finally if $a,b>d$, mark the first one, the last preceding zero and the second zero after the second one. A substring using only the second one either has more than $d$ trailing zeros and hits the right mark, or fits at the first one. Both outside runs retain at least $d$ zeros, with the left mark available even if the right mark is lost.
* **At least three ones and all complete gaps equal.** They must all be long. Mark the second one and the last zero just before it. This one has a full $p$ zeros on both sides, even after trimming. Any occurrence containing ones entirely on one side of it can shift by whole periods $p+1$ until its nearest one coincides with the marked one. The full runs guarantee space. The marked zero handles all pure runs.
* **Both gap lengths occur but the complete code avoids `01`.** It must be a single short gap followed by long gaps. Mark the first one. With at least four ones apply the preceding periodic argument to the part after the first one, marking the third one and its preceding zero. Deleting the first one leaves this part intact. With exactly three ones mark also the second one and the last zero before the third. A substring meeting just the third one hits that zero in a permitted position if it begins with **at least two** zeros. With zero or one leading zero, copy it to the marked second one. Its preceding $q\ge1$ zeros and following $p$ zeros survive every trim. This repairs the [original single-zero inference](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Parry/factors.md#L86), which fails on the last `01` of `101001`. The marked zero lies in a complete long gap.

These choices and the recursive step depend only on the observed word. In the recursive case both lengths appear, so their values are known. A scan costs $O(|W|)$ and the recursive length is at most $(|W|+3)/2$. The total cost is linear.

## 4. Sharpness including varying parameters

If every $p_i=q_i+1$, each substitution is $L_0^{q_i}R_1$ where $L_0$ fixes 0 and sends 1 to `01`, and $R_1$ fixes 1 and sends 0 to `01`. These are [Sturmian morphisms, §3](https://arxiv.org/pdf/0801.1655#page=7). Every finite prefix of $X_1$ is a prefix of some Sturmian word, by applying a sufficiently long finite composition to a Sturmian word starting in 0. The [episturmian factor theorem](https://arxiv.org/abs/2211.01660) gives the two-mark upper bound, and both letters occur.

Otherwise choose the first level with $p\ge q+2$. At that level the word contains the concatenation

$$
A=0^{q+1}1 0^p,\qquad H=1 0^q1,\qquad C=0^p1 0^{q+1}.
$$

Indeed the next word contains `00100` since the word one level farther on contains `00`. Use the images of these two consecutive zeros to get a one surrounded by at least two zeros on each side. The three displayed pieces occur uniquely in $AHC$. For $A$ the first one is the only one with both enough preceding zeros and $p$ following zeros. Reflect for $C$. The middle piece uses the only short gap. Thus three disjoint intervals each need a mark.

This obstruction survives each earlier substitution $\varphi$. Maintain the conditions that $A$ ends in zero, $C$ starts with zero and the concatenation occurs away from the initial position. The example can be taken there since `00` occurs repeatedly. The new word $1\varphi(AHC)$ occurs with a preceding block providing the initial one. Split it as

$$
1\varphi(A)^-,\qquad 1\varphi(H),\qquad \varphi(C),
$$

where the minus deletes the last letter. The ones delimit the coded letters uniquely. An occurrence of the first piece ends with a full long run of zeros, so it can only be followed by one in this word. An occurrence of the last piece starts with a full long run, so it can only be preceded by one. Restoring those delimiters recovers occurrences of the respective parent pieces. Each remains unique, the pieces are disjoint, and the two required zero endpoints persist. Choosing the initial occurrence arbitrarily far to the right supplies room at every step. This proves sharpness.

## Verification and scope

Run with Lean 4.19 and Python 3.11 or later.

```sh
lean -t0 -DwarningAsError=true Parry/GapLift.lean
python3 -B Parry/factors.py --extended
python3 -B Parry/shortest.py --extended
```

[Lean](GapLift.lean) proves the endpoint projection equivalence, the bound of one deletion per side, the two complete-gap witnesses, and the lifting of every encoded substring including pure zeros. The input `Window` describes a trimmed gap array containing the required internal pair in the original word. `Shared` expresses the stronger parent hypothesis. The translation between words and these coordinates, the stopping cases, global induction and sharpness arguments are hand proofs.

The extended construction test checks all 35,081 distinct nonempty words through length 40 over all directives with $p_i\le6$. For lengths at most three the language at length three is exactly the five words without `11` across this class. For $n\ge4$ a window can meet at most $\lfloor n/2\rfloor+1$ image blocks since the interior blocks have length at least two. Enumerate these parent windows recursively and apply every possible outer substitution. All shorter words are prefixes of windows of the maximum length. The test compares direct substring sets against hits on each trim. A second check generates occurrences outward from the marks on 120 reproducible samples of lengths 65 through 240 from mixed directives. It also checks 420 lifted obstructions for actual occurrence and uniqueness, including overlaps.

[Dvořáková and Moravcová](https://doi.org/10.46298/dmtcs.16852) treat prefixes and provide pairs at complete iterates in the binary non-simple family. The unit-difference case above follows from existing Sturmian results. The proposed contributions concern simultaneous marks on arbitrary factors, the exact worst case across directives and the [shortest witnesses](shortest.md). See the [dated search and limitations](../research/log/2026-12-30.md). Priority remains provisional.
