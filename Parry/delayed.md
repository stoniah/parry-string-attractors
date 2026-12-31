# Shortest three-mark factors after any number of Sturmian substitutions

30 December 2026 · [Algorithm and tests](delayed.py) · [Lean lemmas](Delayed.lean) · [Direct case](shortest.md) · [Research log](../research/log/2026-12-30.md)

Consider the infinite binary directive from the [factor theorem](factors.md). At level $i$ the map sends 0 to $0^{p_i}1$ and 1 to $0^{q_i}1$, with $p_i>q_i\ge1$. The first map is outermost. Write $\gamma(W)$ for the minimum number of positions needed to meet an occurrence of every nonempty substring of $W$.

Every factor has $\gamma\le3$. If all differences $p_i-q_i$ are one, two marks suffice by the [episturmian factor theorem](https://arxiv.org/pdf/2211.01660#page=6) and [Sturmian morphism closure](https://arxiv.org/pdf/0801.1655#page=7). If the first difference exceeds one, the [direct classification](shortest.md) gives all shortest factors with $\gamma=3$. Here we settle the remaining case.

## The formula

Suppose there are $d\ge1$ initial pairs $(u_i,u_i-1)$, $u_i\ge2$, followed by $(p,q)$ with $p\ge q+2$. Let $(P,Q)$ be the very next pair. No subsequent parameters are needed.

Write $\varphi$ for the map at $(p,q)$ and $W(a,c,b)=0^a1\varphi(c)0^b$, reading $c$ as a digit string. With $\psi_u$ the map at $(u,u-1)$, form $T_u(v)$ from $1\psi_u(v)$ by deleting the initial one if $v$ begins with 0 and deleting the final one if $v$ ends with 0. Put $T=T_{u_1}\circ\cdots\circ T_{u_d}$.

**Theorem.** Take the first applicable row. The shortest factors with $\gamma=3$ are exactly $T(v)$ for the indicated words $v$.

| Condition | Inner words $v$ | Length $n$ of $v$ | Interior ones $h$ |
|---|---|---:|---:|
| $p\ge 2q+2$ | $W(0,01,q+1)$ and its reversal | $p+2q+4$ | 2 |
| $2\in\{P,Q\}$ | $W(0,1001,0)$ | $2p+2q+5$ | 3 |
| Otherwise | $W(q+1,010,q+1)$ | $2p+3q+6$ | 4 |

Starting with $A=B=1$, simultaneously replace

$$
(A,B)\longleftarrow (u_i A+B,(u_i-1)A+B)
$$

in increasing order of $i=1,\ldots,d$. The answer for the shortest length is

$$
\boxed{A n-(A-B)(h+1)}.
$$

This costs $O(d)$ arithmetic operations. The two words in the first row are distinct reversals. In the other rows the single word is a palindrome. Each $T_u$ preserves both endpoint letters and commutes with reversal, as one sees by reading its zero runs between ones.

**The threshold changes.** Without these initial maps the first row requires $p\ge 2q+3$. For example, take $(p,q)=(4,1)$ and $(P,Q)=(4,3)$. The first three-mark length is 17 by the direct result. Prepending $(2,1)$ gives length 27, obtained from a length-10 word that itself admits a pair. With two copies of $(2,1)$ the answer is 71.

## 1. Why the listed words need three marks

Every factor at an inner level occurs arbitrarily far from the beginning. Indeed it is contained in the iterated image of 0 at some finite depth and there are infinitely many zeros at that depth. Thus $T_u(v)$ is a factor one level out, with a preceding block providing the initial delimiter when needed. The inner examples occur by the [same gap argument](shortest.md#lower-bounds) as in the direct case.

Suppose $v$ contains both letters and has no `11`. A pair on $T_u(v)$ must mark a zero in a long run $0^u$ and a one bounding a short run $0^{u-1}$, by testing $0^u$ and $1 0^{u-1}1$. Each such one bounds just one short run. Project the marks to the corresponding 0 and 1 of $v$.

For any nonempty substring $s$ of $v$, every occurrence of $T_u(s)$ in $T_u(v)$ recovers an occurrence of $s$. The delimiters recover complete runs, and a run of $u$ zeros at a cut end must be a whole long run. A single long run works in the same way. A hit on $T_u(s)$ projects inside $s$. In particular a delimiter on the outside of an adjacent short run cannot give a false hit because the definition deletes the delimiter at a long endpoint. Hence an ordinary pair on the image implies an ordinary pair on the parent. This propagates all lower bounds of the direct case.

The only extra case is $p=2q+2$, with $v=1 0^p1 0^q1 0^{q+1}$. Write $u_1',u_2',u_3'$ for its ones. As in the [first-row lower bound](shortest.md#lower-bounds), any pair on $v$ marks $u_3'$ and a zero in the overlap of the first $q+2$ and last $q+1$ zeros of gap 1. This forces exactly zero number $q+2$ there.

Now take $s=1 0^{q+1}$. In $T_u(v)$ test $T_u(s)1$ with a required following delimiter. The only possible occurrence comes from the prefix $s$ of $v$, since the other occurrence ends at the right boundary of $v$. Neither projected mark belongs to that prefix. The added delimiter sits between two long runs, so it cannot be the marked one either. This rules out a pair after just one initial map. Reflection handles the reversal, and further maps preserve the obstruction.

## 2. A certificate that survives each initial map

An ordinary pair on a parent need not lift. Requiring a common pair for all endpoint deletions is too strong. For example `101` needs both outer ones marked to cover the singleton one after either deletion, leaving no mark for zero.

We use the following intermediate condition. A set of at most two marks is an **R certificate** if it attracts the word and each trim deleting at most one letter per end, with this relaxation only when the last letter has been deleted. A copy of a substring may also count as hit if the position immediately **after** it is marked and carries the opposite letter to its final letter. That neighbor may be the deleted letter. For an **L certificate** reflect this definition. Either certificate implies ordinary attraction. In the R condition we can always require a copy hit inside when the substring ends differently from the full word. Just run the untrimmed-right test with the same left trim. Such a copy already avoids the final position.

### Small and periodic cases

Write $a,b$ for the outside zero lengths and $u_1',\ldots,u_m'$ for the ones of the current word. Use either orientation as convenient.

* For a unary word, one position suffices if a position survives all nonempty trims. For length two use both positions.
* With one one mark it, and mark the zero next to it on the longer side, using the right on ties. A strictly longer run stays longest. On a tie, if the right run loses a zero the left run can use the following marked one by the R rule. Omit a nonexistent zero.
* With two ones let $g$ be their gap length. If $a,b\le g$, mark the second one and the first gap zero. Single-one patterns at the first one with nonempty right padding hit that zero. Without such padding they fit at the second one, or use the following marked zero if the second one was deleted on the right. If $a\le g<b$, mark the second one and the first trailing zero. The first one's patterns fit at the second one. Reflect if $b\le g<a$. If both exceed $g$, assume $b\ge a$ by reflection. Mark the first one and the first trailing zero. Patterns at the second one with right padding hit this zero and those without it fit at the first one. When trimming breaks a tie of outer runs the left zero run uses the following marked one. These choices give R certificates in the stated orientations.
* With at least three ones and all complete gaps equal, they are long since there are no adjacent short labels. The second one and its preceding zero work on every trim by [periodicity](factors.md#3-all-stopping-cases).

### Lifting through a unit difference

Let the child word $U$ come from a level $(u,u-1)$. Assume that both complete gap lengths occur. As in the [three-mark proof](factors.md#1-a-stronger-induction-hypothesis), take as parent $V$ the complete gap code, with an extra 0 on each side whose outer run has length $u$. This is a factor of the next word. The child contains $T_u(V)$, possibly with extra letters at either end.

**Lemma.** If $V$ has either certificate then so does $U$.

By reflection take an R certificate. We may assume $V$ contains `01`. Otherwise it is a single 1 followed by zeros and, in the reversed orientation, the last zero and the one give an R certificate on $0^k1$.

Number the gap between ones $j,j+1$ by $j$, the left outside gap by 0 and the right one by $m$. Lift the marked 0 to the **first** zero of its long gap and the marked 1 to the one **preceding** its short gap. Both marks are defined. Testing the singleton zero on the left trim excludes the outside gap 0 as a mark if present, since a complete long gap exists. The short mark is not the first parent letter, since `01` occurs and the left trim has to cover the singleton one. Thus its preceding one has at least $u-1$ zeros on each side even after trimming. This covers every single-one pattern with both paddings at most $u-1$.

For pure zeros a marked complete long gap always suffices. If the marked long gap is the right outside one and the last zero was deleted, its first zero still covers lengths through $u-1$. For length $u$ apply the parent test for 0 with its right end deleted and also its left end deleted if gap 0 was included. There is a complete long gap. The hit must use the following marked short label. In the child this places the marked one immediately after that complete long run, as allowed.

For the other patterns, in a fixed trim let $f,g$ be the first and last surviving one indices and $x,y$ the available leading and trailing zeros. Suppose the pattern uses ones $i$ through $j$ with $l,r$ zeros on the outside. Put $\delta=[l=u]$ and $\eta=[r=u]$. Project to the nonempty gap code on

$$
[i-\delta,j-1+\eta]
$$

inside the parent trim

$$
[L,R]=[f-\delta+[x<l],\ g-1+\eta-[y<r]].
$$

This is exactly the [endpoint projection](factors.md#2-why-the-rule-works), which removes at most one parent letter per side. Every copy there lifts with the prescribed padding. A hit inside the code works since each forced long endpoint now uses its **entire** gap.

It remains to check an extra right-neighbor hit. Use the indices $i,j$ for the new copy. The parent right end was deleted, and the final code letter equals the last parent letter by the observation above.

* If $r=u$, the final code letter is long. The extra mark is a short label and lifts to the one immediately after the pattern. This is allowed because the child lost its last zero. Indeed when $b<u$ the right cut could exclude the final label in this case only by deleting a final one and exposing a short gap, contrary to the long final label. When $b=u$ the cut excludes it only after deleting that last zero.
* If $r<u$, the extra label is gap $j$. When short, its lifted mark is the pattern's last one. When long, its first zero hits the pattern for $r>0$. For $r=0$ the final parent label is short. The right cut then excludes it only when the child lost its terminal one. The first following zero is precisely an allowed extra hit.

This proves the lemma. The asymmetric choice of a first zero is essential for this rule. The mirrored construction uses a last zero.

## 3. Excluding shorter inner words

Use the row selected in the theorem, with inner length $n$. We claim that every inner factor of length at most $n$, apart from the listed words, has one of the certificates.

As in the [direct case split](shortest.md#ruling-out-any-earlier-or-additional-examples), through $2p+3q+6$ letters there are at most four complete gaps. The small and periodic cases above apply. For the other cases take the following **L certificates** in the stated direction, reflecting the word and marks when needed. Let $F_j,E_j$ be the first and last zero of gap $j$. Complete zero runs survive both deletions. The ordinary shifts are proved in the [direct case](shortest.md#code-01). We give the trim checks since the exact threshold depends on them.

* **01.** If $a\ge q$ or $b\le q$, use $u_2',F_1$. With right padding at most $q$ single-one patterns fit at the second one. Otherwise use the first one. A transfer from the third one can fail only when $a=q$ and the first zero was deleted, with $l=q$. At the third one the preceding $q$ zeros then have the marked second one immediately to their left. All multi-one spans meet the second one.

  In the remaining case $a<q<b$, if $p\ge2q+2$ the length bound forces exactly the listed example. Otherwise mark the third one and zero number $p-q$ in gap 1. A pattern at the second one with $l>q$ meets the marked zero. The other single-one patterns fit at the third one except possibly a pattern at the first one whose right padding exceeds what remains after the third one. Such padding is at least $q+1\ge p-q$ even after a deletion, so the zero mark works. Every longer span meets the third one or crosses the first gap.
* **001 and 0001.** Use $u_{m-1}',F_{m-2}$. For a pattern missing the marked one, copy its final one to index $m-1$ if $r\le q$, or to $m-2$ otherwise. The latter hits the first zero after that one. All internal gaps to be matched are long. Moving a block of ones rightward never loses left padding here. When moving a lone terminal one left, both destinations have at least $q$ zeros to their left. The gaps used for padding survive both trims.
* **101.** Use $u_2',E_2$. Single-one patterns fit at the second one if $l\le q$ and at the third otherwise, hitting $E_2$ in the latter case. A span of ones 3 and 4 hits $E_2$ for $l>0$, and otherwise copies to ones 1 and 2. If the first one was deleted, $E_2$ immediately precedes the span as allowed.
* **010 and 0101.** In `010` reflect to have $b\le q$ unless both outside runs exceed $q$. That exception forces the listed word in the last row by length. For both codes use $u_2'$ and choose $F_1$ when $a\ge q$, $F_3$ otherwise. For $r\le q$ single-one patterns fit at the second one. For $r>q$ use the one just before the chosen zero mark. A span starting at the third one meets $F_3$ or copies to start at the first one. The right padding fits since the fourth one has at most $q$ zeros after it and the fifth at most $p$. As for `01`, if the first run shrinks below $q$ when $F_1$ was chosen, the missing case $l=q$ at the third one uses the immediately preceding marked second one. This also handles a single-one pattern moved from the fifth to the third. The span of ones 4 and 5 always copies to 2 and 3.
* **0010.** Here $a+b<q$. Use $u_3',F_2$. A single-one pattern fits at the third one for $r\le q$ and at the second one otherwise. A span missing the third one uses ones 1 and 2 or 4 and 5. Both can move to 2 and 3 when $r\le q$. Otherwise only 1 and 2 are possible and the span hits $F_2$.
* **1001.** This requires $2\in\{P,Q\}$ and at least $2p+2q+5$ letters, possible only at equality in the second row.

Thus repeated projection of any three-mark factor must get past all $d$ initial levels, arriving at a listed word or at a strictly longer inner word.

## 4. Comparing lengths after expansion

For any inner word with length $s$, number of ones $z$ and number $e$ of endpoints carrying a one, $T_u$ gives $us-z$ zeros and $s-1+e$ ones, with the same endpoint letters. Hence the length after all outer maps is

$$
C(s,z,e)=A s-(A-B)(z+1-e).
$$

This follows by substituting the two counts into the formula for the preceding maps. Starting at $A=B=1$, every step has new difference equal to the old $A$, so $A>2(A-B)\ge0$. Extending any intermediate word at one end strictly increases its eventual length, since a letter adds at most one interior one. Consequently equality for a fixed inner word requires exactly $T_u$ at every step.

A longer inner word could in principle be richer in ones. It suffices to show $z-e\le h+2(s-n)$ for $s>n$. Then $C(s,z,e)$ strictly exceeds the listed length.

* With at most four ones this is immediate. With five it follows for rows two and three. In row one five ones require at least $2p+2q+5$ letters, exceeding $n$ by more than one.
* With six or more ones the first six alone need at least $2p+3q+7$ letters, by exclusion of `10101`. This gives the inequality for six in all three rows. Each subsequent one costs at least two more letters.

This proves minimality and uniqueness up to the stated reversal.

## 5. An exact test for one map

The neighbor condition also gives a criterion independent of the run parameter. Let $v$ be **any** word with both letters and no `11`. No directive assumption is needed. A two-sided certificate allows both neighbor rules, each only when its respective end is deleted.

**Proposition.** For every $u\ge2$, $T_u(v)$ admits an ordinary pair exactly under the following condition.

* When $v$ has equal endpoint letters, it has an L or R certificate.
* When its endpoints differ, it has a two-sided certificate.

In particular pair existence is independent of $u$ for this specific expansion. This makes no assertion about the number of pairs.

**Necessity.** Project the two marks as in Section 1. For a test substring $s$ in a trim of $v$, start with $T_u(s)$. If the left end was deleted and $s$ starts like $v$, prepend the opposite letter. Do the analogous operation on the right. The original occurrence supplies these extra letters. At a long gap the neighboring delimiter is a one, and next to a short gap there is a zero from the adjacent long gap. Every occurrence of the enlarged test now projects into the requested trim. A hit on an extra character projects to the neighboring parent position of opposite type. For example, an extra delimiter at a long run can be marked only when it also bounds a short run.

When the endpoint letters agree, extra hits on the two sides would require incompatible placements of the same mark. For endpoint 0 they would use the two different delimiters of the marked short gap. For endpoint 1 they would use the first and last zeros of the marked long gap, distinct since $u\ge2$. Hence one direction suffices throughout.

**Sufficiency.** The one-sided cases follow from Section 2, whose proof used only the gap lengths and absence of `11`. For `010` in particular the image has just two ones, so use the two-ones base case. For different endpoints take $v$ starting with 0 and ending in 1, reflecting if necessary. If $v=0^k1$ there is already an R certificate on its last zero and its one. Otherwise place the zero mark at the **first** zero of its long run and the one mark at the **following** delimiter of its short run.

Only ordinary attraction on $T_u(v)$ is required. The initial outer run has length $u$ and there are no trailing zeros. For a nonempty projection in Section 2, use the two-sided certificate. Ignore a trim on any side where the test word and parent have different endpoint letters, since every copy avoids that endpoint anyway. Internal hits work as before. An extra left hit is possible only for $l<u$ on a pattern whose gap code starts long. The preceding short gap has its following delimiter at the pattern's first one. An extra right hit is possible only for $0<r<u$ on a code ending short. The following long gap has its first zero inside the pattern.

Pure zeros are covered. A single one with both paddings below $u$ can use the marked delimiter unless it is the very last one and $r>0$. In that case the marked long gap cannot be the initial gap. Otherwise the parent marks would be the two endpoints, missing `10`, which occurs because $v$ has at least two ones. Use the one before the marked long gap. Its left padding fits and its first following zero is marked. This proves the proposition.


## Verification and literature

```sh
mkdir -p .lake/build/lib/lean/Parry
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/Parry/GapLift.olean Parry/GapLift.lean
lake env lean -t0 -DwarningAsError=true Parry/Delayed.lean
python3 -B Parry/delayed.py --extended
```

[Lean](Delayed.lean) checks the conditional hit transfer, both right-end exceptions, composition of lengths and the length comparison. The reduction of words to gap codes, the small certificates and lower bounds remain hand proofs. The [extended checker](delayed.py) tests 6,668 inner certificates, 7,502 pair lifts over 2,465 children and the full shortest sets by direct pair enumeration on 29,693 parameter and factor cases. For the proposition it also compares the criterion with direct enumeration at both $u=2$ and $u=3$ on all 4,162 eligible parents through length 15. Of these, 1,222 fail to admit a pair on either image. These finite checks supplement the proof.

The relevant [Parry paper](https://doi.org/10.46298/dmtcs.16852) gives prefix results. The unit maps are familiar Sturmian morphisms, but the inner words here can already be unbalanced. The [search record](../research/log/2026-12-30.md) covers nearby results and limitations. The formula is a research draft with priority open to correction.
