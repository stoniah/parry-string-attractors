# Pair counts under repeated shortest expansions

30 December 2026 · [Earlier one-step existence test](../Parry/delayed.md#5-an-exact-test-for-one-map) · [Executable formula](tight.py)

Take **any** binary word $v$ containing both letters and avoiding `11`. It need not be balanced. Write each zero as a run of $u$ zeros (long), each one as a run of $u-1$ zeros (short), $u\ge2$. Separate runs by a one. Add a one at an outside end exactly when its run is short. Call the result $T_u(v)$. The endpoint letters stay unchanged.

**Theorem.** For any nonempty list $u_1,\ldots,u_h$, applied in that order, the final word has a two-position string attractor if and only if $T_2(v)$ does. Here are exact counts, also in cases where the answer is zero.

Write $K=2^h$, $U=\prod_i u_i$. For a set $D$ of sides, let $C_v(D)$ consist of all pairs, one mark of each type, passing the following test. In each of the four words obtained by optionally deleting the first and last letters, every nonempty substring must have a copy containing a mark. At a deleted side belonging to $D$, a mark immediately outside the copy on that side can also count if its letter differs from the adjoining letter of the copy. A deleted position can supply this extra hit. All coordinates refer to the untrimmed word.

Let $c,l,r,b$ count $C_v(D)$ for $D=\varnothing,\{L\},\{R\},\{L,R\}$ respectively. Put $L=U$ if the first letter is zero and $L=K$ otherwise. Define $R$ similarly at the last letter. Put $B=1$ for different endpoints and $B=0$ for equal endpoints. Except for $0^j1$ and its reversal, the number of ordinary attracting pairs in the final word is

$$
KUc+L(l-c)+R(r-c)+B(b-l-r+c).
$$

For the exceptions it is

$$
\begin{cases}
(j-1)(K/2)(U+1) & j\ge2,\\
(U/u_1)((K/2)(u_1-1)+1)& j=1.
\end{cases}
$$

In particular the count for `01` is 9 for $(2,3)$ and 10 for $(3,2)$. In all other cases up to reversal, only the depth and product matter for fixed input.

## Transfer with specified placements

First exclude $0^j1$ and its reflection. Write $w=T_u(v)$, $q=u-1$. Testing $0^u$ forces the zero mark into a long run. Testing $1 0^q 1$ forces the one mark to bound a short run. Because short runs cannot be consecutive, these two runs are uniquely determined. Project the marks to their two letters in $v$. A lift specifies the offset $1\le t\le u$ of the zero from the left, and the preceding or following delimiter of the short run. These give $2u$ distinct choices per pair.

Define an enabled set $E$ by the following table.

| Side | Endpoint zero | Endpoint one |
|---|---|---|
| Left | following delimiter | $t=u$ |
| Right | preceding delimiter | $t=1$ |

For a fixed lift the following two tests are exact.

1. Ordinary attraction in $w$ is equivalent to membership of the projection in $C_v(E)$.
2. Membership in $C_w(D)$ is equivalent to membership of the projection in $C_v(D\cap E)$.

**Necessity.** For a parent substring $s$ in a specified trim, start with $T_u(s)$. Every occurrence identifies its run sequence uniquely. A boundary long run uses all $u$ zeros and a boundary short run uses both delimiters. A hit inside projects inside $s$, since a delimiter of a short run cannot bound a second short run.

In test 2 take the same deletions on the child. In test 1 instead, for each deleted parent side where $s$ starts or ends like $v$, extend $T_u(s)$ by the single adjoining letter. This letter is fixed. It is a delimiter next to a long run and a zero next to a short run. In either test the given copy supplies the required child substring, and every copy of it avoids the excluded parent positions. For sides where the endpoint letters differ, one may omit the deletion there, since all parent copies already avoid that endpoint.

An outside hit at a long run can only come from the facing delimiter of a neighboring short run. At a short run it can only come from the facing extreme zero of a neighboring long run. These possibilities project to opposite letters and give exactly the table, with the additional restriction to $D$ in test 2.

**Sufficiency.** Consider any child query, including the permitted deletions in test 2. For a query containing ones, take the labels of its complete intervening runs, adding a zero label at an end precisely when the padding at that end is $u$. If this gives nonempty $s$, its core $T_u(s)$ is contained in the query. Beyond a long end the query can have a delimiter and up to $q$ more zeros. Beyond a short end it can have up to $q$ zeros. Every nonboundary copy on that side has the required extension, even after deleting the child's outside letter. Indeed an outer long run still has $q$ zeros after deletion, and an outer short run loses only its delimiter.

Exclude a parent endpoint if the corresponding letters agree and either an extension is required there or that child endpoint has been deleted. Otherwise omit the exclusion. All copies in this parent trim lift. An internal marked letter supplies a hit in the core. An allowed neighboring hit maps by the table to the immediately adjoining child letter. That letter either lies in the extension or supplies the licensed opposite-letter hit in test 2.

There are two residual types of query.

* For pure zeros use the full run test $s=0$ whenever length $u$ is present, and shorten a hit at the appropriate end. With at least two parent ones some internal long run survives. With a single interior one the only loss of all full runs is `010` with both ends trimmed. If the marked zero was deleted on the left, the parent test for `0` with only the left end deleted forces the marked short run's following delimiter and left permission. This delimiter neighbors the surviving right run of length $q$. Reflect for deletion of the marked zero on the right.
* A query $0^i1 0^j$ with $i,j\le q$ can use the marked delimiter if internal. Both adjacent runs still have enough zeros. Suppose the marked delimiter is the very first letter. The parent starts with one and has another one. The parent singleton `1` after deletion on the left forces a marked long run immediately before some other short run, with $t=u$ and left permission. When $i>0$ center at the delimiter between these two runs. For $i=0$ use the marked first letter when present. If deleted, use the same later center and the marked zero immediately before it. The last-letter case follows by reversal.

This proves both transfers.

## Composition

Each image still avoids `11` and has at least two ones. Thus after the first step the transfer always applies. Working back from the final ordinary test intersects the enabled sets of all levels. Of the $KU$ placement sequences, $L$ retain left permission and $R$ retain right permission. Both survive in precisely $B$ sequences, since equal endpoints demand incompatible choices and different endpoints specify both choices uniquely at each level. Grouping by the intersection proves the formula. At each later level choose a placement preserving every side enabled at the first step. A single side just requires the specified extreme offset or delimiter, and if both sides were enabled the endpoint letters differ and both choices are compatible. Endpoint letters persist. The intersection therefore equals the original enabled set, even if a later level has no interior offset. Thus existence stabilizes immediately and is independent of the parameters.

## Exceptional starts

By reversal consider $v=0^j1$. The first image is $(0^u1)^j0^q1$. We count $c',l',r',b'$ on this image for use at the remaining levels.

For $j\ge2$ the first long run cannot be marked. After the left deletion a full long run remains, and neither of the short run's delimiters immediately precedes a full long run. Each of the other $j-1$ runs permits every offset with the preceding delimiter of the short run. With its following delimiter the test `10` forces $t=1$ and deleting the final letter forces right permission for the singleton `1`. These conditions suffice. For queries with nonempty projected code the preceding sufficiency argument applies, since any noninitial zero and the sole one pass even the strict four parent trims. Indeed pure zeros can use the chosen zero, and every substring containing the one uses its unique position. For weak single-one queries the preceding delimiter works directly if marked. If the last letter is marked, use it for zero right padding when present. With positive right padding use the delimiter before the marked long run, hitting its first zero. With zero right padding and the last letter deleted the same zero supplies the licensed right hit. Hence

$$
c'=l'=(j-1)u,\qquad r'=b'=(j-1)(u+1).
$$

For $j=1$ the only `10` forces the internal delimiter to be marked. All offsets work except that $t=1$ needs left permission after left deletion. Indeed every pattern containing a one can use the internal delimiter, even if its only displayed one is terminal, because the initial run retains at least $q$ zeros. Pure zeros use the initial run while its mark survives. If that mark disappears, use the short run with the internal delimiter as left neighbor. Thus $c'=r'=u-1$ and $l'=b'=u$.

The ordinary first-step counts are $(j-1)(u+1)$ for $j\ge2$ and $u$ for $j=1$ by the same arguments (for the first-run exclusion in the ordinary case use $1 0^u$). Substitution into the formula for the remaining levels gives the stated exceptions, always positive.

## Checks

`python3 -B Sturmian/tight.py --extended` compares the formulas with direct pair enumeration in 2,975 word and directive cases, through initial length 11. It also checks the transfer on the actual sets of positions for 5,750 choices of parent, parameter and test type. This is a hand proof. The [literature record](../research/log/2026-12-30.md) describes the scope of the priority search. Arbitrary extra padding at either end falls outside this count.
