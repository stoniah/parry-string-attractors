# How many substring lengths can change slope after several edits?

31 December 2026 · [Binary generator](spread.py) · [Exact verifier](spread_check.py) · [Local Lean proof](Spread.lean) · [Audit and prior work](../Audit2026/sensitivity.md)

The [single-coordinate construction](batch.md) concentrates the entire worst-case change at one length. This leaves a different question. Can one force many distinct lengths to change at once, and how large can the change at the $s$-th most affected length be?

## 1. Proposed results

Use the [batch model](batch.md#1-proposed-bounds). Write $d_j$ for the number of different length-$j$ factors, with $d_0=0$ and zero beyond the text. Set $\kappa_j=d_{j-1}-2d_j+d_{j+1}$ for $j\ge1$. Call $j-1$ its depth. The budget permits at most $k$ letter edits or moves of contiguous blocks, $1\le k\le n$, where $n$ is the larger input length. The same results hold for up to $k$ joins or their reversals on a collection of total length $n$, counting the union of factor sets. Each lower bound works separately with substitutions, deletions, insertions, single-letter moves, or joins, over two letters.

Sort the absolute changes $|\Delta\kappa_j|$ in nonincreasing order, padding with zeros. Let $A_s$ be the maximum possible value at rank $s$. All logarithms are binary. Put

$$
L=\log(2n),\quad F=\min\{n,\sqrt{nkL/\log(2+n/(kL))}\},\qquad
H(x)=\frac{(n/x)\log(2n/x)}{\log(2+n/(kx))}.
$$

**Theorem 1 (support and ranks).** Uniformly for sufficiently large $n$, the maximum number of changed indices is

$$
\Theta(S),\qquad S=\sqrt{\frac{nL}{\log(2+\sqrt{n/L}/k)}}.
$$

For an absolute $c>0$ and $1\le s\le cS$,

$$
A_s=\Theta\left(\frac{\min(F,H(s))}{s}\right).
$$

The upper bound holds through $s=n$. This gives the full order of the support and a rank estimate up to a constant fraction of that scale. It does not specify the last nonzero rank exactly. Different ranks can use different input pairs.

For one edit the support has order $\sqrt n$. Already at $k\ge\sqrt{n/L}$ it has order $\sqrt{nL}$, matching the [static maximum](corners.md). The sum of magnitudes can continue to grow after this saturation.

**Theorem 2 (one band).** Restrict the ranking to $m\le j-1<2m$. Put $P=\min(km,H(m))$. For $32768(2+\lfloor\log n\rfloor)\le m\le n/512$ the maximum at rank $s$ has order $P/s$ for $1\le s\le c'\min(m,P)$ and an absolute $c'>0$.

## 2. Upper estimates

By [batch §2](batch.md#2-a-direct-bound-on-any-band-of-lengths), the absolute sum in any such band, even for $1\le m\le n$, is $O(P)$. This proves the band upper bound. Summing from a depth $x\ge1$ gives $O(H(x))$, because

$$H(2^i x)\le (1+i)2^{-i}H(x)$$

while $2^ix\le n$. Indeed the numerator drops by at least $2^i$ and the original denominator is at most the new denominator plus $i$. Depth zero costs $O(k)$ by locality of letters and adjacent pairs.

The total is $O(F)$ by [the batch theorem](batch.md). One can also derive this without its script construction. Write $r=n/(kL)$ and $t=\max(L,F/k)$. If $r\le2$, then $t=L$, $F=\Theta(n)$ and $H(t)=\Theta(n)$. Use the linear bound from the signed records. Otherwise put $D=\log(2+r)$, so $t=L\sqrt{r/D}$ and $n/t=k\sqrt{rD}\ge\sqrt{n/L}$. Hence $\log(2n/t)=\Theta(L)$ and $\log(2+n/(kt))=\Theta(D)$, giving $H(t)=\Theta(F)$. Sum the $km$ estimates below $t$ geometrically and use the tail estimate above it.

For $s\ge2$ discard depths below $\lfloor s/2\rfloor$. At least half the top $s$ entries remain, of total weight $O(H(s))$. Here and below $H$ is decreasing and constant-factor dilations within $[1,n]$ change it by bounded factors. This follows directly since $R/\log(2+R/k)$ increases in $R$. For $s=1$ use $H(1)=\Omega(n)$. This proves the rank upper bound.

Put $Z=\log(2+\sqrt{n/L}/k)$. Since $n/S=\sqrt{n/L}\sqrt Z$, the denominator at $S$ lies between $Z$ and $Z+\frac12\log Z$. Thus $H(S)=\Theta(S)$. Below $\lceil S\rceil$ count each depth once. Above it each nonzero integer costs at least one unit of the tail bound. This proves the support upper bound.

## 3. Spreading a binary construction

Choose powers of two $h=2^b\ge32$ and $1\le f<h$ (including $f=1$), integer $d\ge1$, and write

$$K'=fh^{d-1},\qquad N=K'dh.$$

Assume $1024hd\le m$, $16K'hm\le n$ and $K'\le k$. Given an integer $1\le q\le\min(m/1024,N)$, we will make at least $q/256$ distinct depths in the band lose at least $N/(64q)$ in their coefficients.

### Records and positions

Use the [binary records and four operations of batch §4](batch.md#4-a-single-large-coefficient-over-two-letters), with the following changes. Bundle numbers are $0,\ldots,f-1$. Helpers have left and right vectors $x,x$ for all $d$-digit base-$h$ vectors. For each $(d-1)$-digit vector $z$ make one edited record with vectors $(z,h-1)$ and $(0,z)$. Place a helper first. For substitution, deletion and move, also make an untouched copy of each edited record in its **old** form with a distinct serial number. This preserves the extension pairs at the old marker. For joins no such copy is needed.

Each record consists of a reversed left arm, marker and right arm. Put `01111110` before, between and after records. Helpers and final edited markers are `011100`. Substitute from `011110`, delete from `0111100`, or move a one from the latter to the following separator, making seven consecutive ones. For joins initially split the marker as `01` and `1100` in separate documents. Reverse deletions for insertions. There are at most $(h+2)K'$ records of length less than $2m$ including a following separator. Pad the beginning with zeros to make the larger length exactly $n$.

Set $a=\min(q,d)$, let $g$ be the largest power of two at most $q/a$, and take $\ell=\min(h,g)$ and $c=g/\ell$. Thus $c\mid K'$, $\ell\mid h$ and $q/2<Q=ac\ell\le q$. Set

$$B=\lceil m/2\rceil,\qquad G=16(h+c\ell),\qquad W=B+\lfloor m/4\rfloor.$$

Arms are zero arrays of length $W$, indexed from zero outwards. Put the bundle in the $2b$ positions immediately before $B$. Put the distinct positive serial in the final $2t'$ positions, where $t'$ is the bit length of the record count. Both fields use binary digits followed individually by zeros.

For digit $i=1,\ldots,d$ use a code on the bundle and the $d-1$ completed digits. In base $h$ concatenate the bundle, the first $i-1$ left digits, and the last $d-i$ right digits. On the left replace the final $d-i$ digits by zeros and reduce modulo $c$ to get $C_L$. On the right keep only the final $d-i$ digits and reduce modulo $c$ to get $C_R$. These are functions of one arm each. Their low bits are disjoint, so $C_L+C_R$ is the whole code modulo $c$ without overflow.

For a left digit $u$ and a right digit $v$ at original index $i$, respectively place a single one at

$$
\begin{aligned}
X_i(u)&=B+G(i-1)+6u+4\big(\lfloor u\ell/h\rfloor+\ell C_L+c\ell\lfloor(i-1)a/d\rfloor\big),\\
Y_i(v)&=B+G(d-i)+6(h-1-v)+4\ell C_R.
\end{aligned}
$$

The right traversal is in reverse index order. Within a level, with the completed digits fixed, positions increase strictly on the left and decrease strictly on the right. From one traversal level to the next the term involving $\lfloor(i-1)a/d\rfloor$ on the left cannot decrease, while $6(h-1)+4(c\ell-1)<G-1$. Thus the first differing digit separates prefixes, with isolated ones throughout.

Examine the $Q$ depths

$$
T+4j,\quad 0\le j<Q,\qquad T=2B+6+G(d-1)+6(h-1).
$$

They belong to $[m,2m)$. In detail, $dc\ell\le\max(d,q)$, so $Gd\le m/32$ and $Gd+6h+4Q<m/16$. Also $2t'\le 2((d+1)b+1)<m/32$. All digit tests end before the serial field.

### Why only digit tests matter

Compute $\kappa_{p+1}$ at depth $p$ as the sum over length-$p$ words of the number of distinct two-sided extension pairs minus the two one-sided counts plus one. Unique occurrences contribute zero unless they form a whole document. No split document here has a target length. The first includes a helper, successive cuts enclose at least two arms and a separator, and a final fragment without another record is shorter than $m$.

As in [batch §4](batch.md#4-a-single-large-coefficient-over-two-letters), a complete separator fixes its location by a visible serial field on at least one side, with zeros before the initial separator. Long factors confined to the initial padding and a proper separator prefix have unchanged extensions. Away from this padding the tested length exceeds an arm plus two tokens. Any relevant repeat therefore has a complete marker and both extensions at every occurrence. The runs of three or four ones fix its marker alignment. A partial marker beside a document split cannot occur in a word this long without a separator.

Nonzero order requires branching on both sides. A branch requires at least $B-2b$ letters on that arm. The other side then has less than $B+m/16+2b<W-2t'$ available, so neither branch can reach a serial field. If one branch tests the bundle, the other arm already reveals that bundle because $p\ge2B+7$ and the marker length is at most seven. Thus both tests are digit positions. Untouched copies ensure that all old-marker pairs in this region persist, and their serial differences are invisible.

### Count signed changes, including cancellation

At an ordinary marker let $k_1,k_2$ be the numbers of completed digits on the left and right. The letters already seen determine these digits. For a branch, compare to an occurrence having a one at the branching position. Every other matching record has identical earlier digits, since otherwise the first differing one would have been seen. The two next tests admit precisely values at least $u$ on the left and at most $v$ on the right.

* If $k_1+k_2<d-1$, helpers realize all possible pairs since the tested digits are independent. There is no change.
* If $k_1+k_2>d-1$, the completed digits determine at most one helper and at most one edited vector in that bundle. Starting from at most one pair and ending with at most two gives no positive change. For two distinct pairs the order is either zero or $-1$.
* Otherwise the tests have the same original index $i=k_1+1$. The completed digits specify a vector $z$ and the bundle. Helpers use each value in $[u,v]$. If $u>v$ there is no helper and at most one edited record. If $v=u+1$ the depth differs from $T$ by two modulo four, so it is absent from the sample. If $v\ge u+2$, helpers already supply $(1,0),(0,1),(0,0)$. A gain can only come from the edited pair $(1,1)$, fixing both tests to its own digits. This gives at most one gain per edited record per level.
* On the diagonal $u=v$ only the helper pair $(1,1)$ occurs initially. Write $z_0=0,z_d=h-1$. The edited record adds $(0,0)$ precisely for $z_{i-1}<u<z_i$. Then the loss is one. All other cases give zero. Different counted factors are distinct since the marker offset identifies the test once the completed prefix is read, and the two prefixes recover the bundle and $z$.

These local sign calculations and the excluded residue have [Lean proofs](Spread.lean). The total diagonal loss is the [same triple count as in batch §4](batch.md#4-a-single-large-coefficient-over-two-letters), namely $K'(h-2)$ for $d=1$ and $K'(d+4)(h-1)(h-2)/(6h)$ otherwise. It is at least $N/16$.

Each diagonal event lands at

$$j=c\ell\lfloor(i-1)a/d\rfloor+\ell(C_L+C_R)+\lfloor u\ell/h\rfloor.$$

At a fixed level the code has $K'/c$ preimages per value, and each digit class has $h/\ell$ choices. At most $\lceil d/a\rceil$ levels share a slot. Thus at most $2N/Q$ **diagonal** losses land in a slot. Let $b_j$ count these losses minus possible gains at equal levels. The actual decrease is at least $b_j$, and can be larger from other levels. We have

$$\sum_j b_j\ge N/16-K'd\ge N/32,\qquad b_j\le2N/Q.$$

If fewer than $Q/128$ slots reached $N/(64Q)$, the sum would be less than $N/32$. This gives the promised spread. A positive contribution at some slots is entirely compatible with the bound.

## 4. Fitting the parameters

For the band of Theorem 2 put $R=n/m$ and $K=\min(k,\lfloor R/512\rfloor)$. Choose the largest power of two $h\ge32$ satisfying

$$16Kh\le R,\qquad 1024hd\le m,\qquad d=1+\lfloor\log_h K\rfloor.$$

The choice 32 works. Take the largest power of two $f\le K/h^{d-1}$, so $K/2<K'\le K$. Then $N=\Omega(P)$. Indeed doubling $h$ cannot increase $d$. Failure of the second inequality on doubling gives $hd>m/2048$, enough even when $K<k$ since then $K\ge R/1024$ and $m\ge\log(2R)$. Failure of the first gives $Kh>R/32$, $R<32h^{d+1}$ and $h\le\max(64,R/(16k))$. Thus $d=\Omega(\log(2R)/\log(2+R/k))$ and $N=\Omega(H(m))$. Choose $q=256s$ for a sufficiently small constant range $s\le c'\min(m,P)$. Section 3 then gives at least $s$ slots of size $\Omega(P/s)$.

Finally take $m=\lceil C\max(s,t)\rceil$ with $t$ from §2 and a sufficiently large **fixed** $C$. For $s\le S$ this lies in the band theorem's range for all sufficiently large $n$, since $S,t=O(\sqrt{nL})$. Then $km\ge F$ and $H(m)=\Theta_C(\min(H(s),F))$. Also $F=\Omega(S)$, by comparing $H(t)$ to $H(S)$ when $t\le S$, and using $F=kt$ when $t>S$ for large $n$. Choose $C$ first so that $s\le c'm$, then restrict $s\le cS$ for a sufficiently small absolute $c$ to ensure $s\le c'P$. This proves the rank lower bound and, by taking $s=\lfloor cS\rfloor$, the support lower bound.

## Example and verification limits

With $h=32,d=1,f=2,m=65536,q=64,n=2^{26}$ the construction uses two substitutions. Of its 64 target depths, 60 have a unit drop and four do not change. The same counts hold for the deletion, move and join versions. This illustrates the construction lemma directly, without invoking the more conservative parameter selection in §4.

Run `python3 -B DynamicBWT/spread_check.py --extended` and `lean -t0 -DwarningAsError=true DynamicBWT/Spread.lean`. The verifier groups binary factors by their exact internal gaps between ones, then counts all possible flanking zero lengths by a union of rectangles. It uses no predicted marker alignment. The [audit](../Audit2026/sensitivity.md) separates experiments, priority and the informal parts of this proof.
