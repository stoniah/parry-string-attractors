# One subsequence for every continuation

31 December 2026 · [Selector](universal.py) · [Definition-based test](../../Audit2026/edit_check.py) · [Independent second check](../../Audit2026/envelope_check.py) · [Lean projection lemma](../../Audit2026/Universal.lean)

Research draft. The order and size bounds are hand proofs. This strengthens the [prefix comparison](edit-window.md#4-separating-a-prefix-from-a-suffix-in-bbwt) by choosing all deletions before the extension is known.

## 1. Statements

Fix a nonempty word $P$ of length $p$ over an ordered alphabet. Let $T$ denote circular BWT, BWT with a fresh least sentinel, or BBWT. Use linear run counts and sort BBWT rows by infinite repetition of rotations of the nonincreasing Lyndon factors. A row is identified by its **start** in the source text. Projecting an output on a set of starts means keeping the labels emitted by those rows in sorted order.

**Extensions.** There is a set $I$ of $p-O(\sqrt p)$ old starts, computable from $P$ alone, such that projecting $T(PV)$ on $I$ gives the same word for **all** finite continuations $V$, including the empty word. Even the lengths of the continuations need no bound. One may use the same set of starts for the three conventions. Each convention has its own projected word.

This order of loss is sharp even if the adversary must commit to a positive extension length $q$ in advance. For each sufficiently large $p$ there is one binary $P$ for which, for every $q\ge1$, the single continuation $V=10^{q-1}$ forces

$$
|T(P)|-\operatorname{LCS}(T(P),T(PV))=\Omega(\sqrt p)
$$

for all three conventions. This lower bound allows arbitrary alignments.

**Replacement sites.** For either ordinary convention fix $1\le k\le p$ distinct positions in $P$. Replace each designated letter independently by an arbitrary word, possibly empty. Track the other positions through the replacements. A single set of undesignated starts again spells a fixed projected word for every choice, with loss from $|T(P)|$ at most

$$
O(F(p,k)),\qquad F(p,k)=\min\left(p,\sqrt{pkL/\log_2(2+p/(kL))}\right),\quad L=\log_2(2p).
$$

The worst loss has this order, even for unrestricted choices of common subsequence in the full outputs. The [binary substitution examples](bw-distance.md#3-binary-records) use at most $k$ sites. Include the changed positions and fill up to $k$ sites arbitrarily. The original and edited texts are both allowed. Their transformed lengths agree, so their LCS deficit is half their output distance. No BBWT replacement analogue is asserted.

## 2. A filter independent of the final keys

Take reference cycles of total length $p$ with labels given by cyclic predecessors. Designate up to $c$ disjoint stretches, each on one cycle. Other retained positions will always have exactly their reference keys. For a stretch row with $r$ symbols remaining, including that row, every admissible key agrees with the cyclic reference for at least $r$ symbols. Omit a fixed set of $b$ exceptional positions to ensure label agreement. Count even omitted positions when measuring $r$. New rows play no role.

Use the [weighted count](bw-distance.md#2-a-weighted-count-of-matched-edges) in the following form. Fix $D\le U$. Omit stretch starts with $r<D$. Declare the rest near if in a stretch with $r<U$, far otherwise. This designation stays fixed even when an individual extension happens to preserve a near key exactly.

* For each length-$U$ prefix choose a modal predecessor among **all** reference rows in that class. Omit far rows with other labels. The [context estimate](optimal.md#2-few-rows-need-exact-ranks) charges $O(pL/U)$.
* Among survivors take a maximal matching of pairs with equal length-$D$ prefixes, unequal labels and at least one near endpoint. Omit both endpoints of every edge.

For any two surviving rows of different labels either their $D$ prefixes differ or both are far and their $U$ prefixes differ. Their strict order is therefore fixed. This property persists under **any further restriction** of the selected set. The sorted label word is fixed because one permutation can be brought to another by swapping only inverted pairs, all of which have equal labels. [Lean](../../Audit2026/Universal.lean) proves this last inference for arbitrary families of permutations under the prefix-order and filtering hypotheses.

For clarity, let $m$ be the matching size. Shift the two ends of each edge by $j<D$ around their reference cycles. The shifted ends are distinct at this depth. The shifted near end stays within the last $U$ positions of its own stretch since $r\ge D$. The two equal backward contexts of length $j$ have mass $M$ in the reference cycles. The two length-$(j+1)$ contexts have different initial symbols, hence masses $u,v$ with $u+v\le M$. Charge $(a+1)u^av\le M^{a+1}$ using $a$ extra copies of each mass in the union of the last-$U$ pools and one ordinary copy everywhere. Unused masses are nonincreasing. Telescoping at depths $0,\ldots,D-1$ gives

$$
(a+1)^{mD}\le p^{p+acU}.
$$

With $R=p/c$, $\ell=\lfloor\log_2 p\rfloor+1$ and $H=R/\ell\ge16$, take $a=\lfloor H^{1/4}\rfloor$, $g=\lfloor\log_2(a+1)\rfloor$, and round $\sqrt{R\ell/g},R/a$ down to powers of two for $D,U$. Since $a^2g\le H$, the unrounded depths satisfy $a\ell\le\sqrt{R\ell/g}\le R/a$. Thus $acU\le p$, $pL/U=O(cD)$ and $m=O(cD)$. Total omissions are $O(b+F(p,c))$. If $H<16$, $F(p,c)=\Omega(p)$ and even the empty projection suffices. For no stretches one can simply retain all exact rows.

For both ordinary transforms take one cycle $P$, omit the first position and the sentinel row if present, and use one stretch $P$. For replacements use the maximal untouched stretches, dropping each first start as well as the designated sites and any sentinel. There are at most $k+1$ stretches and $2k+2$ omissions before filtering. The formula gives $F(p,c)=O(F(p,k))$ for $c\le k+1$, and $F(p,k)=\Omega(k)$. A surviving start maps to its corresponding untouched position in each new text.

## 3. Locating the entire variable part in BBWT

Append a formal symbol $\top$ greater than every symbol of $P$. Write the final Lyndon factor of $P\top$ as $Z\top$, so $P=AZ$. This factor is the least nonempty suffix and includes at least one old letter. The construction is deterministic and independent of $V$.

If a Lyndon factor of $PV$ crosses the join, write it as $YB$ with $Y$ a nonempty suffix of $P$ and $B$ a nonempty prefix of $V$. Then **$Y\top$ is Lyndon**. Indeed, for each proper nonempty suffix $y$ of $Y$, the first $|y|$ symbols of $Y$ cannot exceed $y$ because $YB<yB$. In case of equality the next symbol of $Y$ beats $\top$. The single-letter suffix $\top$ is larger too. Consequently the least suffix of $P\top$ cannot begin strictly inside $Y\top$. Thus $Y$ lies entirely in $Z$.

Clipping a crossing factor to its old prefix leaves all earlier factors unchanged. Its first clipped factor is a prefix strictly smaller than the crossing factor. The cut is even at the start of an equal-factor block in the old factorization, since a preceding copy would be smaller than the crossing factor. Apply this observation also to $Z\top$. All factors in $A$ stay exact for every extension. If there is no crossing, the entire old factorization stays intact.

Use the cycles of the factors in $A$ and **one auxiliary cycle $Z$**. In the old factorization of $Z$ there are $O(\log(2p))$ blocks. By the [clipped-prefix lemma](rotation-index.md#why-there-are-few-distinct-factors), after the first block $v^e$ the remainder is a proper prefix of $v$. Repeating halves the remaining length at each step. Each old cyclic reading in $Z$ therefore agrees through the end of $P$. Each new reading there either stays unchanged or lies inside the single crossing factor and also reads through the end of $P$. Omit the old block starts in $Z$. Every remaining label there is the physical predecessor, including the first position of a later identical copy. The filter with one stretch $Z$ proves the assertion. Intersect the ordinary and bijective selections for a common set of starts.

**Tracking positions of the emitted letters.** The returned indices identify starts. To select fixed old positions of the letters themselves, use $i-1$ for an ordinary retained start $i$ (zero-based). In BBWT use the actual cyclic predecessor in $A$, and $i-1$ in $Z$. These positions are distinct. At a later copy head in an intact equal block, the letter at $i-1$ is emitted at the previous copy head. That row has the same key and label as the selected row. If swallowed, the whole block is swallowed and the letter is emitted at $i$. Replacing occurrences inside equal-key groups thus leaves the projected spelling unchanged. Using raw start indices as if they were emitted positions can fail. The [third test](../../Audit2026/selector_check.py) checks this conversion and catches that mutation on $00010$ followed by $11$.

**Why the qualification about labels matters.** Take $P=000(01)^m$ and the two continuations $001,111$. Both extended words are Lyndon by their unique leading four zeros. Among the $m$ displayed copy starts, comparing a shorter and longer remaining chain of copies pits the continuation against $01$. Their strict order reverses in all three transforms. Preserving a fixed order of row identities would lose at least $m-1$ positions. The theorem preserves the word of labels.

## 4. Sharp loss for every positive extension length

Use the [period-three quartet](oscillation.md#2-a-period-three-tail), $h=\lfloor\sqrt p/8\rfloor$, $m=h+2$, with $P=X01$. Increase the initial zero count $z$ to obtain exactly $p$ letters. This is possible for all sufficiently large $p$ since the required length at $z=5$ is $4h^2+O(h)$. Appending the first 1 drops exactly $2h$ runs in every convention. Put $Y=X011$, a Lyndon word ending in 1.

* Circularly, appending zeros to $Y$ rotates to increasing $z$, with the same run count.
* In BBWT each added zero is a singleton factor. Together these add at most one run at the front.
* For the sentinel transform, appending $j$ zeros preserves the order of the old nonempty suffixes. At a proper-prefix comparison the shorter side continues with $0^j\$$, smaller than the nonempty residual ending in 1 followed by $0^j\$$. The new zero suffixes and sentinel precede all old nonempty suffixes. The old initial $1\$$ becomes $0^j1\$$, adding at most one run.

Thus the drop is at least $2h-1$. Inserting a letter cannot decrease runs and one deletion removes at most two runs. Every alignment must delete at least $h$ old letters, irrespective of how much new material is inserted.

## 5. Computation and scope

With word-size indices and ordered comparisons and unit-cost index arithmetic, the selection takes $O(p\log(2p))$ time and $O(p)$ words. Sort the alphabet once, compute the two factorizations by Duval's algorithm and use Boolean arrays for omissions. Double cyclic prefix lengths using pairs of integer ranks and doubled successor jumps. Counting sort twice per level, keeping only current arrays and the requested ranks. Within each short class sort by label and keep pointers to the first and last live rows. Scan near vertices once, matching to a differently labelled extreme if possible. Failure stays final since the live set only shrinks. The pointers move linearly in total. Obtaining the projected word too only requires sorting the retained old rows on the **actual** old cycles, using a dyadic length at least $2p$ by periodicity.

[Python](universal.py) returns start positions in source order. It uses comparison sorts in each doubling round and integer sets, giving $O(p\log^2(2p))$ time with ordinary constant-time set operations. It never reads a continuation. The two independent checks include a second derivation using the old cycles with the enlarged pool. See the [audit](../../Audit2026/edits.md) for proof dependencies and comparison with earlier work. In particular the ordinary one-stretch conclusion is close to an immediate consequence of [Inenaga, Hexagon v2, Lemma 4 and §5.1](https://hexagonmath.org/pdf/2612.04353v2#page=17). The fixed-site result reuses the many-edit argument. Priority of the simultaneous BBWT formulation remains open.
