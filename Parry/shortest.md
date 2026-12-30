# The shortest binary non-simple Parry factors needing three marks

30 December 2026 · [Three-mark theorem and notation](factors.md) · [Construction and checks](shortest.py) · [Research log](../research/log/2026-12-30.md)

Suppose the first substitution has parameters $p\ge q+2$, $q\ge1$. Write $P>Q\ge1$ for the parameters at the next level. They may equal $p,q$. All later parameters are arbitrary as in the [preceding theorem](factors.md).

For a binary code $c$ put $W(a,c,b)=0^a1\varphi_1(c)0^b$. A `0` in $c$ gives a gap of $p$ zeros between successive ones, a `1` gives $q$. A minimum string attractor meets an occurrence of every nonempty substring using the fewest possible marked positions.

**Theorem.** The following table gives the shortest length at which a factor needs three marks, and **every** factor attaining it. Apply the first applicable row.

| Condition | Length | All shortest words |
|---|---:|---|
| $p\ge2q+3$ | $p+2q+4$ | $W(0,01,q+1)$ and its reversal |
| $2\in\{P,Q\}$ | $2p+2q+5$ | $W(0,1001,0)$ |
| Otherwise | $2p+3q+6$ | $W(q+1,010,q+1)$ |

Here codes in formulas are digit strings, including any leading zero. In the fixed-point case the second row applies after the first fails exactly when $q=2$. For example $(p,q)=(5,1)$ first needs three marks at length 11, $(4,2)$ at 17 and $(3,1)$ at 15. If the **first** difference is one and a later one is larger, [the obstruction still lifts](factors.md#4-sharpness-including-varying-parameters). This table makes no minimality claim in that situation.

## Lower bounds

The next word contains `00100` away from its beginning. This realizes the first row in both directions and the third row by extending the appropriate gaps. The code `1001` occurs exactly when the next substitution has a gap length of two, since both letters occur repeatedly at every level. Use an occurrence away from the beginning to supply the initial one of $W$. The upper bound of three is already proved.

A pair for a nonunary word has to mark a one and a zero. The zero must lie in a longest zero run. Denote the ones by $u_1,u_2,\ldots$ in order.

* **First row.** The marked zero lies in the unique long gap. The substring $01 0^{q+1}$ occurs only around $u_3$ and avoids that gap, forcing the marked one to be $u_3$. Now $0^{q+1}1$ forces the zero into the final $q+1$ zeros of the long gap. Meanwhile $1 0^{q+2}$ forces it into the first $q+2$ zeros there. These segments are disjoint for $p\ge2q+3$.
* **Second row.** The zero lies in one of the two long gaps. The short-gap substring $1 0^q1$ forces the one to be among $u_1,u_2,u_4,u_5$. By symmetry take $u_1$ or $u_2$. Then $01 0^q1$ occurs only at the right short gap with one leading zero, forcing the zero just before $u_4$. But $0^{q+1}1 0^{q+1}$ occurs only around $u_3$ and misses both marks since $p>q+1$.
* **Third row.** The three disjoint unique pieces in [the sharpness proof](factors.md#4-sharpness-including-varying-parameters) force three marks.

## Ruling out any earlier or additional examples

It suffices to test lengths through $D=2p+3q+6$. The code has no `11`. Five consecutive gaps would require at least two long gaps, hence length at least $D$ counting six ones. Equality forces `10101`. That code cannot occur, since two consecutive one-zero gaps would require $Q=1$ and adjacent `11` one level farther on. Thus there are at most four complete gaps.

All pairs below are for ordinary attraction. Write $F_j$ and $E_j$ for the first and last zero of complete gap $j$. Reversal mirrors marks and preserves ordinary attraction. Every pair given below marks a longest run and so covers all pure zero substrings. For the other substrings write $l,r$ for the number of zeros before the first and after the last one. To copy an occurrence it suffices to preserve its internal gaps and have room for $l,r$.

If the word contains at most one occurrence of 1, mark it when present and mark a longest zero run when present. With two ones and gap length $d$, assume $a\ge b$ by reversal. If $b>d$, mark $u_2$ and the last leading zero. A substring using just $u_1$ either meets that zero or fits at $u_2$. If $b\le d$ and $a\ge d$, mark $u_1$ and the last leading zero. Substrings using just $u_2$ fit at $u_1$. Otherwise mark $u_1,E_1$. Substrings using just $u_2$ meet $E_1$ if $l>0$, and fit at $u_1$ otherwise. With at least three ones and a constant code, all complete gaps are long and $u_2,E_1$ suffice by periodicity.

This leaves exactly the following nonconstant codes up to reversal.

### Code 01

If $b\le q$ or $a\ge q$, mark $u_2,F_1$. Every multi-one substring meets $u_2$. A single-one pattern with $r\le q$ fits at $u_2$. With $r>q$ it either uses $u_1$ already or can move there from $u_3$ since then $b>q$ and $a\ge q$.

Otherwise $a<q$ and $b>q$. For $p\ge2q+3$ the length $a+b+p+q+3$ is at least the first row's length, with equality only at $a=0,b=q+1$. For $p\le2q+2$ mark $u_3$ and zero number $p-q$ of gap 1, counting from one. Every multi-one occurrence includes $u_3$ or that gap. At $u_2$ a single-one pattern with $l>q$ meets the marked zero and otherwise fits at $u_3$. At $u_1$ a single-one pattern fits at $u_3$ unless $r>b$. Then $r\ge q+2\ge p-q$ so it hits the marked zero.

### Codes 001 and 0001

With $m$ ones mark $u_{m-1},F_{m-2}$. Any occurrence containing the last one either hits $u_{m-1}$ or uses just the last one. In the latter case copy it to $u_{m-1}$ for $r\le q$, and to $u_{m-2}$ otherwise. Both choices allow the required left padding of at most $q$. For any remaining occurrence missing $u_{m-1}$ the internal gaps are long. Shift its last one to $u_{m-1}$ if $r\le q$, or to $u_{m-2}$ if $r>q$. These shifts preserve room for $l$ and the latter hits $F_{m-2}$.

### Code 101

Mark $u_2,E_2$. Every single-one pattern with $l\le q$ fits at $u_2$. Otherwise it fits at $u_3$ and hits $E_2$ since $r\le q$. A multi-one pattern missing $u_2$ uses $u_3,u_4$. If $l>0$ it hits $E_2$. If $l=0$ it fits at $u_1,u_2$.

### Codes 010 and 0101

For `010` the length bound gives $a+b\le2q+2$. If both exceed $q$ this gives precisely the third row. Otherwise reflect if needed so that $b\le q$. For `0101` use the given direction with no extra condition.

Mark $u_2$ and choose $F_1$ if $a\ge q$, $F_3$ otherwise. Every single-one pattern with $r\le q$ fits at $u_2$. A longer right padding can be realized at the selected gap's preceding one, since it has the greater of $a,q$ preceding zeros. For `0101` such a pattern may also occur at $u_5$, with at most $q$ leading zeros.

For multi-one occurrences missing $u_2$, a span starting at $u_3$ meets $F_3$ or can be moved to start at $u_1$ when $a\ge q$. For a span ending at $u_4$ this uses the right padding bound $q$ there. A span from $u_3$ to $u_5$ has room for up to $p$ trailing zeros after moving. The only other possibility, $u_4,u_5$, copies to $u_2,u_3$.

### Code 0010

Here $a+b\le 2q+1-p<q$. Mark $u_3,F_2$. Single-one patterns with $r\le q$ fit at $u_3$ and those with $r>q$ at $u_2$. Multi-one occurrences missing $u_3$ span $u_1,u_2$ or $u_4,u_5$. Both can move to $u_2,u_3$ if $r\le q$. Otherwise only $u_1,u_2$ is possible and the occurrence hits $F_2$.

### Code 1001

This forces $2\in\{P,Q\}$. Its length is at least $2p+2q+5$, strictly larger than the first row's length. If the second row applies, equality is possible only for the stated word. This exhausts the cases.

## Checks and priority

The proof is by hand. Run `python3 -B Parry/shortest.py --extended` for two checks. The first tests the displayed pairs or lower bounds on 23,440 code and endpoint choices with $p\le12$. The second computes all pairs by direct substring supports on 45,145 parameter and factor cases over 111 periodic directives of period one or two, including comparisons of the full sets of shortest words. At sufficient substitution depth a window meets at most two images, and `0010` contains all allowed pairs at every level. This gives exhaustive tests within each stated finite range.

[Earlier work on Parry prefixes](https://doi.org/10.46298/dmtcs.16852) gives a different extremal problem. Our [search record](../research/log/2026-12-30.md) discusses additional sources and uncertainty. This classification has no Lean formalization yet.
