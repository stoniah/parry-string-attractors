# Four exceptions below the repeated letter

Research draft, 31 December 2026. A call applies the bijective Burrows–Wheeler transform $B$. Rotations are free. All distances below are directed. See the [audit and prior work](../../Audit2026/four.md).

**Theorem (computer-assisted).** For $a<b<c<d<p$, every pair of words containing each of $a,b,c,d$ once and $p$ exactly $k$ times has forward distance at most **1353**, uniformly in $k\ge0$. The constant is loose. The point is independence from the length. The [subsequent uniform bound](extreme.md) improves this to 27 and also resolves the smallest rank. The [interior ranks](exception-code.md) have a separate bound of twelve.

For $1\le k<35$ use the [finite table](collisions.md), reproduced in the audit. For $k=0$ the unused letter can be placed at an interior rank. Assume henceforth $k\ge35$.

## How to change the four gaps

Write the numbers of copies of $p$ between successive exceptions on a circle. Designate any gap $A$ and shorten it to an integer $x\in[0,A]$. That is, start the linear input with $A-x$ singleton copies and end it with $x$ copies. Sort the four lengths with that replacement as $L_1\ge L_2\ge L_3\ge L_4$. By the [low side of the gap code](exception-code.md#counting-the-rows), the output circle has gaps

$$
\begin{aligned}
y_1&=L_1-L_2-t_2,\\
y_2&=2(L_2-L_3)+t_2-t_3,\\
y_3&=3(L_3-L_4)+t_3-t_4,\\
y_4&=4L_4+t_4+A-x.
\end{aligned}
$$

The inversion digits satisfy $0\le t_i<i$ and $t_i\ge t_{i+1}$ at equal successive lengths. In particular $L_1=L_2$ implies $y_1=0$. Reassigning the terminal run of each factor to its first letter preserves the multiset. The singleton rows join the outside gap.

Let $H$ be $k$ minus the largest gap, equivalently the sum of the three smallest. For any gap $D$, $H\le k-D$. Shortening a largest gap to the smallest $d'$ gives $y_4\ge A+3d'$, decreasing $H$ by at least $3d'$.

## Six calls to a bounded sum

When $k\le40$ we already have $H\le30$. Otherwise shorten the largest gap to the second largest. We now have $A\ge B'\ge C\ge0$ and a fourth gap zero. We claim that in one further call the top two output gaps can be brought within three of each other.

Vary $x$ from zero to $A$ in the cut of $A$. The four run labels are fixed since the record minima depend only on the exception order. Let $E_i$ be the one-based position of the $i$th emitted exception in the linear output. Increasing $x$ by one delays one full row by a single depth round. Its old row now emits $p$, its new row is inserted, and one trailing singleton disappears. Then

$$0\le\Delta E_i\le 5-i.$$

Indeed if the delayed event was after the old $i$th, that position stays fixed. Otherwise each other old event moves by at most one. If the delayed event passes the old $i$th position, at most $4-i$ other labels are still active there. Each contributes at most one intervening row, as the order within each round is fixed. This proves the bound, including when the old $i$th event itself is delayed. Taking successive differences from the right and using $y_4=E_1-1+A-x$ shows that the absolute changes of the four gaps are bounded respectively by $2,3,4,3$.

If there is a tie for largest we are done. If the unique maximizing index changes, the two competing gaps exchange their order by at most seven units in total, so one endpoint has spread at most three. A single strict winner throughout is impossible. At $x=0$, $y_1\le A\le y_4$ and $y_3\le2$. At $x=A$, $y_4\le3$. If $y_2$ always wins, then $A\le 2C+1$ at zero, while at $x=C$

$$3C-3\le y_3\le y_2\le2(B'-C)+1\le2C+3.$$

Hence $C\le6$ and $k\le13+13+6$, a contradiction.

For the third call shorten the third largest to the smallest. Now $y_1\le3$ and $y_3\le2$. Rename the sorted gaps $A\ge B'\ge c'\ge d'$ with $c'\le3,d'\le2$.

For the next two calls first solve a continuous problem with $c'=d'=0$ and no digits. Shortening $A$ to $x$ gives $|x-B'|,2\min(x,B'),0,A-x$. Sort the three entries other than the displayed zero as $\alpha\ge\beta\ge\gamma$. The continuous function

$$f(x)=\alpha-\beta-2\min(2(\beta-\gamma),3\gamma)$$

is nonnegative at zero and nonpositive when $A-x$ first ties another entry for largest, which happens by continuity. Choose a root. Shortening $\alpha$ to $(\alpha+\beta)/2$ gives $m,2(\beta-\gamma),3\gamma,m$ where $m=(\alpha-\beta)/2=\min(2(\beta-\gamma),3\gamma)$. The three smallest are equal.

For the real fourth call round the root to the nearest integer and clamp it to $[c',A]$. Its error lies in $[-1/2,3]$. For the fifth shorten the actual largest to the floor of the average of the two largest. The table bounds signed errors relative to the corresponding ideal outputs, before sorting each row.

| Call | $y_1$ | $y_2$ | $y_3$ | $y_4$ |
| --- | --- | --- | --- | --- |
| 4 | $[-4,4]$ | $[-9,2]$ | $[0,11]$ | $[-3,12]$ |
| 5 | $[-12,11]$ | $[-44,43]$ | $[-63,38]$ | $[-11,58]$ |

For call four the top lengths are the clamped value and $B'$. In $y_2$ the increase of their minimum is at most $c'+1/2$, offset by subtracting $c'$. Sorting preserves a common coordinatewise error interval, here $[-9,12]$. The smallest resulting gap is also at most 11 by column three. Thus for call five the half difference of the two largest has error at most $21/2$ before rounding. The second difference costs at most $2\cdot21$ plus digits. The third gap can lose at most $3\cdot9+3\cdot11+3$ and the fourth can gain at most $\lceil21/2\rceil+4\cdot11+3$. These give the table.

After sorting, the three smallest $b',c',d'$ lie in $[m-63,m+58]$. In call six shorten the largest to $b'$. We get $H\le 2b'+c'-3d'\le363$.

## Decrease above 30

Write the sorted gaps $A\ge b'\ge c'\ge d'$ with $H>30$. In at most four calls we strictly decrease this integer.

* If $d'>0$, shorten the largest to the smallest.
* If $d'=0$, $b'-c'\ge2$ and $c'\ge4$, shorten $A$ to 2. The gaps are at least $1,2,3,A-2$ respectively. The increase of $H$ is at most two and the next largest-to-smallest call saves at least three.
* If $d'=0$ and $c'\le3$ then $b'\ge28$. Use the procedure below.
* Otherwise $d'=0$, $b'-c'\le1$, $c'\ge15$, $A\ge16$. Shorten $A$ to zero. Then $y_1\le1$, $y_2\ge28$, $y_3\le2$, $y_4\ge A$. Use the procedure with $y_4$ designated, $y_2$ as the second argument and the two small gaps sorted. Its initial cost $k-y_4$ is at most the old $H$.

**Procedure.** Suppose a designated gap $A\ge16$ has companions $b'\ge28$ and $3\ge c'\ge d'\ge0$, with $d'=0$ or $c'\le2$. Use $K=k-A$ as initial cost even if $A$ is no longer largest. Shorten it to 7. We get $y_1\ge20$, $6\le y_2\le15$, $y_3\le11$, $y_4\ge9$ and $k-y_4\le K+7$. If $y_3\ge3$ the next largest-to-smallest call saves at least nine. Otherwise $y_3\le2$. If $d'=0$ this forces $c'\le1$, so $y_2\ge10$. If $d'>0$ then $c'\le2$ and $y_2\ge8$.

Shorten $y_4$ to 4, leaving lengths $y_1>y_2>4>y_3$. The gaps are at least $4,6,9-3y_3,5$ respectively. The cost against the fourth is at most $K+11-4y_3$. When $y_3\le1$ the final largest-to-smallest call saves at least twelve, and when $y_3=2$ it saves at least nine. In both cases $H<K$.

Thus $6+4(363-30)=1338$ calls suffice for $H\le30$.

## A finite graph valid for every padding

Use [bridge.cpp](bridge.cpp) with base total 35. A vertex consists of a linear permutation of the exceptions and four nonnegative gaps **after** them summing to 35. The final gap is marked. Interpret it on a circle with $k-35$ extra copies in that gap. All $24\binom{38}{3}=202464$ vertices have this interpretation for every $k\ge35$. Any source with $H\le30$ can mark a largest gap and remove the padding, leaving a mark of size at least five.

For each cut at the base total compute the four events directly. Record minima give factors and cyclic predecessors. Before the full row for $x$, label $y$ supplies $\min(G_y+1,G_x)$ rows of smaller depth and one more if $y<x$ and $G_y\ge G_x$. Differences of positions give the four gaps, with singletons added to the outside gap. Retain the following edges.

1. When cutting the marked gap, put the entire padding among the leading singleton factors. Mark the outside output gap.
2. When the marked gap supplies the **last** full row, keep all padding in that cyclic run. If cutting this gap, increase the retained part by the padding. This event was already last by depth and label, so no other event moves. Its original position and intervening new rows emit $p$ until the new last event. Mark the gap just before it, rotating the fourth emitted exception to the front.

Both rules preserve the meaning of the mark for every padding. They may apply to the same base cut with different allocations. Only soundness of these edges is needed. The program performs breadth-first search in both directions from $abcdp^{35}$ with the final gap marked. In the reverse search all $24\binom{33}{3}=130944$ required vertices reach the center in at most seven forward calls. In the forward search all 24 vertices with the entire base total marked are reached in at most four. The program checks both radii. Thus we can reach **any** order of four contiguous exceptions in at most eleven further calls.

## From a contiguous block to the target

Work backwards for at most four calls. Given a maximal contiguous block of $j=1,2,3$ exceptions, start an inverse input with one $p$ followed by this block. In depth-zero order $a,b,c,d$ the block supplies the outputs of the next $j$ rows after $a$. Their cyclic runs are zero. Hence the reconstructed word has zero gaps after those $j$ output letters. Closing a factor at a record may change the next exception, but its terminal run is unchanged. Only the gap into $a$ can acquire the singleton run on the circle.

This gives one zero and then two, skipping steps already achieved. A triple gives three zeros in one step. If two disjoint pairs remain, take the pair $x,y$ avoiding $d$. The zero links are $x\to b,y\to c$. The two letters with zero gaps become adjacent in the reconstruction, as follows.

| Pair | Reason |
| --- | --- |
| $ca$ | $a\to c\to b$ in the factor starting at $a$ |
| $cb$ | the cycle $bc$ |
| $ab$ | $a\to b$ in the factor starting at $a$ |
| $ac$ | singleton $c$ immediately before the $a$ factor containing $b$ |
| $ba$ | singleton $b$ immediately before the $a$ factor containing $c$ |
| $bc$ | consecutive singleton factors $c,b$ |

In the last three rows the remaining $d$ is alone or in the $a$ factor. Now a triple exists. Reversing this construction uses only forward calls toward the target. The sum is $1338+11+4=1353$.

## Reproduction

~~~sh
c++ -O3 -Wall -Wextra -std=c++17 BBWT/notes/bridge.cpp -o .lake/build/bridge
.lake/build/bridge
python3 -B Audit2026/four_routes.py
python3 -B Audit2026/four_drop.py
~~~

Create the output directory first if needed. The finite searches are part of the proof. The two Python stress tests are supplementary. There is no Lean proof of this theorem.
