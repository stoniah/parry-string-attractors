# An exact index of all maximizing substring lengths

31 December 2026 · [Implementation](lengths.py) · [Checks](lengths_check.py) · [Extremal words](attainment.md) · [Audit](../Audit2026/epochs.md)

**Claim.** Given the signed events of the [dynamic BWT reduction](README.md#2-two-kinds-of-pairs-suffice-for-the-complete-substring-profile), we can maintain the exact value of $\delta$, the number of lengths attaining it, and both extreme maximizing lengths in constant lookup time. Count maximizing lengths at most $x$ or select the $i$-th in increasing order in $O(\log(2+s))$ time. Here $s$ counts nonzero signed coordinates. The additional index uses $O(1+s)$ words. A point change takes $O(\log^3(2+s))$ worst-case time with the switch descent below. Use $n$ bounding the coordinates and absolute mass during the change, up to a constant factor. The data structure needs no advance coordinate limit. An empty text bypasses the index with value and count zero and no witnesses.

This preserves the soft update bounds of the joint index, including its adaptive version, under the same suffix-oracle assumptions. The special cases of all maximizers lying in one long stretch and of gaps between winners both occur.

## Local support functions

Use a leaf-oriented AVL tree on the nonzero weights $a_w$ and a permanent coordinate 1 even if its weight is zero. For a node $I$, let $M_I=\sum_I a_w$, $P_I=\sum_I w a_w$ and

$$
H_I(j)=\sum_{w\in I}a_w\min(w,j),\qquad F_I(z)=\max_j (H_I(j)-zj).
$$

The candidates include **all integers** from the smallest to the largest key of the node. Between consecutive keys the objective is affine. A maximum always occurs at a key, and the missing integers in a gap are also winners exactly when both endpoints win. Beyond the largest root key the true profile equals $m-j$ with $m$ the text length including the sentinel, since $d_{m-1}=1$. Its ratio decreases strictly, so there is no need to store the right endpoint separately.

For left and right children $L,R$ write

$$
A(z)=F_L(z-M_R),\qquad B(z)=F_R(z)+P_L.
$$

The parent support is their maximum. Their difference is continuous and strictly increasing from negative to positive infinity because every left coordinate is smaller than every right coordinate. Cache the exact zero $\beta$ of the difference, the support value there, and the extreme winners and counts in each child at that slope with the displayed shift.

If $z>\beta$ descend left, if $z<\beta$ descend right. At equality the two lists of winners concatenate, with every missing integer between the children inserted **only** if both adjacent endpoints win. Cache this extra count at construction. A support query returns the value, first, last and total count in one descent. For selection at equality use the left and extra counts to route the index into one child or answer by addition inside the gap. A prefix count similarly adds the counts of completed pieces and descends into at most one child. No query traverses the list of all tied keys.

## Exact switches by descending two trees

Use the [earlier tangent search](../Audit2026/interfaces.md) as a comparison principle. Here there are no explicit hull ropes. At a new branch define $D(z)=A(z)-B(z)$ from its already constructed children. Evaluating $D$ costs $O(\log(2+s))$, without using the unbuilt parent support query. Its sign compares $z$ with the unknown parent switch $\beta$.

Find one contact key in each child by following the path an ordinary support query at $\beta$ would take. Keep a shift $v$ and offset $c$ so the current expression is $F_I(z-v)+c$. Start with $(M_R,0)$ on the left and $(0,P_L)$ on the right. At an internal node with stored switch $\gamma$, test $D(\gamma+v)$. If nonpositive, $\beta-v\ge\gamma$, so take the left branch, adding the local right mass to $v$. Otherwise take the right branch and add the local left moment to $c$. Equality can use either branch because only one contact is sought. Always test the **original** difference $D$.

At a leaf $x$ the active line has intercept $h_x=P_I+c+vx$. For contacts $x<y$ the parent switch is exactly $(h_y-h_x)/(y-x)$. Reevaluate both children there for all tie information. There are logarithmically many probes per merge and logarithmically many merges per update. Only a constant number of fields per node is needed. Each switch has a fresh denominator of at most the coordinate span, and integer shifts and moment offsets keep all values polynomially bounded in $n$. This removes dependence of the comparison count on coordinate magnitudes. See the [fixed-hull obstruction](face.md) for why storing only extreme contacts loses information.

## Earlier alternative using a local grid

Let $w$ be the difference of the extreme coordinates at an internal node and $C=\sum_I |a_i|$. Each difference quotient of $H_I$ has absolute value at most $C$. Every intersection of different candidate lines occurs at a rational with denominator at most $w$, since the intercepts are integral. Two distinct intersections are separated by at least $1/w^2$ by cross multiplication.

Binary search on the grid with denominator $w^2+1$ between $-C-1$ and $C+1$ for the first point with $A\ge B$. Take a winning left key at this point and a winning right key at the preceding grid point. Both lines pass through the switch. Indeed the closed grid cell contains the switch and cannot contain a different intersection, even between two lines of one child. A winner cannot cease to win before the switch without creating such an intersection. This includes a multiple tie exactly at the upper grid point. Two winning *keys* can be obtained from the extreme witnesses at those grid points.

Intersect the two lines using their integer intercepts and query both children afresh at the exact intersection to obtain the tie data. Intercepts are also available from subtree mass and moment sums in one descent. Reconstructing one node costs $O(\log(2+n)\log(2+s))$. Point insertion, deletion and rebalancing rebuild only $O(\log(2+s))$ nodes, including rotations. Store unreduced rational pairs, shifting numerators by integer multiples of the denominator. The grid denominator is local to construction. Each cached switch uses a fresh coordinate difference. All operands and cross products are polynomially bounded. Constantly many sufficiently wide words suffice, without a unit-cost gcd assumption. The Python model uses exact fractions for convenience.

## Find the maximizing ratio in one descent

Solve $F_I(z)+c=0$ starting at the root with $c=1$. The root solution is $1+\delta$ by the signed profile formula. Every local function is strictly decreasing with range the real line because all keys are positive.

* At a leaf $j$, return $(P_I+c)/j$.
* If $F_I(\beta)+c=0$, return $\beta$.
* If the sign is positive, the solution is larger than $\beta$. Solve on $L$ with the same $c$ and add $M_R$ to the answer.
* Otherwise solve on $R$ with $c+P_L$.

A final support query at the root solution gives all cached statistics. This method uses the same mass and moment identity as the [integer slope tree](README.md#discrete-slopes-without-a-scan). It retains exact ties even when a rounded slope would choose only one extreme. The implemented component consumes signed events. Efficient discovery of those events remains a separate reduction.
