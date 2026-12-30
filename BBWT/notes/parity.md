# A parity law for directed BBWT distance

31 December 2026 · Research draft · [Lean arithmetic](Sparse.lean) · [Literal checks](diameter_check.py) · [Review and priority](../../Audit2026/sparse.md)

Let $a<b<c<d$. We may rotate for free at any time and pay one per forward bijective Burrows–Wheeler transform $B$. Fix the multiset $a b^k c d$. Write $+(x,y,z)$ for the class of $a b^x c b^y d b^z$, where $x+y+z=k$. Write $-(x,y,z)$ when $d$ precedes $c$ instead. Every class has a unique such description.

**Theorem.** Choose nonnegative integers satisfying
$$
4x\ge k,\qquad y=x+r+1,\qquad 3y\le k,\qquad
v<r<u,\qquad u+v\le 2r.
$$
Set $z=k-x-y$ and $w=k-u-v$. Then the directed distance from $+(x,y,z)$ to $-(u,v,w)$ is
$$
\begin{cases}
3 & u-r\text{ odd},\\
4 & u-r\text{ even}.
\end{cases}
$$

For example at $k=36$ the source $+(9,12,15)$ needs three calls to $-(3,0,33)$ and four to $-(4,0,32)$. Moving one copy of $b$ between the outer gaps switches the answer as long as both targets remain in the stated region.

**Consequence.** A positive proportion of ordered pairs require exactly four calls. More explicitly, put $J=\lfloor k/3\rfloor-\lceil k/4\rceil$. The theorem supplies
$$
\sum_{r=2}^{J-1} (J-r)\lfloor r^2/4\rfloor
=\frac{k^4}{995328}+O(k^3)
$$
different pairs at distance four. For each $r$ there are $J-r$ choices of $x$. Write $u=r+2h$ with $h\ge1$. There are $r-2h+1$ choices of $v$ for each $h\le\lfloor r/2\rfloor$. Summing gives $\lfloor r^2/4\rfloor$. All choices can be recovered from the pair. The leading term is $J^4/48$ and $J=k/12+O(1)$. There are $(k+1)(k+2)$ classes counting both signs, hence the lower limit of the fraction among **all** ordered pairs is at least $1/995328$.

In fact there are two sets of $\Theta(k^2)$ classes each such that **every** pair from the first to the second has distance four. For large $k$, take $x$ between $0.25k$ and $0.26k$, even $r$ between $0.04k$ and $0.05k$, even $u$ between $0.06k$ and $0.07k$ and $0\le v\le0.01k$. The two choices of source parameters are independent of the two target parameters. Choosing odd $u$ instead gives distance three throughout.

The earlier [computer-assisted diameter formula](sharp.md) uses exact integer sets. The proof here is by hand and also gives the [earlier infinite obstruction](four-steps.md#lower-bound-from-multiplicity-42-onward) by taking $k=3m+j$, $m\ge14$, $0\le j\le2$, $x=m-3$, $r=2$, $u=4$, $v=0$. The entire upper bound for arbitrary pairs still uses a separate computation.

## All cuts

In a state write $U,V$ for the two high letters in order and set $e=[U>V]$, so that $e=0$ denotes plus. Use $X,Y,Z$ for the current gaps. A star is the unique missing gap given the total. The sign is retained or flipped as indicated.

| Linear input before the call | Range | $D$ | $D\ge0$ | $D<0$ |
| --- | --- | --- | --- | --- |
| I. $b^{Z-t}a b^X U b^Y V b^t$ | $0\le t\le Z$ | $X-Y-e$ | retain $(D,*,Z-t)$ | flip $(*,Z-t,-D-1)$ |
| II. $b^t U b^Y V b^Z a b^{X-t}$ | $0\le t\le X$ | $t-Y-e$ | flip $(Z,D,*)$ | flip $(Z,-D-1,*)$ |
| III. $b^t V b^Z a b^X U b^{Y-t}$ | $0\le t\le Y$ | $X-t-e$ | flip $(D,*,Z)$ | retain $(*,Z,-D-1)$ |

The first exceptional letter read from a cut identifies its row in the table. The number of initial copies of $b$ identifies the parameter. There are exactly $k+3$ cuts.

To prove the formulas, in each Lyndon factor read cyclically. The rows beginning with $b^j a$ come first in increasing $j$, then singleton $b$ rows, then $b^j U$ and $b^j V$ in decreasing $j$, with $c$ before $d$ at a tie. A high letter with preceding run of length $L$ supplies rows for $j=0,\ldots,L$. Only its full row $j=L$ emits the preceding exceptional letter. With high run lengths $L_U,L_V$ put $D=L_U-L_V-e$. The full $U$ row comes first exactly when $D\ge0$. There are $D$ intervening rows in this case and $-D-1$ otherwise, by merging the lists with the stated tie rule. The low list likewise emits a single exceptional letter at its end.

* In I the leading $b$'s are singleton factors and the remaining core starts with the unique minimum, hence is Lyndon. The low list ends with output $V$. The full high rows for $U,V$ emit $a,U$ respectively.
* In II the final factor is $a b^{X-t}$, preceded by $Z$ singleton factors. The two leading blocks form one Lyndon factor exactly for $D\ge0$, by comparing $b^t U$ with $b^Y V$. For $D<0$ the two are separate factors. The low list ends with output $a$. In either case the earlier full high row emits $V$ and the later one $U$.
* In III the factors are $b^t V$, then $Z$ singleton copies of $b$, then the core starting at $a$. The low list ends with output $U$. The full high rows for $U,V$ emit $a,V$ respectively.

These descriptions include empty runs. Normalizing at $a$ proves the table. Eliminating $t$ in each row gives exactly the six nonidentity alternatives of `Move` in [Sparse.lean](Sparse.lean). For instance II with $D<0$ requires the new first gap to be $Z$ and the new second gap $Y'$ to satisfy $Y'\le Y+e-1\le X+Y'$, since $t=Y+e-1-Y'$. The seventh alternative permits idling.

## Constructive upper bounds

Put $P=x+y$. We have $x\ge3r+3$, $z\ge y+r+1$ and $P\ge z+2r+2$, directly from the hypotheses. Also $w>P$ and $w\ge2z+2$.

For odd $u-r$ put $p=(P-u)/2$. This is an integer between zero and $x$. The successive choices III with $t=x-p$, I with $t=z$ and II with $t=v$ give
$$
+(x,y,z)\ \to\ -(p,P-p,z)\ \to\ +(k-u,0,u)\ \to\ -(u,v,w).
$$

For either parity the choices III with $t=x+2$, II with $t=z$, I with $t=k-1-v$ and III with $t=w$ give
$$
+(x,y,z)\ \to\ +(P-1,z,1)\ \to\ -(1,0,k-1)
\ \to\ -(0,k-v,v)\ \to\ -(u,v,w).
$$

## Excluding shorter paths

Allow idling. From the source, after one step the table gives only the following states. Write $\Delta=X-Y-e$ for the next type-I comparison.

| Row | Sign and gaps | Range | $\Delta$ |
| --- | --- | --- | --- |
| S | $+(x,y,z)$ | idle | $-r-1$ |
| 1 | $-(k-r-j,j,r)$ | $0\le j\le z$ | $\ge r+1$ |
| 2 | $-(z,j,P-j)$ | $r\le j\le y-1$ | $\ge r+1$ |
| 3 | $-(j,P-j,z)$ | $0\le j\le x$ | $\le-r-2$ |
| 4 | $+(P-j,z,j)$ | $0\le j\le r$ | $\ge r+2$ |

Solving the table for a last step into the target gives the following **necessary** conditions on the state just before it. Primes denote that state's gaps.

| Case | Sign | Requirement | Reason |
| --- | --- | --- | --- |
| A | $+$ | $Z'=u,\ Y'\le X'+v+1$ | II, hence $X'\ge(w-1)/2>z$ |
| B | $+$ | $Y'=X'+w+1$ | I negative, hence $2X'+Z'=u+v-1$ and $X'<r$ |
| C | $+$ | $Z'=w,\ X'\ge u$ | III nonnegative |
| D | $-$ | $Z'=v,\ 2X'\le u$ | III negative, hence $X'\le r$ |
| E | $-$ | $Z'\ge w,\ X'\ge u$ | I nonnegative or idle |

These two tables are disjoint. In S and 4 the last gap differs from $u$ and is below $w$, and the middle gap is at most $z$. In 1–3 the last gap lies between $r$ and $P$. Thus two steps never suffice.

Suppose now that $u-r$ is even. A three-step path would send some row of the first table into the second in **one** move. The following cases exclude every such move.

* **I, nonnegative.** Rows 1 and 2 give a minus with $X'=\Delta>r$ and $Z'\le Z<w$. Row 4 gives a plus with $X'>r$ and $Z'\le r$.
* **I, negative.** S gives a minus with $Z'=r$. Row 3 gives a plus with $Y'\le z$ and $Z'=P-2j\le P$. Here $P=2x+r+1$ has parity opposite to $u$. This is the only exclusion needing parity.
* **II from S or 4.** The result is a minus. Since $Y'\le\max(Y-1,X-Y)$, we have $Z'\ge\min(X+1,2Y)>v$. From S also $Z'\le P<w$, and from row 4 we have $X'\le r<u$.
* **II from 1–3.** The result is a plus with $X'=Z\ge r$, excluding B. Rows 1 and 3 have $X'\le z$, excluding A. Row 2 has $Y'\le\max(j,z-j-1)$ and hence $Z'\ge\min(z,2j+1)>u$. For C, row 1 has $X'=r<u$, while rows 2 and 3 have $X'>2r$ forcing $Z'<w$.
* **III, nonnegative.** The last gap stays $Z$. S and 4 give a minus with $Z'<w$. S has $Z'>v$ and row 4 has $X'\ge\Delta>r$. Rows 1–3 give a plus with $Z'\ne u$ and $Z'<w$. Rows 2 and 3 have $Z'>2r$, excluding B, and row 1 has $X'\ge\Delta>r$.
* **III, negative.** Only S and 3 have $\Delta<0$. S gives a plus with $Z'\le r$ and $Y'=z$. Row 3 gives a minus with $Y'=z$, so $Z'\le P<w$. If $Z'=v$ then $X'=P-v>r$.

This proves both exact distances. The arithmetic proof in Lean uses `d` for $r$. It checks disjointness, parity separation, both paths and the old witness inequalities. The identification of these moves with BBWT, and the counting argument, remain hand proofs.

```sh
lake env lean -t0 -DwarningAsError=true BBWT/notes/Sparse.lean
python3 -B BBWT/notes/diameter_check.py
```
