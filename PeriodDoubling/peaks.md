# Unequal extensions maximize the first interaction

31 December 2026 · [Literal checks](peaks.py) · [Lean](Peak.lean) · [Profile theorem](interaction.md) · [Referee review](../Audit2026/triples.md)

A string attractor marks positions so that every distinct nonempty substring has an occurrence containing a mark. In the period-doubling word $D[i]=v_2(i)\bmod 2$ for $i\ge1$, take the row 2 factor

$$
D[8h-x\,..\,24h+y],\qquad h=2^k,\quad M=2h-2,\quad 0\le x,y\le M.
$$

Write $N(x,y)$ for the number of minimum attractors. All have three marks. We optimize the correction

$$
C(x,y)=N(x,y)+N(0,0)-N(x,0)-N(0,y)
$$

to counting the two extensions independently. Optimizing $N$ itself is a different problem. Reversal exchanges the flanks, so we give unordered pairs of extension lengths with both orientations understood.

## Results

Let $J=(3k+12-(-1)^k)h-17$ for $k\ge1$. This counts the triples whose membership depends on both flanks.

* **Global maximum.** For $k\ge1$ it is $J-3[k\text{ odd}]$, attained only at $(M-1,M-1)$.
* **First positive budget.** For $k\ge2$ the maximum on $x+y=M$ is $3(h+2)$, attained only at $\{h/2-1,3h/2-1\}$. The balanced split gives exactly 12. For instance at $h=4$ the values in order of increasing $x$ are $0,18,9,12,9,18,0$. Smaller budgets give zero.
* **Large budgets.** For $k\ge2$ put $r=2M-x-y$. For every $2\le r\le h+1$ the only maximizing split has $\{x,y\}=\{M-1,M+1-r\}$. Its value is
  $$
  J-6(r-2)-3\big(F(r-1)+[r=h+1]\big).
  $$
  At $r=1,0$ there is just one unordered split, giving $J-3F(h)$ and $J-6F(h)$ respectively.

Here $F(t)$ counts positive integers $z\le\min(t,h-1)$ with the following bits, numbered from zero. For even $k$, only bits $1,3,\ldots,k-1$ may be set. For odd $k$, the two low bits are `00`, `01` or `10` and further set bits may occur at $2,4,\ldots,k-1$. Thus $F$ can be computed by reading the bound from the high end and counting smaller branches using the product of the remaining digit choices. This takes $O(k)$ operations on $O(k)$-bit words.

For $k=0$ there is only one point and $C=0$. For $k=1$ the values by unordered split at sums 2, 3 and 4 are respectively $0,12$ (at $(0,2),(1,1)$), then 9 and 3. These follow from the profiles below or direct enumeration. For general $k$ the interval $M<x+y<2M-h-1$ remains open. Rows 1 and 3 have zero correction and row 4 has nonpositive correction, so the positive maxima are also the maxima among the four row corrections for the same $h$ and extension budget. The four core lengths need not agree.

## Contributions to the correction

We use [Theorems 1–3 and the edge calculation](interaction.md). Triples that depend on at most one end cancel. Positions are relative to the core. The middle mark has three interchangeable choices $4h,8h,12h$. For each choice the joint triples are of two kinds.

1. For each interior point $(p,M-p)$, $1\le p<M$, there are two single thresholds. Each contributes one precisely when $x\ge p$ and $y\ge M-p$.
2. Let $E$ contain $(a,z)\in[1,h]^2$ if $(a,4h,16h-z)$ attracts the longest word. The pair $(h,h)$ fails below the top scale. Each pair in $E$ gives the union of two thresholds at diagonal coordinates $p=z-1$ and $p=M+1-a$. For $x,y<M$ its contribution is one if the interval $[M-y,x]$ contains at least one of these coordinates, zero otherwise. For $x=M$ subtract one if $a=1$, and for $y=M$ subtract one if $z=1$, from the same interval test. This is exactly the subtraction of the two axes in $C$. The matrix $E$ is symmetric. For $k\ge2$ its first row through column $t$ has size $F(t)$.

In the second kind the thresholds are distinct since $a+z<2h$. To see the exclusion of $(h,h)$ directly, at spacing $h/2$ the sample indices 18 and 46 and all three possible middle indices are ones, failing the unpadded zero triple.

At $(M-1,M-1)$ every joint triple gives one except the pair $(1,1)$, which occurs for odd $k$ and gives zero. That pair can never give a positive contribution. Any smaller coordinate loses a single threshold at $(M-1,1)$ or $(1,M-1)$. Setting $x=M$ loses the positive contribution of $(1,2)$, which exists at every $k\ge1$. Reflection handles $y=M$. This proves the global assertion.

## Two properties of the matrix

Assume $k\ge2$. The following properties are the reason the maximizing splits can be located without scanning the whole budget.

1. For every odd $j\le k$ put $d=h/2^j$. Then $(d,z)\in E$ for **every** $1\le z\le2d$.
2. The only partner of $h$ in $E$ is $h/2$.

First check the coarsest grid. Every positive pair with both entries at most $h$ passes the top tests on the longest word. A short proof uses the row 2 seed `10100010001000101`, indexed 0 to 16. The available parent window can include an extra zero on either end. Every occurrence crossing the cut 0–1 or 15–16 covers an outer mark on lifting. Parent indices 1 through 15 have period four. Any factor of length at least four there can be shifted by multiples of four until it meets $B=b/h\in\{4,8,12\}$. Indeed the first shift reaching $B$ overshoots by at most three positions and stays in the window. Any longer factor extending outside 1 through 15 crosses an end cut. For short factors containing zero, $B-2$ through $B+2$ spell `10001`, covering `0`, `00`, `000`, `100` and `001` at $B$. The words `10` and `01` cross end cuts, as does `101`. For `010` use the extra zero at either end when available. If neither is available both paddings equal $h-1$, so the lift of parent indices 1 through 3 reaches the first mark.

Now use the [finer tests](triples.md#smaller-scales). At even positive depths $i$ the middle mark is a sampled zero in a zero triple. At odd depths the core endpoints have that property and the middle mark is a one. All paddings fit on the longest word.

For property 1 take $a=d$. At an earlier odd depth the spacing $D'$ is at least $4d$. Both marks are at most $D'/2$ inward from the endpoint samples. They hit the zero triples there and together meet the two half-padded singleton tests. At depth $j$ the first mark is sample $8\cdot2^j+1$, a zero in the triple centered one sample earlier. At any later odd depth $i$ it has sample index $(8\cdot2^j+1)2^{i-j}$ of positive even valuation. It is the center of a zero triple. These facts cover all finer tests even at spacings 1 and 2.

For property 2 put $a=h$ and $d=h/2$. At depth one the first and middle marks are sampled ones. The last mark lies up to two spacings back from sample 48. Samples 48 and 47 are zeros, 46 is a one. At spacing 2 the singleton must hit an exact zero, forcing $z=d$. For $d\ge4$ the two directed singleton tests allow $z=d$ or a midpoint between two zeros, hence $z=d/2$ as the only alternative. In the latter case at depth three all three marks are sampled ones (first index 72, last 190), failing the unpadded zero triple. Property 1 and reflection give existence.

## Maximization at the first positive budget

At an interior split with $x\le y$ and $x+y=M$, the interval contains just $x$. If $x<h-1$, the count per middle mark is two plus the degree of $x+1$ in $E$. By properties 1 and 2 the unique full-degree row is $h/2$. At $x=h-1$ both types of threshold occur, giving two plus twice the degree of $h$, namely four. This proves the value, strictness and the balanced comparison.

## Maximization for large budgets

Write $u=M-x$, $v=M-y$, with $u\le v$ and $u+v=r$. Work per middle choice. For $u,v>0$ the interval $[v,M-u]$ contains $M-r+1$ interior diagonal points, losing $2(r-2)$ of the single thresholds. When $u=0<v$ it loses two more. For $1\le u\le v\le h-1$ the only pairs missed in $E$ form the rectangle

$$
R(u,v)=|E\cap([1,u]\times[1,v])|.
$$

Indeed $z-1\le M-u$ and $M+1-a\ge v$ automatically. At $u=1$ the loss is $F(r-1)$ for $r\le h$. At $r=h+1$ we have $v=h$, so only the second coordinate $M+1-a$ can meet the interval. This keeps rows $2,\ldots,h-1$ and loses $F(h)+1$ by property 2. At $u=0$ the subtraction on the axis loses all of row 1. For $r\le h-1$ all other rows are retained. For $r=h,h+1$, no $z-1$ reaches $r$, so the rows $a\ge 2h-r$ are also missed since $M+1-a$ must be at least $r$. Thus the extra two lost single thresholds exclude the axis. At $r=1,0$ all single thresholds survive, and the axis subtractions alone give the claimed values.

It remains to show that $u\ge2$ loses strictly more pairs than $u=1$. Now $v\le h-1$. Row 1 contributes $F(v)$ to $R(u,v)$. The required additional loss to tie the proposed optimizer is at most $u-1$, even including the extra unit when $r=h+1$ since $F(h)=F(h-1)$.

Take the largest $d=h/2^j\le u$ with $j$ odd. This exists since $u\ge2$, and $d\le u<4d$. If $d\ge2$, property 1 supplies row $d$ and column $d$ in the square of side $w=\min(u,2d)$. Outside row 1 this gives at least $2w-2$ entries. This beats $u-1$ except possibly at $u=4d-1$. There, row 1 cannot gain a full $u-1$ entries. It excludes odd columns for even $k$, and every column congruent to 3 modulo 4 for odd $k$. Even allowing the extra unit when $r=h+1$, there are at least $u-2\ge5$ consecutive columns to check. So the inequality is strict.

If $d=1$, then $k$ is odd and $u=2$ or 3. In addition to $(2,1)$, both $(2,3)$ and $(3,2)$ belong to $E$. For $(2,3)$, odd depths at spacing at least 16 work near the two endpoints. At spacing 4 the first mark is midway between two zeros and covers both directed tests. At spacing 1 the last mark is adjacent to the zero four steps before the endpoint, which has valuation two. This proves membership. For $v\ge3$ we obtain at least $u$ entries outside row 1. For $u=v=2$ the single entry $(2,1)$ suffices since $F(3)=F(2)$. This proves the remaining strict comparison.

## Evidence and scope

[Peak.lean](Peak.lean) proves the global bound, including equality and uniqueness, for a list of the stipulated profiles with four specified witnesses. In `joint` a single interior threshold uses $p=q$. The witnesses are the two extreme interior thresholds and the two orientations of distances 1 and 2. Function equality here follows by extensionality, so duplicate profiles are allowed. The profile classification, count of losses and budget arguments are mathematical inputs or separate proofs. The same file formalizes the general extension implication used in the [independent proof](../Audit2026/triples.md#an-alternative-proof-of-extension).

Run `python3 -B PeriodDoubling/peaks.py` for all 283 row 2 words at $h=2,4,8$, using every literal substring. The [independent oracle](../Audit2026/tr_oracle.py) checks the predictions through $h=16$. The checks are finite. The proofs rely on the earlier computer-assisted classification. The [source comparison](../Audit2026/tr-priority.md) found precedents for counting by digit matrices and for period-doubling prefixes. It did not establish precedence for the split problem, which arose within this project.
