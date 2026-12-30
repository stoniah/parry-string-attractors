# Exact forward BBWT distances with two exceptional letters

Research draft, 30 December 2026. A hand proof with an independent finite check. This extension has not been formalized in Lean. See the [priority review](../../research/log/2026-12-30.md).

Fix $k\ge 1$ copies of a letter $p$ and two exceptional letters $x\le y$ with $p\notin\{x,y\}$. A move rotates arbitrarily and applies forward BBWT once. Final rotations are free. The directed diameter is the maximum over ordered pairs of words of the minimum number of moves.

| Order type | Diameter |
| --- | --- |
| $x=y$ | 0 for $k=1$, otherwise 1 |
| $x<y<p$ | 1 |
| $p<x<y$ | 1 for $k\le 2$, otherwise 2 |
| $x<p<y$ | 1 for $k=1$, otherwise 2 |

This treats a special case of the forward question in [Zheng, Section 7](https://doi.org/10.5281/zenodo.25117531). For $x<p<y$, [Shen, proof of Theorem 4(a)](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L256-L275) gives inverse formulas that immediately imply the one-step relation and diameter below. We include the direct calculation for completeness. The projection in part (b) also reduces the equal-low-letter case to the distinct-low-letter case. See the [audit](../../Audit2026/sparse.md). Shen's Section 6.3 counts individual shifts as steps. The diameter here counts only BBWT calls.

## Encoding

Set $n=k+2$. A rotation class has a representative $xp^iyp^j$, $i+j=k$. For $x<y$ the gap $i$ identifies the class. If $x=y$, identify $i$ with $k-i$. Given the one-based positions $P_x,P_y$ of the two distinct letters in the output, the new gap is

$$
h=(P_y-P_x-1)\bmod n.
$$

We compute the two positions by ordering the periodic rotations of all Lyndon factors. An occurrence contributes its letter to the row that starts immediately after it in its factor, with circular wraparound. We count a run of length zero as the row starting at the following exceptional letter. Each table lists all $n$ cuts including the endpoints.

## Both letters below the repeated letter

First assume $x<y<p$. Use $X_s=p^{j-s}xp^iyp^s$ for $0\le s\le j$ and $Y_s=p^{i-s}yp^jxp^s$ for $0\le s\le i$. Initial copies of $p$ are singleton factors with rows at the end. The core of $X_s$ is Lyndon because it starts with the unique minimum. The core of $Y_s$ factors into $yp^j$ and $xp^s$ in decreasing order.

Order the remaining rows by increasing length of the initial $p$-run. At equal length put the row followed by $x$ first. There are two lists of lengths, $0,\ldots,i$ and $0,\ldots,s$ for $X_s$, or $0,\ldots,j$ and $0,\ldots,s$ for $Y_s$. Counting in the merged order gives the following ranks.

| Cut | $P_x$ | $P_y$ | $h$ |
| --- | --- | --- | --- |
| $X_s$, $s\le i$ | $2+i+s$ | $1+2s$ | $j+s$ |
| $X_s$, $s>i$ | $2+2i$ | $2+s+i$ | $s-i-1$ |
| $Y_s$, $s\le j$ | $1+2s$ | $2+j+s$ | $j-s$ |
| $Y_s$, $s>j$ | $2+s+j$ | $2+2j$ | $k+1+j-s$ |

If $j\ge i$, the first two rows cover $[j,k]$ and $[0,j-i-1]$, while the third covers $[j-i,j]$. If $j<i$, the first, third and fourth cover $[j,2j]$, $[0,j]$ and $[2j+1,k]$. Hence every gap is attainable in one move. There are at least two classes.

## Both letters above the repeated letter

For $p<x<y$ use the other endpoint to measure the cut, $X_s=p^sxp^iyp^{j-s}$ and $Y_s=p^syp^jxp^{i-s}$, with the same ranges of $s$. Trailing copies of $p$ are singleton factors whose rows precede the core. Omit their common offset from both ranks.

The core of $X_s$ is one Lyndon factor when $s\ge i$. Otherwise it splits into $p^s x$ and $p^i y$. For $Y_s$ it is one factor when $s>j$, and splits into $p^s y$ and $p^j x$ otherwise. Indeed, the longer initial run sorts first, and at equal lengths $x$ sorts first. Within a run, a shorter suffix starts later in lexicographic order. The rows now merge by decreasing run length, still breaking ties with $x$ first.

| Cut | $P_x$ in core | $P_y$ in core | $h$ |
| --- | --- | --- | --- |
| $X_s$, $s\ge i$ | $s-i+2$ | 1 | $k-s+i$ |
| $X_s$, $s<i$ | $i-s+1$ | 1 | $k+1-i+s$ |
| $Y_s$, $s>j$ | 1 | $s-j+1$ | $s-j-1$ |
| $Y_s$, $s\le j$ | 1 | $j-s+2$ | $j-s$ |

If $i\le j$, cut $X_i$ reaches $k$. Otherwise $Y_j$ reaches 0. From 0 the cuts $X_s$ cover every gap. From $k$ the cuts $Y_s$ cover $0,\ldots,k-1$ and staying put costs zero. Thus two moves suffice. For $k\ge 3$ the source $i=1$ cannot reach 0 in one move, by the table. For $k=1,2$ the endpoints already suffice as sources except for $i=j=1$, where $X_1$ and $Y_1$ reach both endpoints.

## The repeated letter lies between the others

For $x<p<y$ use the first convention for $X_s,Y_s$. In $X_s$ the initial copies of $p$ are singletons and the remaining core is Lyndon. Rows start with $x$, then $p^r x$ for increasing positive $r\le s$, then the singletons, then $p^r y$ for decreasing positive $r\le i$, then $y$. This gives $P_x=j+2$, $P_y=s+1$, hence $h=i+s$.

The factors of $Y_s$ are $p^{i-s}y$, then $j$ singletons $p$, then $xp^s$. The same order rule gives $P_x=s+1$, $P_y=s+j+2$, hence $h=j$. The one-step set is exactly

$$
[i,k]\cup\{k-i\}.
$$

To reach $h\ge k-i$ first reflect to $k-i$, then move up to $h$. For $h\le k-i$ move up to $k-h$ and reflect. For $k\ge 2$ source $k$ misses 1 in one step. For $k=1$ reflection suffices.

## Identical exceptional letters

Use the cut convention for the relevant side of $p$. As $x=y$, it suffices to analyze $X_s$ and interchange $i,j$ for $Y_s$. In either order the core is one Lyndon factor if $s>i$, and two if $s\le i$. This follows by comparing $xp^i$ with $xp^s$ for high $p$, or $p^s x$ with $p^i x$ for low $p$. Equal blocks give equal factors.

In the high case merge the two lists of run lengths in increasing order. At a tie, look past the next $x$ and prefer the shorter following run. For $s>i$ the two rows contributing $x$ have ranks $2i+2$ and $s+i+2$ since the shorter run leads into the longer one. For $s<i$ their ranks are $2s+1$ and $s+i+2$ since each run leads into itself. For $s=i$ the final two core rows tie and both contribute $x$.

In the low case merge in decreasing order and prefer the longer following run at a tie. Suppressing the offset of singleton rows, the ranks are 1 and $s-i+1$ if $s>i$, and 1 and $i-s+2$ if $s<i$. For $s=i$ both first rows contribute $x$. These counts also cover empty runs.

Consequently the two output gaps are $d,k-d$, where $d=i-s$ if $s\le i$, and $d=s-i-1$ otherwise. Choose $i\le j$. The $X_s$ cuts cover $[0,i]$ and $[0,j-i-1]$ in $d$, and $Y_s$ covers $[j-i,j]$. This includes every smaller gap. There is only one rotation class exactly when $k=1$.

## Reproduction

Run `python3 -B notes/two_exceptions.py 32` from the BBWT directory. The script checks the enumeration of rotations, compares both individual ranks and every predicted gap with the direct periodic-row transform in [verify.py](../verify.py), and computes directed distances by breadth-first search using the observed gaps. It passed 65,440 labelled cuts and 44,144 ordered pairs of classes for $1\le k\le32$. The labelled count includes both descriptions of a class when the exceptional letters coincide.
