# How many lengths attain normalized substring complexity?

31 December 2026 · [Constructions](attainment.py) · [Dynamic tie queries](lengths.md) · [Review, tests and literature](../Audit2026/epochs.md)

For a word of length $n$ on exactly $A$ observed letters write $d_j$ for the number of distinct factors of length $j$. No sentinel is counted. Put $\delta=\max_{1\le j\le n} d_j/j$ and let $J$ be the set of all maximizing lengths. Large $J$ matters when an index must answer queries about ties. The set need not be an interval. For `abbababbbba` the counts are $2,3,5,8,7,6,5,4,3,2,1$, so $J=\{1,4\}$.

## Sharp finite bound at prescribed integer density

**Theorem.** Fix $A\ge2$ and an integer $A\le k\le A(A-1)$. Define

$$
s=\begin{cases}
1 & k=A,\\
2 & A<k\le A^2/2,\\
3 & A^2/2<k\le A(A-1),
\end{cases}
\qquad R=\left\lfloor\frac{n+1}{k+1}\right\rfloor.
$$

There is a length-$n$ word on exactly $A$ letters with $\delta=k$ if and only if $R\ge s$. When feasible the largest possible number of maximizing lengths is **$R-s+1$**. In fact every interval $[s,r]$ for $s\le r\le R$ occurs as the exact set $J$.

**Upper bound.** Every maximizer satisfies $kj=d_j\le n-j+1$. Also $d_1=A$ and $d_2\le A^2$ whenever defined. These give $s\le j\le R$. Unconditionally $\delta\ge A$ gives $j\le\lfloor(n+1)/(A+1)\rfloor$. The $k=A$ construction attains this many ties. Unary words have just one maximizing length, 1.

## A ring and a walk with distinct edges

All constructions start at length $(k+1)r-1$. Prepend as many copies of the initial letter as needed. This padding lengthens only the first run.

For $k=A$ take $0^r1^r\cdots(A-1)^r0^{r-1}$. When $j\le r$ we see the $A$ constants and $j-1$ factors across each of the $A$ different directed boundaries. No factor crosses two boundaries. For $r=1$ the final run is absent and only the constants matter. Above $r$ at most one constant survives and at most $A(j-1)$ nonconstants are possible by charging each occurrence to a crossed boundary. Thus $J=[1,r]$ even with padding.

The next construction allows more starting lengths than the theorem needs. Take $k>A$, $2\le s\le \min(r,k-A+1)$ and

$$
t=\left\lceil\frac{k-A}{s-1}\right\rceil,\qquad k+t\le A(A-1).
$$

Take the directed ring $0,1,\ldots,A-1,0$, then the first $k+t-A$ edges of an Euler tour from 0 in the remaining loopless complete digraph. The remaining graph is balanced and contains the reverse ring ($A\ge3$). Group the first $2t$ edges after the ring into consecutive pairs. All other edges are single. We have $k$ steps.

* Put a long run at the initial vertex and at the end of each step. The first $A$ long runs have length $r$, the remaining ones length $r-1$.
* A pair passes through a short intermediate run called a marker. Its length $u$ is positive. Take $t$ lengths summing to $k-A$, with maximum $s-1$, by taking full parts and one possible remainder. The total length is as claimed.

For $j\le r$ no window crosses two steps because the separating long run has at least $r-1$ letters. Each single step contributes $j-1$ different words. A marker contributes

$$
2\min(j-1,u)+\max(0,j-1-u)=(j-1)+\min(j-1,u)
$$

from the two possible single boundaries and from crossing both. A nonconstant word identifies a directed edge, hence that particular occurrence of the edge in the construction. The location of its first transition fixes the window. Thus
$d_j=A+k(j-1)+\sum_u\min(j-1,u)$,
which is $kj$ exactly for $s\le j\le r$ and smaller below $s$. For $j>r$, the same per-step count is an upper bound on **occurrences** meeting a transition of that step, even if they also meet other steps. Indeed each of the two boundaries of a marker has at most $j-1$ possible start offsets and their union before clipping to the text has the displayed size. At most one constant survives. The bound becomes $1+k(j-1)+k-A<kj$.

Taking $s=2$ gives $t=k-A$ and requires precisely $2k\le A^2$. The remaining range requires reusing directed edges.

## Two uses of an ordered pair

Let $A^2/2<k\le A(A-1)$ and $r\ge3$. Then $A\ge3$. Use $A$ direct ring steps and $h=k-A$ steps through markers of length one. Put
$q=\min(\lfloor h/2\rfloor,A(A-3)/2)$
and $g=h-2q$, so $0\le g\le A$. All letter arithmetic is modulo $A$.

1. Choose $q$ unordered pairs of distinct nonneighbors on the ring. At vertex $x$, before leaving along the forward ring, insert an excursion $x,y,x$ for each chosen pair containing $x$ and its partner $y$. The middle letter is a marker. Both ends are long runs. Each pair gives two opposite excursions.
2. Use $g$ further steps $x,x-1,x-2$, again with a marker in the middle. If $A$ is odd, or $g\le A/2$, append these steps successively from 0 after the ring. Otherwise insert a full orbit of $A/2$ steps from 1 at its ring visit, returning to 1. Append the remaining steps from 0. In each case all reverse-step starts are distinct. For even $A$ the two orbits use opposite parities.
3. Put length $r$ at the first **long** visit to each letter, and $r-1$ at every subsequent long visit. The $k+1$ long runs and $h$ markers have total length $Ar+(k+1-A)(r-1)+h=(k+1)r-1$. Pad on the left as before.

No marker edge is a forward ring edge. Among the marker steps, each ordered edge occurs at most once entering a marker and at most once leaving one. This follows separately for the nonneighbor excursions and the reverse ring, which are disjoint.

For $3\le j\le r$ only one step can contribute transitions to a window. A marker contributes exactly $j$ windows, distinguished by its position. For windows with two runs, an edge reused on opposite sides of a marker gives run lengths $(j-1,1)$ and $(1,j-1)$, now distinct. A window with three runs determines its step by the edge entering the marker, and the marker offset determines its start. The $A$ constants are all present. Hence

$$
d_j=A+A(j-1)+hj=kj.
$$

For $j>r$ charge each nonconstant occurrence to a crossed direct edge or to a marker that it contains. The upper bound $1+A(j-1)+hj<kj$ suffices. Lengths 1 and 2 were already excluded. This completes the theorem.

**Scope.** The proof is constructive and informal. It gives no classification of all sets $J$. For $k>A(A-1)$ or nonintegral $\delta$, the upper bound from available windows still applies, but this construction does not settle attainability. The next obstruction is that the marker scheme uses up the available ordered edge types. Longer distinguishing contexts might replace them.
