# Encoding arbitrary sets of isolated maximizing lengths

31 December 2026 · [Construction](gaps.py) · [Checks](gaps_check.py) · [Capped potential in Lean](Rare.lean) · [Counting profiles](profiles.md) · [Audit](../Audit2026/profiles.md)

Write $d_j$ for distinct length-$j$ factors of a nonempty finite word without a terminator. Let $\delta=\max_j d_j/j$ and $J$ be the set of maximizing lengths. A binary word has **distinct gaps** here if the distances between consecutive ones are pairwise distinct. Leading and trailing zeros are unrestricted.

**Theorem.** Fix any reduced $0<p/q<1$. Among distinct-gap words of length $n$ whose $\delta$ has fractional part $p/q$, the largest cardinality of $J$ is $\Theta(\sqrt{n/q})$, and the number of different sets $J$ is $\exp(\Theta(\sqrt{n/q}))$, uniformly for $n/q$ sufficiently large. The lower bounds hold inside one family with fixed length, counts of both letters and exact $\delta$. Any nonempty subset of a common arithmetic progression is realizable. One adjacent swap toggles an individual membership bit as long as the chosen set remains nonempty.

For $q=2$ this also shows that the number of distinct **full profiles** in the distinct-gap class is $\exp(\Theta(\sqrt n))$.

## Upper bounds

Suppose every factor containing at least $s\ge1$ nonzero letters occurs at most $c\ge1$ times. Take $s=2,c=1$ for distinct gaps. The first pair of ones and its offset determine the occurrence. In the [partition argument](profiles.md#upper-bound-by-two-partitions) count the unique sentinel as nonzero. Any context crossing it is unique.

Predict zero until a context contains $s$ nonzero letters, then predict a modal predecessor. For a context with $h$ nonzeros and multiplicity $v$ give each occurrence credit

$$
(s-h)_+ + \min(\lfloor\log_2 c\rfloor,\lfloor\log_2 v\rfloor).
$$

On prepending the actual preceding symbol neither term increases. An error in the first stage spends a unit of the first term. In the second stage $v\le c$ and the new multiplicity is at most half, spending one unit of the second term. Since modal prediction alone is optimal in aggregate at each depth, $\sum E_j\le K=(n+1)(s+\lfloor\log_2 c\rfloor)$. Both partitions have weight at most $2K$. This proves the claimed profile upper bound.

For nonintegral $\delta$ with reduced denominator $q$, every maximizing $j$ is a multiple of $q$ and isolated. Neither endpoint $1,n$ can win. Hence $2d_j-d_{j-1}-d_{j+1}>0$. By the profile formula this is the multiplicity of part $j$ in $B$ minus that in $G$. Consequently $\sum_{j\in J} j/q\le2K/q$. Counting partitions and using $1+\cdots+|J|\le2K/q$ proves both upper bounds. The same argument for unrestricted words uses $K=(n+1)\lfloor\log_2(n+1)\rfloor$.

## Construction

Take $L\ge4$, $\rho=p/q$, and define

$$
T=q(2L^2+2L+1)-4Lp,\quad b=\min\{v\ge1:qv^2\ge T+3\},\quad f=qb^2-T-2.
$$

Then $1\le f\le q(2b-1)$ by minimality and $L+2\le b\le2L-1$ by testing $L+1$ and $2L-1$. Put $D=b-L+\rho$. Choose bits $e_L,\ldots,e_b$ with both endpoints 1. Prescribe zeros at precisely the desired interior indices.

For each of the following positive distances $g$, in order, write $0^{g-1}1$. Finish with at least $4qb$ zeros.

1. The initial distance $f$.
2. The $b$ distances $q(2i-1)$ for $1\le i\le b$.
3. The $b-L$ distances $h_i=4qi+4(q-p)+e_{i+1}-e_i$ for $L\le i<b$.

The actual gaps after $f$ strictly increase, with $4qi<h_i<4q(i+1)$. Their sum is independent of the interior bits by telescoping. Changing one interior bit shifts just the one immediately before its indexed gap by one position. The total length with the minimum tail is at most $16qL^2$ by $b<2L$. Since $b=\sqrt2 L+O(1)$ uniformly, choose $L=\lfloor\sqrt{n/(16q)}\rfloor$ and extend the tail to obtain the required order of magnitude.

## Counting and excluding unintended ties

Let $H=h_{b-1}$. An upper bound for $d_j$ is
$$
1+\min(j,H)+\sum_g\min(g_{\rm prev},(j-g)_+)
$$
where the sum uses actual gaps, taking $f$ as the first previous distance. The first two terms count possible constant-zero and single-one factors. The last one in the word realizes every single-one offset for $j\le H$. For at least two ones, charge the window to its first pair. It may start at most $g_{\rm prev}-1$ letters before the first one, and has to include the second. These starts give distinct words by gap uniqueness. None is truncated at the right for $j\le H$. The bound is exact throughout that range.

For $j\le q$ use $d_j\le1+j<Dj$. For $q\le j\le 2qb$ the late gaps are absent. The sum of the uncapped terms for the odd multiples is at most $j^2/(4q)$ by completing the square. Their caps subtract $(j-a)_+$ with $a=q+f$ and $\sum_{i=1}^{b-1}(j-4qi)_+\ge j^2/(8q)-j/2$ by summing the progression. Hence
$d_j\le1+3j/2+j^2/(8q)-(j-a)_+$.
For clarity, writing $u=b-L$, the difference between $Dj$ and this last bound expands to

$$
-1+\frac{j}{2qL}+\frac{(u-2)(L-u)j}{4L}
+\frac{(L-2)j(2qb-j)}{8qL}+(j-a)_+-\frac{j(j-a)}{4qL}.
$$

The term containing $u$ and the last two terms combined are nonnegative. The rest is concave in $j$, positive at $2qb$ since $b>L$, and positive at $q$ since $(L-2)q(2b-1)/(8L)\ge11/8$.

For $j\ge2qb$ temporarily allow $j$ single-one offsets and omit the caps on late gaps. Call this envelope $S(j)$. Until $4qb$ those caps are inactive since $h_L+q(2b-1)>4qb$. All odd-multiple terms have started. The first has saturated. The others saturate at $4qi$, $1\le i<b$. At $4qL$ the first $L$ saturated terms sum to $f+q(L-1)^2$, while the remaining terms sum to $(b-L)4qL-q(b^2-L^2)$. Substitution gives $D(4qL)-S(4qL)=1$. Before this point the envelope slope is at least $1+b-L>D$.

On $4qi\le j\le4q(i+1)$ for $L\le i<b$, the slope of $S$ is $b-L$ then $b-L+1$, changing at $h_i$. Therefore the deficit starts at $e_i$, ends at $e_{i+1}$ and is strictly positive in the interior. Indeed its net change is $h_i-4qi-4(q-p)$. All interior grid points are at most $H$, so the bound is exact there. Beyond $4qb$ restore the singleton cap by subtracting $(j-H)_+$ from $S$. This upper bound has slope $b-L<D$ and is already strictly below the line.

Thus $J=\{4qi:e_i=0\}$ and $\delta=D$ whenever at least one interior bit is zero. If all bits are one, $D$ is a strict upper bound. This distinction is essential for encoding at fixed density.
