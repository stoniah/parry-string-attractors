# How many complexity profiles have a prescribed number of ones?

31 December 2026 · Research draft · [Unrestricted case](profiles.md) · [Checks](weight_check.py) · [Pulse inversion in Lean](Pulse.lean) · [Referee notes](../Audit2026/weight.md)

For a binary word of length $n$ and weight $k$, record the numbers of distinct contiguous factors at lengths $1,\ldots,n$. Count distinct vectors. In the **linear** model use the word itself. In the **periodic** model use its infinite repetition. We may also restrict to **primitive** words in either model, meaning the repetition has least period $n$.

**Theorem.** For any of these four counts $F(n,k)$, uniformly for $2\le k\le n/2$ and all sufficiently large $n$,

$$
\log F(n,k)=\Theta\left(k\log\left(1+\frac{\sqrt{n\log n}}{k}\right)\right).
$$

Complementation gives the other half. For weight one the periodic count is one. The linear count for $n\ge2$ is $\lfloor n/2\rfloor$. For weight zero there is one profile if powers are allowed.

In particular the bound $\exp(\Theta(\sqrt{n\log n}))$ already holds at **exact balance** for even $n$, with either rounding for odd $n$. This also determines the order of the logarithm in [Shallit's A283502](https://oeis.org/A283502), which includes periods properly dividing $n$. The finite unrestricted problem is [A282949](https://oeis.org/A282949) and [Vogel §7](https://arxiv.org/pdf/1309.3441#page=26).

## Upper bound

Use the [two partitions](profiles.md#upper-bound-by-two-partitions) of weight at most $W=2(n+1)\lfloor\log_2(n+1)\rfloor$ each. In the predecessor column there are just $k+1$ symbols other than zero including the sentinel. Every boundary touches one, and gaps are no more numerous than boundaries by the run count. Hence each partition has at most $h=2(k+1)$ parts. For $h\le\sqrt W$, conjugate the diagrams to get parts of size at most $h$. At $x=e^{-h/W}$ the number of such partitions, including all weights up to $W$, is at most

$$
x^{-W}\prod_{i=1}^{h}(1-x^i)^{-1}
\le e^h(2W/h)^h/h!\le(2e^2 W/h^2)^h.
$$

Here $1-e^{-u}\ge u/2$ on $[0,1]$. For larger $h$ use the unrestricted $\exp(O(\sqrt W))$ partition estimate. Together these give the claimed upper bound. The periodic vector is the first $n$ entries of the linear vector of the doubled word of weight $2k$, with the same order of bound. All later entries equal the least period.

## Few ones

For a single 1 and $n\ge2$ write the two zero counts as $a\le b$. At length $j$ the count is $\mathbf 1_{j\le b}+\min(j,a+1,b+1,n-j+1)$. For $a<b$ the first failure of $j+1$ occurs at $j=a+2$. If $a=b$ it occurs at $j=a+1$, coinciding with the preceding case $a'=a-1$ at the same $n$. The two vectors then agree everywhere by the displayed formula. All remaining first failures are distinct, giving $\lfloor n/2\rfloor$ profiles.

For $2\le k\le n^{1/3}$ put $A=\lfloor n/(4k)\rfloor$. Choose any $k-1$ distinct distances from $[A,2A-1]$ in increasing order between successive ones. Split unused zeros between the two ends as evenly as possible. Each end has at least $2A$ zeros. The closing distance is uniquely longest, forcing primitivity.

For $j\le2A$ both profiles equal
$$
1+j+\sum_g (j-g)_+.
$$
No three ones fit. The first and last ones supply all singleton offsets between them. For each chosen gap $g$ a window spanning it can place its first one in any of $j-g$ positions when $j>g$. Second differences recover every chosen distance. Thus $\log F\ge\log\binom{A}{k-1}=\Omega(k\log n)$ in this range.

## A family of circular words

Take $t\ge6$, $q=2r$ a power of two at least $2^{16}$, and $q\le H\le2q^2$ integral. Use phases $0,\ldots,t-1$ cyclically. The digit radix $h_i$ is $q$ except $h_{t-1}=H$. Write $w_i=\prod_{j<i}h_j$ and $M=\prod_i h_i$. We first produce circular binary profiles of length $O(q^2tM^2)$ with $O(tM)$ ones and logarithmic count $\Omega(tM\log q)$.

A token is its phase and digit. A state consists of $t$ consecutive tokens, thus a starting phase $i$ and one digit per phase. A step discards the first token and appends a digit in phase $i$. For each overlap $U$ of the other $t-1$ tokens, specify three permutations sending discarded digits to appended digits. They are the three edge types.

* In the last phase use shifts by 0, 1 and 2 modulo $H$.
* Otherwise call the first $r$ digits $A_1,\ldots,A_r$ and the remaining digits $B_1,\ldots,B_r$. Use identity, the cycle $A_j\to B_j\to A_{j+1}$ with indices taken cyclically, and the permutation $A_j\to A_{\pi_U(j)}, B_j\to B_{j+1}$. Independently at each overlap choose $\pi_U$ sending each half of $[1,r]$ bijectively to the other half.

Every state has three entering and three leaving edges. One can advance unchanged to any phase and apply its cycle as often as needed on successive visits. The graph is strongly connected. Spell one Euler circuit per assignment cyclically by the first token of each state on departure. Each $t$-token word appears three times and the $t+1$-token windows realize precisely the prescribed edges.

At each state the circuit pairs each entering edge type with a leaving edge type. Retain the largest class with identical pairings at **all** states. There are at most $6^{tM}$ such records, as the record contains only types. The retained class has size at least

$$
\left((r/2)!^2\right)^{(t-1)M/q}/6^{tM}=\exp(\Omega(tM\log q)).
$$

Indeed each variable table contributes at least $(q/2)\log(q/(4e))$ to the log before this loss. The pairing argument is existential. We need no fast algorithm for finding this class.

## Spelling each token in binary

Use $W_0=10q^2$, $B=r+r^2$ and tile lengths
$$
\lambda_i(b)=W_0(8M+i+t w_i b),\qquad 0\le b<h_i.
$$
Use zeros except for the following marks.

* At a fixed offset after the first $B$ positions place `011110` followed by a one-hot header of width $\sum_i h_i$ specifying the token.
* For $A_j$ only, put one 1 at distance $rj$ from the left and one at distance $j$ from the right, counting from 1. The last phase has no such pulses.

These fields are disjoint with space to spare. Every marker occurs at the designated offset since runs elsewhere have length at most two, even across seams. Each tile has at most seven ones. Each phase emits $3M/h_i$ copies of each digit. Thus the weight is fixed and the circumference $C$ is fixed, of order $W_0 tM^2$, using $\sum_i w_i(h_i-1)=M-1$.

Write $m(U)$ for the sum of tile lengths in a $t-1$ overlap. All these targets are distinct multiples of $W_0$. Divide by $W_0$ and reduce modulo $t$ to recover the omitted phase. Subtract the fixed terms and divide by $t$ to read the other digits in mixed radix. Put $J=\max_U m(U)+B$.

## Recovering a permutation

Compare two retained circuits at the differing overlap $U$ of **least expanded length**, at lengths $L=m(U)+d$ for $2\le d\le B$. A factor touches two end tiles in nonempty pieces of lengths $x,y$ and has an internal word of full tiles strictly between them. A whole first or last tile still counts as an end piece. There is at least one internal tile since $8(t-1)M>2(8M+t-1+tM)$. A complete internal tile anchors every reading by its marker and header. In either reading every wholly visible tile has its marker and full header, so is also a complete tile in the other reading. Internal tiles are exactly the complete tiles meeting neither endpoint. Thus the internal word, $x,y$ and the two binary pieces are intrinsic. In particular we need not identify the digits of partly visible end tiles.

Count distinct tuples of these data, grouping by internal word.

1. With at most $t-2$ internal tokens, all legal extensions by two tokens occur, independently of the tables.
2. With at least $t$ internal tokens, test any specific extension by two tokens by sliding its $t+1$ windows. Each transition uses a $t-1$ overlap entirely inside the internal word, omitting at least one tile. Its target is at most $L-2-\min\lambda<m(U)$. Its edge and type are therefore common. At every intermediate state consecutive types must match the common pairing. Each type identifies one entering and one leaving edge there since each edge type acts by a permutation. This condition suffices since the first edge occurs and each successor is forced. The set of complete extensions agrees, hence so do its projections to end pieces.
3. With $t-1$ internal tokens we see exactly one table. Shorter targets agree and larger ones cannot fit. Only $U$ can matter.

For $U$, a suffix of length $x$ distinguishes just the $A_j$ with $x\ge j$ from a common zero string and from each other. A prefix of length $y$ similarly distinguishes $A_l$ with $y\ge rl$. The $B$ digits supply the zero pair and, via the cycle, every pair with just one visible digit. Identity supplies all visible diagonal pairs. The permutation adds exactly one new pair for each $x\ge j,\ y\ge r\pi_U(j)$, since it has no fixed points. Summing over $x+y=d$ gives the only varying term in the factor count,
$$
S(d)=\sum_{j=1}^r (d+1-j-r\pi_U(j))_+ .
$$
Its second backward difference at $d$ counts codes $j+r\pi_U(j)=d$, with $S(0)=S(1)=0$. These codes recover both digits uniquely and are at most $B$. Two different permutations must therefore give different profiles through $J$. [Lean checks this last inversion](Pulse.lean).

## Prescribing length, weight and least period

Let $D=\sum_i\lambda_i(h_i-1)$, so $J\le D-8MW_0+B<D$. The $t+1$ maximal digits starting in phase zero occur by an identity transition. Begin at the first 1 of the first marker of this block. Read $C+D+4$ letters cyclically to form $X$. It ends with the fourth 1 of the corresponding marker one round and $t$ more tokens later. Both fringes of length $J$ are fixed. The weight of $X$ is fixed since the extra $D+4$ letters are common. Its factors through $J$ are exactly those of the circle.

Use
$$
0^a 1^P X 1^R 0^b,\qquad P,R\ge5,\quad a,b\ge J.
$$
Choose these lengths identically across the family. For lengths through $J$ the outer cut introduces no new circular factors. All windows outside or crossing $X$ form a fixed set by the common fringes. Their intersection with the original factor set is fixed too. Those containing five consecutive ones are absent from the circle. A window crossing into $X$ without five consecutive ones stays inside the end run of ones. The remaining padding windows are constant or have just one change. Such words contain no complete tile because of `011110`, so their occurrence is determined by the common support of adjacent token pairs. Thus every profile changes by the same vector through $J$. The exterior zero run is uniquely longest since internal runs are shorter than twice the maximum tile length. This proves primitivity.

Consequently some absolute $c$ suffices whenever $n\ge c q^2tM^2$ and $c tM\le k\le n/2$. Indeed $X$ has length $O(q^2tM^2)$ and weight $O(tM)$, and $J=O(q^2tM)$. Choose $P=5$ and $R$ to hit weight $k$, then split the remaining zeros evenly.

## Fitting the parameters

Let $n^{1/3}\le k\le n/2$, $s=\min(k,\sqrt{n\log n})$, $V=\sqrt{n\log n}/s$. Round $2^{16} V^{1/8}$ up to a power of two $q$. Fix a sufficiently small absolute $\epsilon>0$. Choose $t$ largest with $t q^t\le\epsilon s$ and take $H=\lfloor\epsilon s/(t q^{t-1})\rfloor$. Uniformly for sufficiently large $n$ we have $t\ge6$ since $6q^6=o(n^{1/3})$. Maximality gives $q\le H<2q^2$ and $(1-1/q)\epsilon s\le tM\le\epsilon s$.

We have $\log(\epsilon s)<\log(t+1)+(t+1)\log q\le3t\log q$, hence $t\ge\log n/(12\log q)$. In particular
$$
\frac{c q^2tM^2}{n}\le12c\epsilon^2\frac{q^2\log q}{V^2}.
$$
The last ratio is bounded absolutely for $V\ge1$. Choose $\epsilon$ small enough for both length and weight budgets. The log count is at least of order $s\log(1+V)$, equivalent to the claimed order also when $k\ge\sqrt{n\log n}$.
