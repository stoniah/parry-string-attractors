# Two small CDAWGs can have a quadratically larger joint graph

30 December 2026 · [Independent constructions](join_check.py) · [Collection index](collection.md)

**31 December update.** [New product bounds](sharp.md) and [unequal sizes](scale.md) strengthen the estimates. The [literature review](../Audit2026/product-priority.md) explains how the weaker growing-alphabet separation for separate minima already follows from reversal asymmetry. The examples below control both directions.

Let $e(T)$ count edges of the compact minimal automaton of the nonempty suffixes of $T$, with two distinct fresh outer markers added before building it. Write $e_{\min}(T)=\min(e(T),e(T^R))$. Does the [joint graph](collection.md) of two documents always cost linear space in the sum of their separate graph sizes?

**No.** For every $m\ge2$ the following pair has these exact counts, in **either** orientation.

| Text | Length before outer padding | CDAWG edges |
| --- | ---: | ---: |
| $A$ | $m^2+2m$ | $7m$ |
| $B$ | $2m^2+m$ | $6m+1$ |
| $A\#B$ | $3m^2+3m+1$ | $m^2+12m-1$ |

Thus even choosing the better orientation gives a quadratic separation in terms of the sum of the two separate sizes. The alphabet grows with $m$. The result concerns the size of this representation. It gives no lower bound for all indexes answering the same queries.

## Construction

Let $U_i=1\,2\cdots i$ and $D_i=U_i^R$. Write $V_i=D_i U_i$ and $M=U_mD_m$. Introduce new and mutually distinct symbols $z,c_1,\ldots,c_m,\#$, separate from the outer markers. Take

$$ A=zV_1 zV_2\cdots zV_m,\qquad B=c_1M c_2M\cdots c_mM. $$

For example, at $m=3$ we have $A=z11z2112z321123$ and $B=c_1 123321 c_2 123321 c_3 123321$. In $A$ each initial segment $D_j$ of $V_j$ acquires a different predecessor from the corresponding segment in a longer block. In $B$ the same $D_j$ ends every copy of $M$ and has many successors. These properties combine to create many edges.

## Exact count

Use the standard correspondence between internal nodes and nonempty maximal repeats. Count one outgoing edge per distinct successor, including the final marker, and add the root degree. To count the reverse graph, count predecessors with the initial marker instead. A factor containing a unique marker or any $c_i$ cannot repeat. A repeated factor containing $z$ must be exactly $z$, since $z$ has distinct neighbors on each side across its occurrences.

Within the numbered blocks, a repeated factor containing $11$ must be $D_j U_k$ in $A$. It occurs in exactly the blocks indexed by $i\ge\max(j,k)$. If $j<k$ its predecessor is forced, and if $j>k$ its successor is forced. The balanced factors $V_j$ with $j<m$ branch on both sides. A factor containing $mm$ lies in $B$ and is aligned uniquely within each copy of $M$. Unless it is the entire copy it has at least one forced side. Those two classes cannot mix since $m\ge2$.

Every remaining numbered factor of length at least two is strictly monotone with consecutive symbols. A descending one ending above 1 has a forced successor and an ascending one starting above 1 has a forced predecessor. The remaining possibilities are $D_j,U_j$ for $2\le j\le m$. In $A$, $D_j$ is always followed by 1, and $U_j$ always preceded by 1. In $B$, $D_j$ has a forced predecessor and $U_j$ a forced successor. Neither class is locally maximal. After joining, both classes branch on both sides. At $j=m$ the neighboring letter on the inside of the double peak is $m$, and the end of $A$ is followed by the separator.

Here are the total **right** degrees per class. A zero indicates no such internal node.

| Class | $A$ | $B$ | Joined |
| --- | ---: | ---: | ---: |
| Source including markers | $m+3$ | $2m+2$ | $2m+4$ |
| $z$ | $m$ | $0$ | $m$ |
| Letter 1 | $3$ | $m+1$ | $m+3$ |
| Letters 2 through $m$ | $3(m-2)+2$ | $2(m-1)$ | $3(m-1)$ |
| $V_j$, $1\le j<m$ | $2(m-1)$ | $0$ | $2(m-1)$ |
| $M$ | $0$ | $m$ | $m$ |
| $D_j$, $2\le j\le m$ | $0$ | $0$ | $(m-1)(m+1)$ |
| $U_j$, $2\le j\le m$ | $0$ | $0$ | $2(m-1)$ |

In the joined graph the successors of $D_j$ are $1,c_2,\ldots,c_m$ and the final marker. The successors of $U_j$ are $z,j+1$ for $j<m$ and $\#,m$ at $j=m$. For the letter 1 take the union of $\{1,2,z\}$ and $\{2,c_2,\ldots,c_m,\text{end}\}$. For the letter $m$, the middle of $M$ supplies the extra successor $m$ beyond $m-1$ and the separator.

For left degrees the last two rows exchange totals. All earlier rows keep their totals. In particular the $m$ followers of copies of $M$ become the $m$ distinct predecessors $c_1,\ldots,c_m$, and $z$ has predecessors consisting of the start marker and $1,\ldots,m-1$. Summing gives the displayed formulas.

## Checks and comparison

`python3 -B ExactLength/join_check.py --extended` counts outgoing edges at branching states in a suffix automaton for 52 parameter values up to 200. It also builds the minimized suffix trie independently through $m=8$. Both orientations and all three texts agree. The proof is by hand.

The increasing prefixes with many left contexts in [Relating Left and Right Extensions of Maximal Repeats, equation (1)](https://arxiv.org/pdf/2410.15958#page=2) are closely related. That construction separates orientations on one text. Here the two directions have equal counts in every column, and the change is caused by joining two texts. [CPM 2026 on CDAWG sensitivity](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CPM.2026.8) studies single-character edits. These comparisons do not settle priority. The [binary follow-up](product.md) answers both questions left by this construction. It proves an upper bound in terms of separate sizes and attains quadratic growth over two letters.
