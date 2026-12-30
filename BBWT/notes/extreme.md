# A uniform directed BBWT bound for four distinct exceptions

31 December 2026 · Computer-assisted draft · [Audit and related work](../../Audit2026/logic.md)

**Theorem.** Take four distinct letters $a<b<c<d$, each once, and $k\ge0$ copies of any other letter $p$. With rotations free, **27 forward BBWT calls suffice** between any ordered pair of words of this content.

| Number of exceptions smaller than $p$ | Reach three gaps of total at most 30 | Reach any contiguous order | Finish | Total |
| --- | ---: | ---: | ---: | ---: |
| 0 | 12 | 7 + 3 | 3 | 25 |
| 1, 2, 3 | [Separate proof via integer sets](exception-code.md#four-exceptions-and-free-rotations) | | | 12 |
| 4 | 12 | 7 + 4 | 4 | 27 |

The table for extreme ranks applies from $k=35$. For $1\le k<35$ see the [all-pairs computation](collisions.md) and its [rerun](../../Audit2026/four.md). At zero the unused bulk letter may have any rank. The [five-call example](collisions.md#the-five-call-witness) gives a lower bound on the best universal constant. The previous [1353-call proof](maximum.md) for a largest bulk letter remains separate.

## The same four numbers at either extreme

Let $H$ be the sum of the three smallest circular gaps between consecutive exceptions. Choose one gap $A$ and an integer $0\le x\le A$. Leave $A-x$ singleton factors at the **beginning** of the cut for $p$ largest or the **end** for $p$ smallest. Retain the other $x$ copies at the opposite end. Sort the gap lengths after replacing $A$ by $x$ as $L_1\ge\cdots\ge L_4$. By the [row formula](exception-code.md#counting-the-rows), the next circular gaps are

$$y_i=i(L_i-L_{i+1})+t_i-t_{i+1}\quad(i=1,2,3),\qquad
y_4=4L_4+t_4+A-x,$$

where $0\le t_i<i$. Equal successive lengths have $t_i\ge t_{i+1}$. In particular cutting a largest gap down to the smallest $d'$ decreases $H$ by at least $3d'$.

The [first three calls of the earlier proof](maximum.md#six-calls-to-a-bounded-sum) use only these formulas and continuity in the following discrete sense. When $x$ increases by one, each output gap in the displayed order changes by at most four, with bounds $2,3,4,3$ respectively. This holds even with nonzero smallest gap. For $p$ smallest read the rows **backwards**, so depths increase, labels descend within a depth and singleton rows come last. Each run belongs to the high letter following it. Thus the labels attached to the four lengths stay fixed as $x$ varies. Factor starts and emitted letters may change. The earlier argument counts positions of full rows, which are independent of these changes. It therefore applies verbatim to this reversed row list.

For $k\le40$, $H\le30$ already. Otherwise the three calls give sorted gaps $A\ge B'\ge c'\ge d'$ with $c'\le3$ and $d'\le2$.

## Discrete balancing in three more calls

Vary the fourth cut $x$ in $A$. Sort its actual output as $\alpha\ge\beta\ge\gamma\ge\delta$. Define

$$m=(\alpha-\beta)/2+2\delta,\qquad
F=m-\min(2(\beta-\gamma),3(\gamma-\delta)).$$

Throughout, $\delta\le y_3\le11$ because $L_3\le3$. At zero the lengths are $B',c',d',0$. We have $y_2\le7$, $y_3\le8$, $\gamma\le8$ and $F\ge-24$. Also $y_4\ge A$ is a maximum, since $A\ge11$. At $x=A$ we have $y_4\le11$. If it is still a maximum there, $F\le 11/2+22$. Otherwise at a tie or a change of maximizer the top two come within four, so $F\le24$ somewhere. Sorting preserves the bound of four on coordinate changes. Thus $m$ changes by at most twelve and the minimum term by at most 24. A jump of at most 36 cannot skip the whole interval $[-28,28]$. Choose $x$ with $|F|\le28$.

For call five shorten $\alpha$ to $\min(\alpha,\lfloor(\alpha+\beta+4\delta)/2\rfloor)$, which is at least $\beta$. The middle two output gaps have minimum in $[m-31,m+30]$ by the formula for $F$. When the floor is at most $\alpha$, the other two gaps are $\lfloor m\rfloor-t_2$ and $\lceil m\rceil+t_4$. Thus the three smallest lie in $[m-31,m+30]$ with upper endpoint improvable to $m+4$ for the two specified gaps. In particular their spread is at most 61. When the floor exceeds $\alpha$, we have $\alpha-\beta<4\delta$, hence $m<4\delta$. The first and fourth gaps are at most 44 and 47, and the smaller middle one is at most 74. So the three smallest have spread at most 74 in either case.

For call six shorten the largest gap to the second largest. Writing $b',c'',d''$ for the three smaller gaps before the call, the fourth output gap gives $H\le 2b'+c''-3d''\le222$.

## Two finite reductions

[The verifier](reduction.cpp) checks the stages $244\to77$ and $77\to30$, each in at most three calls. It additionally checks $363\to244$ for use with the older balancing proof.

For each possible sum $h$ above the stage goal $g$, enumerate $b'\ge c'\ge d'\ge0$ with this sum. The fourth gap is $b'+E$ with arbitrary $E\ge0$. If $h-3d'\le g$, one call suffices. Otherwise:

1. Choose $x\le b'$ in the fourth gap, leaving all $E$ extra copies among singleton factors. For the base lengths enumerate **all** 24 digit triples and discard only results with a negative gap. The real result has the extra $E$ in its fourth gap.
2. For each possible result choose a second cut in its fourth gap, keeping $y$ of its base length $z$ and again leaving the padding in singletons. Sort the retained lengths as $L\ge M\ge N\ge P$. Put $r=z-y+4P$. The fourth output is at least $r+E$. Every gap is at least
$$s=\max(0,\min(L-M-1,2(M-N)-2,3(N-P)-3,r)).$$
3. Cut a largest gap down to the smallest. Now $H\le h+b'-r-3s$. Accept the second cut only if this is at most $g$.

This is an existential first choice, a universal digit test and an adaptive second choice. The padding stays in the designated gap even if another gap becomes larger. [A second implementation](../../Audit2026/reduction_check.cpp) generates digits from permutations. Both pass 1,366,396 triples including the optional older stage. This proves the twelve-call prefix.

## From the small gaps to any target

For $p$ largest use the previous [marked graph and four-call finish](maximum.md#a-finite-graph-valid-for-every-padding). The remaining argument is for $p$ smallest.

**Marked graph.** As before use base total 35, with arbitrary padding in the marked final gap. An order and three internal gaps of sum at most 30 leave at least five base copies in the mark. [The program](minimum.cpp) enumerates the 24 orders and all five-part linear gap compositions of 35. The leading run belongs to the first token. The trailing copies are singleton factors, whose output rows come **first**. Rotate those leading rows to the outside gap. Each base word supplies two legal edges for every padding.

* Add padding to the trailing singleton factors. The input and output marks are both outside.
* Add padding before the globally least token in order $(-G_x,x)$. Its run is already longest and wins every relevant tie. All comparisons between tokens stay fixed, hence so do the factorization and cyclic predecessors. The first nonsingleton full row stays first and emits the same exception. The extra rows just after it emit $p$. Thus mark the input gap before that token and the output gap just after the first emitted exception.

The graph has 202,464 marked vertices. With center $abcdp^{35}$, breadth-first search in the reversed graph covers the 130,944 required sources in seven calls. Forward search covers the 24 contiguous orders in three. A path lifts edge by edge with the same padding.

**Three-call finish.** Work backwards from the target. An abstract state records the order starting at $a$ and four bits for positive gaps. For each gap vector and each gap $j$, let the linear last column end with $t=0,\ldots,\min(3,g_j)$ copies from that gap. Its other $g_j-t$ copies lead the column. Apply the inverse to find a predecessor.

For these choices replacing any gap $g\ge4$ by $4+((g-4)\bmod 6)$ preserves every resulting abstract state. In the [decoder](exception-code.md#decoding-and-the-affine-parametrizations) the fourth difference uses $t$, and the singleton count is affected only in magnitude when positive. The other three divisions have divisors $3,2,1$. Subtracting multiples of six leaves all remainders unchanged, inductively from the right. Every changed quotient remains strictly positive. Thus the full-row order, zero lengths, cycle links, order of cycle minima and positivity after merging the outside gaps are unchanged.

[Enumerate representatives](minimum.py) with each gap in $0,\ldots,9$. Start with 30 states having at most one positive gap. Add a state when **every** representative has **some** inverse choice in the preceding closed set. The three rounds add 12, 24 and 30 states, covering all 96. This quantifier order allows the choice to depend on the exact gaps. Reversing the predecessor chain gives forward calls only.

## Reproduction and limits

~~~sh
mkdir -p .lake/build
for f in BBWT/notes/reduction Audit2026/reduction_check BBWT/notes/minimum Audit2026/minimum_rows; do
  c++ -std=c++17 -O3 -Wall -Wextra "$f.cpp" -o .lake/build/four-check && .lake/build/four-check || exit 1
done
python3 -B BBWT/notes/minimum.py
python3 -B Audit2026/minimum_cycles.py
~~~

The independent [expanded-row check](../../Audit2026/minimum_rows.cpp) also covers all smaller totals for the minimum rank. The [cycle check](../../Audit2026/minimum_cycles.py) avoids the gap decoder. These bounds depend on finite programs and hand arguments. No end-to-end Lean certificate is claimed.
