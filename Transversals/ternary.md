# The second distinct number of attracting triples at equal content

31 December 2026 · Research draft · [Finite proof](ternary.cpp) · [Lean lemmas](Ternary.lean) · [Independent checks](../Audit2026/ternary_check.py) · [Binary case](runner.md)

Take a linear word with $m$ copies of each of three letters. Score it by the number of ways to select one position of each letter so that **every nonempty factor has at least one occurrence meeting the selection**. By the [first-place theorem](README.md), for $m\ge2$ the largest score is $m^3-m$, uniquely at $(012)^m$ up to renaming.

**Claim.** The second distinct score $T(m)$ is as follows. The last column gives one example per row. We do not classify all ties.

| Multiplicity | Second score | Witness |
| --- | --- | --- |
| $2\le m\le9$ | $2m(m-1)$ | $0^m(12)^m$ |
| $m=2h,\ h\ge5$ | $2h^2(h-1)$ | $(001122)^h$ |
| $m=2h+1,\ h\ge5$ | $2h^3+h^2-h-2$ | $(012210)^h012$ |

For $m=1$ all scores are one. In particular as $m$ grows, the best success fraction outside first place tends to $1/4$. The proof uses two severe restrictions on a triple. It must hit every distinct directed bigram, and the mark of each letter must lie in a longest run of that letter.

## Small multiplicities

In the first witness the alternating suffix admits $m^2-1$ pairs, excluding just its first and last positions together. Every crossing factor contains the unique `01`. Thus marking the last zero gives $m^2-1$ choices and each other zero forces the first one, giving $m-1$ choices each.

For the upper bound through nine use [the finite proof](ternary.cpp). Label by order of first appearance and recursively append any existing letter or the next new letter with count below $m$. Reaching length $3m$ forces equality. Discard a prefix with more than six distinct bigrams since a mark hits at most two. Skip the first-place word. For each pair of initial marks discard it if more than two bigrams remain, then try every last mark. Surviving triples have passed lengths one and two. For each longer literal factor accumulate the union of all its occurrence intervals and retain just triples intersecting it. Stop if the remaining count is strictly below the best score already seen. A position bit fits since $3m\le27$. The retained full words before skipping first place number 15, 172, 1,071, 6,026, 34,386, 206,242, 1,307,487 and 8,699,914 respectively. The program checks the maxima and presence of the witnesses.

## Large multiplicities and the graph reduction

Suppose $m\ge10$. Write $h=\lfloor m/2\rfloor$. Here $T(m)\ge m^3/5\ge2m^2$ by substitution (in the odd case $5T-m^3=2h^3-7h^2-11h-11>0$ from $h=5$). A bigram occurring just once forces a mark at one of its endpoints, giving at most $2m^2$ triples. Assume henceforth that every occurring bigram occurs at least twice and at most six distinct ones occur.

Make a bipartite graph with one outgoing row and one incoming column per symbol. The edge $xy$ has weight the frequency of $xy$. Every vertex has total weight $m$ or $m-1$. A degree-one vertex forces its neighbor to have degree one since another edge weighs at least two. Remove all such isolated edges. The remainder has minimum degree two, so is empty, a complete two-by-two graph or a six-cycle. In the empty case each letter always has the same successor where defined. Its permutation must be a three-cycle to visit all three letters, giving first place.

## Six-cycle

Color its edges alternately red and blue. Every successful triple uses three interior positions, accounting for all six edges exactly once. Its three outgoing edges occupy distinct rows. They also occupy distinct columns since the other three edges are incoming to the three different marked letters. Thus the outgoing edges form a perfect matching of a single color. All marks switch the bigram color in the same direction.

For either switch direction, multiply its counts of available centers on the three letters. The sum of the two products bounds the score. The two totals of centers differ by at most one since switches alternate, and their sum is at most $3m-2$. For a fixed total, moving a unit from the largest to the smallest count until balanced maximizes the product. For even $m$ each total is at most $3h-1$, giving $2h^2(h-1)$. For odd $m$ a single nonswitch makes both totals at most $3h$, giving at most $2h^3<T(m)$.

With odd $m$ and every position switching, the bigram sequence alternates between two successor permutations. Following two edges at a time gives a permutation orbit visiting all three starting letters of the first color, hence of length three. The word has period six, with each letter twice per period. Its last three letters repeat its first three and must be distinct. Normalize the start to `012`. Of the six permutations for the next three, only `210` gives six distinct cyclic edges with the even and odd starts each forming a matching. Indeed `012`, `120` and `201` repeat an edge, while `021` and `102` repeat a source at even starts.

## Exact scores of the six-cycle witnesses

Their six cyclic bigrams are distinct. A triple hits all six precisely when its positions are interior and represent the three residues of one parity modulo six. Indeed the three pairs of adjacent edge phases must tile a cycle. The table gives the coordinates for letters $0,1,2$ starting from zero. Each index independently ranges from $0$ to $h-1$ unless replaced in the fourth column.

| Row | Word | Marks | Replaced ranges | Exclude |
| --- | --- | --- | --- | --- |
| even A | $(001122)^h$ | $(6i,6j+2,6k+4)$ | $1\le i<h$ | none |
| even B | same | $(6i+1,6j+3,6k+5)$ | $0\le k<h-1$ | none |
| odd A | $(012210)^h012$ | $(6i+5,6j+1,6k+3)$ | $0\le j\le h$ | $i=h-1,\ k=0,\ j\in\{0,h\}$ |
| odd B | same | $(6i,6j+4,6k+2)$ | $1\le i\le h$ | $i=h,\ k=0$ |

In the odd rows `00122` occurs exactly at $5+6q$ for $0\le q\le h-2$. The exclusions miss it. This subtracts $2+h$ from $(h+1)h^2+h^3$.

Here is why nothing else is lost. For length $L\ge2$ take any feasible start reduced modulo six to $s\in[0,5]$. All starts $s+6q$ that fit give the same factor. Write $n$ for the word length and $t=(n-s-L)\bmod 6$. For $2\le L\le5$, every interior position of residue $s+d$ modulo six lies in such a copy if

$$
\max(0,t+L-7)\le d\le\min(L-1,6-s).
$$

Indeed the preceding unavailable copy has offset position $s-6+d\le0$, and the next unavailable one has offset position $n-t-L+6+d\ge n-1$. These bounds allow two consecutive offsets if $s+t+L\le12$. This sum is congruent to $n$ modulo six and at most 15, leaving only $s=t=L=5$ in the odd case, already handled. For $L\ge6$ the union contains $[5,n-6]$ since consecutive copies touch or overlap. In the even case this contains every interior position of residues zero and five. In the odd case it contains every copy of `00122`. Single letters are automatic.

[Ternary.lean](Ternary.lean) independently checks this sufficiency by arithmetic. For all feasible $s,L$, one listed mark $p$ satisfies $s\le p<s+6\lfloor(n-L-s)/6\rfloor+L$ and $(p-s)\bmod6<L$. The lemma `lift` uses the smaller of $\lfloor(p-s)/6\rfloor$ and the last available copy index. Translating phases to letters, necessity, counting, finite search and the global upper bound are informal.


## The two-by-two component

The isolated edge cannot be a loop since its symbol would have no neighbor of another type. Rename it `01`. The remaining bigrams are `10`, `12`, `20` and `22`. Put $A=01$. The word consists of $A$ and $2$ blocks, except possibly an initial one and a terminal zero. Both half blocks must occur together by equal counts. Call this the clipped case. Reversing and exchanging zero and one preserves this model.

Let $b,c,d$ count `12`, `20`, `10` respectively. With $t$ runs of twos,

$$
b=t-[\text{first is }2],\qquad c=t-[\text{last is }2],\qquad
d+b=m-[\text{last is }1],\quad d+c=m-[\text{first is }0].
$$

Let $g\ge2$ be the longest run of twos, $u$ the number of such runs. Write $u_S,u_E$ for how many have a preceding one or following zero respectively. The selected two must lie in one of these longest runs. Only four incidences are available for the four component edges, namely the outgoing edge of one, the incoming edge of zero and both edges at two. Thus only these types remain.

| Type | Selected two | Selected one | Selected zero | Upper bound |
| --- | --- | --- | --- | --- |
| S | start preceded by one | source of `10` | target of `20` | $u_S d c$ |
| E | end followed by zero | source of `12` | target of `10` | $u_E b d$ |

We may overcount, including choices that miss `01`. Their total is at most $ud(b+c)\le um^2/2$ by $d(m-d)\le m^2/4$. For $g\ge3$ this gives $m^3/6<T(m)$.

Suppose $g=2$. If an internal single two occurs, `120` must be hit. A selected two in a double cannot do it. In S only the zero just after a single two can help, and in E only the one just before it. With $s=m-2u$ single twos, $d\le m-t+1=u+1$, this gives at most

$$
2usd\le2u^2(m-2u)+2u(m-2u)\le 2m^3/27+m^2/4 < T(m).
$$

For the cubic use AM–GM on $u,u,m-2u$. Hence all runs of twos are double except possibly at the ends.

### Even multiplicity

The following full-block cases follow by substitution. The first and last entries name complete endpoint blocks. Reflection exchanges the two ends.

| Ends | $d$ | $(b,c)$ | $(u_S,u_E)$ | Total bound |
| --- | --- | --- | --- | --- |
| $A,A$ | $h-1$ | $(h,h)$ | $(h,h)$ | $2h^2(h-1)$ |
| $A,22$ | $h$ | $(h,h-1)$ | $(h,h-1)$ | $2h^2(h-1)$ |
| $22,22$ | $h+1$ | $(h-1,h-1)$ | $(h-1,h-1)$ | $2(h+1)(h-1)^2$ |
| $2,2$ singletons | $h$ | $(h,h)$ | $(h-1,h-1)$ | $2h^2(h-1)$ |

In the clipped case both types start with $h^3$ candidates each. Write the word as

$$
1 A^{a_0}22 A^{a_1}22\cdots22 A^{a_h}0,\qquad
\sum a_i=2h-1,\qquad a_i\ge1\quad(0<i<h).
$$

Let $z$ count interior groups with $a_i=1$. Suppose $z>0$. Each `2012` passes through such a group. In S it can only be hit by the zero in the group or the two just after it. Thus at least $h(h-z)^2$ choices fail. Reflection gives the same loss in E. Also, if `1012` occurs, in S only its first one or final two can help. The group ending just before that two cannot be a singleton interior group. There are at most $h-z$ options for each of those two marks, hence at least $hz^2$ choices fail. In E use the reflected `2010`. If both flank tests exist, take the **larger** loss per type, since failures may overlap. The total loss is at least $2h\max(z,h-z)^2>2h^2$. If `1012` is absent, $a_0=0$ and all interior groups are singletons, so $a_h=h$. Then `2010` exists and E alone loses $h(h-1)^2>2h^2$. The other absence follows by reflection.

For $z=0$, the $h-1$ interior groups consume at least $2h-2$ blocks. Either one group has three and both ends are empty, or one end has one and the other is empty. In the first case `1010` occurs just once. In S only the one can hit it, in E only the zero, giving at most $4h^2$ choices in total. In the second case the word is $(122010)^h$ up to reflection. In S, `101` excludes the one on the final `10`, and `012` excludes the first run of twos. Indeed only the marked one can hit the former and only the two can hit the latter. This leaves at most $h(h-1)^2$ choices. In E the initial one and terminal zero together miss `01` for all $h$ choices of two. The resulting sum is at most $T(m)$.

### Odd multiplicity

There is exactly one singleton endpoint two and no clipping. Up to reflection there are two cases.

1. **Starts with $A$, ends in a singleton two.** Write $A^{a_0}22 A^{a_1}\cdots22 A^{a_h}2$, all exponents positive, sum $2h+1$. Here $d=c=u_S=u_E=h$, $b=h+1$, giving $2h^3+h^2$ candidates. Let $z$ count the singleton groups among $a_1,\ldots,a_h$. For $0<z<h$, `2012` eliminates at least $h(h-z)^2$ in S and $h(h-z)(h+1-z)$ in E, since in E only the preceding two or the one within the group can help. This exceeds $h+2$ together. If $z=h$, only the initial group, of length $h+1$, permits `1012`. In S only its first one or final two helps, losing at least $h(h-1)^2$.

   If $z=0$ the word is $(012201)^h012$. The factor `10122` occurs at $5+6q$ for $0\le q\le h-2$. In S the coordinates are $(6i+4,6j+5,6k+2)$ for $0\le i,j,k<h$. All $h$ choices with $j=h-1,k=0$ miss it. In E they are $(6i,6j+1,6k+3)$ with $1\le i\le h,\ 0\le j\le h,\ 0\le k<h$. The two choices $i=h,k=0,j\in\{0,h\}$ miss it. This supplies the required $h+2$ losses.

2. **Starts with a singleton two, ends in a double two.** The $h$ intervening nonempty groups of $A$ contain $2h+1$ blocks. Here $d=h+1,\ b=c=u_S=h,\ u_E=h-1$. There are $2h^3+h^2-h$ candidates. If $z>0$ groups are singletons, $z<h$ and `2012` removes at least $(h+1)(h-z)^2>2$ in S. Otherwise exactly one group has length three. Again `1010` occurs once, leaving at most two choices of one in S and two of zero in E, hence at most $4h^2$ candidates.

This proves the upper bound in the last graph case.

## Reproduction and scope

```sh
c++ -O3 -std=c++17 Transversals/ternary.cpp -o /tmp/ternary-count
/tmp/ternary-count
python3 -B Audit2026/ternary_check.py
lean -t0 -DwarningAsError=true Transversals/Ternary.lean
```

See the [audit](../Audit2026/universal.md) for adversarial checks, the [literature comparison](../Audit2026/uni-priority.md) and open questions. This ranks counts at prescribed content. The second score among all ternary words of a given length remains a different question.
