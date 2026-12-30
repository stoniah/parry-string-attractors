# All smallest string attractors of finite Sturmian factors

30 December 2026 · [Algorithm](pairs.py) · [Lean endpoint lemmas](Edge.lean) · [Tests](check.py) · [Comparison with Walnut](walnut.py) · [Related expansion law](tight.md) · [Sharp minimum and equality](minimum.md)

A string attractor marks positions of a word so that each distinct nonempty substring has an occurrence containing a mark. [Dvořáková, Theorem 10](https://arxiv.org/pdf/2211.01660#page=6) implies that two marks suffice for every finite Sturmian factor containing both letters. [Banbara et al., §5](https://arxiv.org/pdf/2602.16152v3#page=17) ask for characterizations of all smallest attractors of other standard Sturmian words and of arbitrary prefixes of the infinite words they study.

**Theorem.** The rules below generate every smallest attractor of a finite Sturmian factor exactly once. For nonunary words they use at most 25 states per substitution level, with at most three transitions per state. One can count the answers and select any one by its index.

* For a given word of length $n$, preparation takes $O(n)$ arithmetic operations. Counts and a representation of all pairs occupy $O(\log n)$ words after preparation. Selecting a pair takes $O(\log n)$ operations.
* Given $k$ positive directive entries specifying a standard word, and **any interval** of that word, preparation and selection each take $O(k)$ operations without expanding the word. In particular a length-$n$ Fibonacci prefix takes $O(\log n)$ operations for either task.

Arithmetic here includes integer division at unit cost. Bit complexity depends on the lengths of the integers. This is a recursive characterization of the actual positions. It concerns attractors only. For a unary word every singleton is optimal. The Python pair index requires both letters, also for the selected interval. Below assume both letters occur. A minimum pair must mark one zero and one one.

```python
from Sturmian.pairs import Index, fibonacci, standard

s = Index.from_word("0100101001")
assert s.count == 6
assert [s.select(i) for i in range(6)] == [
    (3, 5), (8, 5), (3, 7), (4, 5), (9, 5), (4, 7)
]
assert fibonacci(0, 10**18).count == 14507109835375550096474112
assert standard([1]*12).count == 544
```

Intervals supplied to the program are zero-based and half-open. Output positions are one-based relative to the interval, zero mark first. Selection indices start at zero. The program assumes the stated input class. It is not a recognition algorithm.

Further results include [eleven possible partner graphs and constant-delay enumeration](partners.md), a [product formula on complete standard words](complete.md) and [sharp maximum counts](extrema.md).

## 1. Decompose at the ones

Exchange the two letters if necessary to avoid `11`. By balance, a Sturmian factor cannot contain both `00` and `11`. Write the word as

$$
W=0^a1\,0^{g_1}1\cdots 0^{g_{m-1}}1\,0^b.
$$

If all complete gaps $g_i$ are equal, or there is just one one, use Section 4. Otherwise the gaps have both lengths $d,d+1$ for some $d\ge1$ and $a,b\le d+1$. Indeed the presence of $1 0^d1$ forbids $0^{d+2}$.

Make a parent $V$ by writing a **zero for each one** of $W$ and inserting a **one for each long gap** between the corresponding zeros. Include an extra initial one if $a=d+1$, and similarly at the right if $b=d+1$. This differs from coding just the gap lengths.

To justify repeated reduction, use the standard description of Sturmian languages by characteristic words and standard sequences, for instance [Berstel, §7](https://www-igm.univ-mlv.fr/~berstel/Articles/1996SturmianDLTMagdeburg.pdf#page=10). Up to exchanging letters a finite factor occurs in a word built by the maps $\sigma_c(0)=0^c1,\ \sigma_c(1)=0$ for positive $c$. The first map is outermost. An initial zero directive, in the convention that allows one, just exchanges letters. When both gap lengths are seen the first map must be $\sigma_d$. Zeros of its input produce the ones of $W$, with an intervening input one exactly at the longer gaps. The input has no `11`. The two outside decisions are forced whenever the corresponding run has length $d+1$. Thus $V$ is a factor one level deeper. If both orientations of the alphabet are possible the original word is alternating and already a stopping case.

For an input given as a word, scan once per level. If $h$ long runs are included, the parent length is $m+h$ with $h\le m+1$ and $|W|\ge 2m-1+h$. This gives geometric decrease up to an additive constant. In a mixed step $m\ge3$ and the decrease is strict. Hence the scan lengths sum to $O(n)$ and there are $O(\log n)$ steps.

## 2. Five choices at each end

At each end choose a state from `-1, 0, 1, 2, 3`. State $-1$ forbids deletion. The other four states allow optional deletion of that one letter. A pair must work simultaneously for all allowed trims, in original coordinates. For each nonempty substring of a trim, a hit means either a mark inside a chosen occurrence or the following permitted extension of the test.

* Only at a **deleted** end may a mark immediately outside the occurrence on that side count. This can include the deleted position.
* Bit 1 of the state, of value 1, permits that neighboring mark on a zero. The bit of value 2 permits it on a one. State zero permits neither.

The initial state is $(-1,-1)$. States in this note are masks of **letter values**, so they also allow equal neighboring letters. Write $Z$ and $O$ for the indicators of permission on zero and one.

Consider a pair in $W$. Its zero lies in a longest zero run by the untrimmed test $0^{d+1}$. Map this mark to the parent one for that run. Map the marked one of $W$ to its parent zero. Retain the offset $t\in[1,d+1]$ of the marked zero in the long run from the left. This is a bijection on candidate pairs with offset.

The following table computes the new state at the left. Let $D=d+2-t$ be the distance counted from the rightmost zero of the long gap, starting at one. Thus $D$ measures how many leading zeros of a pattern before a one are needed to reach the marked zero in the preceding gap. At the right use $b$ in place of $a$ and $D=t$.

| Outer length | Current state | Parent state |
|---|---|---|
| $a=d+1$ | $-1$ | $-1$ |
| $a=d+1$ | deletion enabled | $O$ |
| $a=d$ | $-1$ | $-1$ |
| $a<d$ | $-1$ | $2[D\le a+1]$ |
| $a\le d$ | deletion enabled | $[a=d]O+2[D\le a+Z]$ |

**Reduction rule.** A marked pair passes in $W$ exactly when its projection passes in $V$ with these two new states. There is at most one threshold for $t$ at each end. Split the offset interval at both thresholds. Each piece supplies one transition with multiplicity equal to the piece length. Sum multiplicity times the corresponding parent count.

## 3. Proof of the reduction rule

### Substrings containing ones

Take an occurrence containing one or more ones. Project these to the corresponding consecutive parent zeros, preserving all intervening parent ones. For $l$ leading zeros, prepend a parent one precisely when $l=d+1$. Do the same at the right. Every copy of this code has the same internal gaps. An occurrence hit on a parent letter inside the code lifts to a hit because a specified exterior long gap is used in full.

Here is the complete left-boundary calculation. A test whose projected code begins differently from $V$ never needs a left exclusion. In applying a parent certificate we may skip deletion on that side, since every copy avoids the first position anyway. If testing necessity of a parent trim in that situation, an internal hit or a hit from the other end already suffices.

Suppose $a\le d$, so the parent begins with a zero. A test starting with this label has $0\le l\le d$. With $r=0$ or $1$ the number of deleted letters on the left of $W$, it excludes the first parent position exactly when

$$
a-r<l.
$$

This includes $a=0,r=1$ when the first one itself disappears. Every subsequent occurrence has room, even in this last case, because a separating gap is intact. Without exclusion the strongest test uses $r=l=0$. With exclusion we can take the following single strongest choice, suppressing the right side for now.

* If deletion is forbidden, an excluding test exists only when $a<d$. Take $l=a+1$.
* If deletion is enabled, delete and take $l=a$. In particular take $l=0$ when the first one disappears.

At a later copy the preceding parent letter is either zero or one. If it is zero, the preceding gap is short. The only possible hit from that parent position is the preceding child one, reachable just when $l=d$, the left end has been deleted and $O=1$. If it is one, the preceding gap is long. Its marked zero is reached when $D\le l$, or also at $D=l+1$ if deletion was used and $Z=1$. These are exactly the last three rows. The specified choices minimize **both** permissions among all excluding tests. For example, with deletion enabled and $a<d$, the undeleted choice $l=a+1$ reaches at least as far into a long gap as the deleted choice $l=a$. The endpoint inequalities are [checked in Lean](Edge.lean).

Suppose instead $a=d+1$. The parent starts with a one. A code starting there uses $l=d+1$. It can avoid the initial position by requiring deletion. In that case the immediately preceding parent letter at a later copy must be zero, and its child one immediately precedes the full run. Only $O$ matters. A code starting with zero can always use any $l\le d$ at the first child one, even after deletion.

The right side is the reflection of this calculation. The choices are independent. In particular, to derive a parent test on a substring containing a zero, use its internal gaps and at each end choose the strongest padding above, using a full gap for a boundary one in the code and zero padding for a boundary zero when no exclusion is needed. The original parent occurrence ensures the combined child test exists. Its copies project inside the required trim. A hit outside the code must be one of the permissions just computed. This proves necessity. Conversely, for any actual child query, choose the implied parent exclusions. Every resulting copy fits and the parent permissions lift because the actual paddings give at least the reach of the strongest tests. This proves sufficiency.

### Pure zeros and the parent singleton one

The only remaining nonempty parent substring is `1`, since the parent has no `11`. It corresponds to $0^{d+1}$. There is at least one complete long gap, and its zeros survive all trims. For a pure run it suffices to hit a longest one. Any shorter length can use a subinterval containing the same mark or retaining the same licensed neighbor. The full runs available in a trim are exactly the long labels remaining after removing any outside long gap whose boundary was deleted. A neighboring child one counts precisely under permission $O$, and projects to the neighboring parent zero. These are the first two rows of the table. Deleting a parent endpoint labeled zero is unnecessary for this singleton test. Such a trim cannot remove a copy and the untrimmed test on that side is stronger.

## 4. Constant-size stopping rule

Suppose all complete gaps have length $g$, setting $g=1$ by convention for one one. This rule allows any $a,b$. Work separately on each allowed trim.

Check a longest pure zero run if present. If there are surviving ones, let $x,y$ be the available leading and trailing zeros. For single-one tests $0^l1 0^r$ use just

$$
l\in\{0,x+1,g+1\},\qquad r\in\{0,y+1,g+1\}
$$

and omit nonexistent patterns. These cut points give the least paddings for each set of feasible centers. Extending around the same center only increases the hit set, since a formerly licensed neighbor is included when that side grows.

To see why these tests suffice, take a longer pattern with several ones. When $l,r\le g$ the eligible single centers form an interval of consecutive one indices, possibly omitting its first or last index. The longer pattern uses a consecutive block in that interval. Every center in the interval belongs to some block of the required size as soon as one block fits. Extend a hit at that center to such a block. When $l>g$ the block is forced to start at the first surviving one. The test with that left padding and zero right padding already has a hit there, which extends. Reflect for $r>g$. These arguments also preserve neighbor hits.

For clarity, the following implements counting and selection at this leaf without looping over the gap lengths or number of ones. Use zero-based positions and step $H=g+1$. For each test take the union of positions giving a hit, including licensed immediate neighbors. Each union consists of constantly many families

$$
[A+iH,B+iH],\qquad 0\le i<c.
$$

Indeed the two outer runs or centers can be treated separately. Interior gaps and centers have identical padding and neighbor types. An integer $z$ is in such a family exactly when

$$
A\le z\le B+(c-1)H,\qquad (z-A)\bmod H\le B-A.
$$

Partition positions by quotient and residue modulo $H$. For each lower and exclusive upper bound cut the quotient axis at its quotient and the next integer, and the residue axis at its residue. Include word boundaries and the progression of one positions. Each resulting rectangular cell has constant letter and constant answers to every test. Retain a zero cell and a one cell exactly when their answers together pass every test. Each retained product contributes the product of the cell sizes. Division and remainder select the desired member. This computation uses constantly many operations independent of $g,m,a,b$.

## 5. Direct access on standard words

Write $S=\sigma_{d_1}\cdots\sigma_{d_k}(0)$, $d_i\ge1$, or equivalently start at $S_{-1}=1,S_0=0$ and take $S_i=S_{i-1}^{d_i}S_{i-2}$. These conventions include Fibonacci words with all entries one. Store length $N$, number of ones $M$ and last letter for each suffix of the directive. Prepending $\sigma_d$ sends these to $N+d(N-M),N-M$ and the flipped last letter.

For either letter occurring $c$ times, the zero-based position of occurrence $j<c$ (counted from one) is $\lfloor jN/c\rfloor-1$. Its last occurrence is at $N-1$ or $N-2$ according to the final letter. The one-letter base case is immediate. For the induction each input zero at position $i$ and of rank $j$ gives an output one at $i+dj$. This proves the position formula for ones, including the last since the last two letters of each nontrivial standard word differ. For a prefix length $h\le N-2$ the formula gives $\lfloor(h+1)M/N\rfloor$ ones by counting the ranks with $jN<(h+1)M$. The counts $M,N$ are coprime by the update. Subtracting from $h$ gives the corresponding floor formula for zeros, which inverts to the claimed positions. The last two prefix counts use the known final letter.

Thus in a standard-word interval one can find the first and last one positions $i,j$ and ranks $f,h$ in constant time at a level. The excess $j-i-(h-f)(d+1)$ counts the complete long gaps. Stop if all gaps agree. Otherwise the corresponding parent zeros are at $i-df$ and $j-dh$. Include their neighboring ones as prescribed by the outside runs. This constructs the levels without text expansion.

For selection store at each mark the counts of both letters strictly before it in the current word. At a mixed level a parent position with preceding counts $(z,o)$ has image starting at $(d+1)z+o-\max(0,d-a)$, relative to the child. Use offset $d$ for a parent zero or $t-1$ for a parent one. The latter offset can run into the zeros of the next image. In either case exactly $z$ ones precede the target. This gives the two new counts in constant time. The leaf initializes them by periodicity. At each step select a transition by its count and then its offset by division, as in [Index.select](pairs.py). This completes the construction.

## Checks and prior work

```sh
lean -t0 -DwarningAsError=true Sturmian/Edge.lean
python3 -B Sturmian/check.py --extended
python3 -B Sturmian/walnut.py /path/to/fibfa2.txt
```

The optional comparison reads [the authors' automaton](https://github.com/hdbn/allstringattractors/blob/e15f617ce4ab9d74aea3cbd2c7ebcbcc57def8b3/automata/fibfa2.txt) and checks its SHA-256 digest. The file is not bundled. Counts agreed on 1,014 prefixes up to length $10^{60}+1$, with every selected pair tested through 200 and three selections per larger prefix. The Fibonacci-prefix relation already has this automatic description. The [CPM paper](https://doi.org/10.4230/LIPIcs.CPM.2026.33) gives complete Fibonacci word counts and positions. Our proposed extension is an explicit small-state combinatorial recursion for arbitrary directives and intervals. An [alternative using a uniform adder](../Audit2026/sturmian-priority.md) challenges novelty of the asymptotic indexing bound alone.

The extended tests check all pairs for 4,472 nonunary balanced binary words through length 19, 4,169 standard-word intervals and the first 199 nonunary Fibonacci prefixes. They compare with the known count on full Fibonacci words through directive length 300. They independently check 11,175 periodic and 32,500 gap-reduction cases, including all-long gaps. Lean verifies the local endpoint inequalities and a periodic interval lemma. The full theorem is a hand proof with executable checks. The [log](../research/log/2026-12-30.md) records the source search and its limits.
