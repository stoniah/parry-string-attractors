# Counting maximizing words up to names and reversal

31 December 2026 · [Classification](README.md) · [Counts](maximizers.py) · [Independent check](../Audit2026/max_oracle.py) · [Formal bridge test](Bridge.lean)

Fix $n\ge k\ge1$. Count length-$n$ words on **exactly** $k$ distinct letters that maximize the number of size-$k$ string attractors. Identify words that differ by bijective renaming. Let $C$ be the resulting number of classes and $F$ the number of these classes fixed by reversal. Allowing reversal as well gives $(C+F)/2$ classes. On a fixed labeled alphabet the number of words before either identification is $k! C$.

## The short range

For $k\le n<2k$ write $r=n-k$ and $g=2k-n+1$. Then

$$
C=[x^r]C_g(x),\qquad F=[x^r]\,(1+x)^{g\bmod 2}B_{\lfloor g/2\rfloor}(x)
$$

where $C_0=B_0=1$, $C_1=1+x$, $B_1=1+x^2+x/(1-x)$, and for indices at least two

$$
C_g=(1+x)C_{g-1}+(g-1)\frac{x}{1-x}C_{g-2},\qquad
B_h=B_1 B_{h-1}+2(h-1)\frac{x^2}{1-x^2}B_{h-2}.
$$

**Gap description.** The product bound is attained in this range. Thus each letter occurs once or twice and every choice of one mark per letter works. Separate the word at its $2k-n$ singleton letters. A doubled run `aa` must occupy a whole gap. An adjacent distinct doubled letter would give an ordered transition occurring only once. Choosing the two unused endpoints would miss it. Every other transition between doubles therefore occurs twice and uses both copies of each endpoint.

Consequently on the remaining letters every vertex has at most one incoming and one outgoing neighbor. A cycle is impossible by taking its rightmost occurrence. Each path, including an isolated vertex, fills two identical whole gaps. The ends cannot abut further doubled letters. Conversely this description suffices. A factor containing a singleton is hit there. A factor in a doubled run is covered by the mark of that letter, choosing an appropriate occurrence. A factor in a path uses the copy containing the mark of any of its letters.

There is a bijection up to renaming with matchings of the $g$ **ordered** gaps. Unmatched gaps are empty or single double runs. An edge carries the positive length of a shared list of distinct letters. Different components have disjoint alphabets. Assign names in order of first appearance to recover the canonical representative. The exponent of $x$ counts doubled letters. Considering the first gap now gives $C_g$.

**Reflection.** Reversing both copies of a list preserves their equality pattern even when the list is not a palindrome. A fixed gap at the center cannot have a distinct mate. The other $h$ mirror pairs have the following options for the first pair.

* Both empty, both double runs, or joined to each other with a list of any positive length. These give $B_1$.
* Paired to one of the $h-1$ remaining mirror pairs in either of two ways. Both edges have the same length, giving $2(h-1)x^2/(1-x^2)$.

This proves the second recurrence. The underlying unweighted case is classical, see [Barnabei, Bonetti and Silimbani, §3, Prop. 2 and Thm 3, pp. 99–100](https://dmtcs.episciences.org/articles/469/download#page=5). For example $n=8,k=6$ gives 65 classes, 9 fixed and 37 up to reversal. At $n=7,k=5$ dropping the orientation factor gives six fixed classes instead of seven.

The [algorithm](maximizers.py) retains two truncated rows, taking $O(g(r+1))$ arithmetic operations and $O(r+1)$ integers. Multiplication by $x/(1-x)$ uses strict prefix sums. For $x^2/(1-x^2)$ use two such sums separated by parity. Counts may need many bits.

## Long range and independent proof of the classification

For $n>2k$ and for unary words, $C=F=1$. At $n=2k$ the pairs $(C,F)$ are $(4,2),(5,1),(3,1)$ for $k=2,3,4$ respectively and $(1,1)$ thereafter. Here is a separate derivation of the [existing classification](README.md) using only transition tests and the periodic construction. It does not address the stronger stability estimates.

Write $n=km+r$, $0\le r<k$, $m,k\ge2$ and $P=m^{k-r}(m+1)^r$. A periodic prefix $(AD)^m A$ with $AD$ a permutation and $|A|=r$ attains $P(1-\delta)$, where $\delta=0$ if $r=k-1$ and otherwise $\delta=(2/(m+1))^r/m^2$.

Indeed a transversal works exactly when it hits the bridge $\operatorname{last}(D)A\operatorname{first}(D)$ somewhere. A factor touching one $D$ translates to any copy of that block, since each has both $A$ flanks. One touching none translates within the $A$ blocks. A factor touching $t\ge2$ copies of $D$ translates to any $t$ consecutive copies, and some such window contains the hit bridge. When $|D|=1$ the bridges cover every copy of its letter. Otherwise missing them forces the last-letter mark into the final $D$ and the first-letter mark into the initial $D$. Each $A$ letter can choose only either outside copy. This loses $2^r m^{k-r-2}$ choices.

[Lean 4.19](Bridge.lean) checks the full equivalence for arbitrary sets of marks on the periodic prefix. Position $p$ has letter $p\bmod k$. Only positions in $[0,n)$ count. The bridge condition is imposed for $k+(n\bmod k)<n$. The formal proof aligns a copy to a mark and moves an overlong placement back by periods. It uses no hypothesis on mark cardinality. The count and comparisons below remain informal.

For frequencies $p_x$, a present distinct transition $xy$ with multiplicity $c$ excludes the fraction $(1-c/p_x)(1-c/p_y)$ of all transversals. A present loop $xx$ excludes the fraction of $x$ positions in singleton runs. Use each loss **separately**. An all-success word thus saturates each distinct transition at $\min(p_x,p_y)$ and cannot mix a loop with a singleton run of that letter.

**Balanced frequencies.** Suppose all counts are $m$ or $m+1$. For $r>0$ every present distinct transition must occur at least $m$ times to compete, since a smaller count costs at least $1/m^2>\delta$. The walk on consecutive runs has at most one incoming and one outgoing neighbor per letter since $m+1<2m$. It repeats an arc so must follow a cycle containing every letter. Each letter has at least $m$ runs. Any loop then leaves a singleton run, losing at least $1/(m+1)>\delta$. This forces a permutation prefix.

For $r=0$ every distinct transition has multiplicity $m$ or $m-1$. Each deficient transition alone uses the whole loss budget by fixing two marks to the unused positions. Two different unordered letter pairs fix different coordinate sets. For reverse transitions to exclude the same choices they must omit the same two positions. Each remaining position of either letter would then have its successor among the remaining positions, impossible at the rightmost one. Hence there is at most one deficient arc. Branching would consume at least $2m-1>m$ positions. A path has only unit arc counts, forcing $m=k=2$ and `0011`. A cycle needs at least $km-1$ transitions and leaves no loops.

**Unequalized frequencies.** Balancing two counts differing by at least two strictly increases their product. In the last move the resulting pair is $(m,m)$, $(m+1,m+1)$ or $(m,m+1)$. The previous product's relative deficit from $P$ is respectively $1/m^2,1/(m+1)^2,2/(m(m+1))$. All are at least $\delta$ since the middle case needs $r\ge2$. A tie requires a single move, all transversals successful and one of the following situations.

* $m=r=2$ and $\delta>0$. One high letter has count four, all others two. Every distinct arc is used twice. A low letter at the start has room for no incoming arc, hence has only the initial run, whose one exit contradicts saturation. Reflect for the end. The high letter thus occupies both ends. Its exits are positive, even and at most three, hence two. Its three runs have lengths $2,1,1$ in some order, impossible.
* $r=0,m\ge3$. There is one low and one high letter of counts $m-1,m+1$. Two outgoing or incoming arcs need at least $2m-1>m+1$ occurrences. Again the walk cycles. At least $m-1$ runs per letter force any loop to require $2(m-1)$ copies. Only the high letter at $m=3$ could do this, in exactly two runs. Its predecessor and successor must both be the unique low by saturation. This two-letter cycle requires four transitions from just four runs. Without loops a permutation prefix cannot realize the unequal counts.
* $r=0,m=2$. There is a high letter $H$ of count three, a singleton and otherwise doubles. Removing the singleton leaves two separate segments. Any loop forces all copies of that letter into one run occupying its entire segment, since an incident distinct transition there would have multiplicity one. If $HHH$ fills one segment, the other is empty or a single double run. Otherwise that other segment would have positive even length and an odd number of transitions each of whose types occurs twice. If $H$ has no loop, discard any double-run segments. The remaining length is odd and all transition counts even, so there is just one nonempty remaining segment. Its walk cannot branch and repeats an arc, hence cycles. Only $H$ can occur at either end by parity. With $j$ remaining letters this is a permutation prefix of length $2j+1$. The bridge test allows full success only for $j=2$. All factors containing the singleton are already covered and the segments have disjoint alphabets. This also proves sufficiency.

Thus besides periodic prefixes the possibilities up to reversal and renaming are `0011` and `0001` for $k=2$, `000122` and `010102` for $k=3$, and `01010233` for $k=4$. Only `0011` among these is fixed up to renaming. This gives the claimed counts. The least length from which uniqueness persists forever is $2k+1$ for $2\le k\le4$ and $2k-1$ for $k\ge5$. At $2k-1$ the two gaps must be paired for $k\ge5$, while at $2k-2$ there are three choices of which two gaps carry the repeated list.

See [the audit](../Audit2026/sturmian.md) for reproduction and priority limits.
