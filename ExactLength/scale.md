# When can very unequal CDAWGs attain a product?

31 December 2026 · [Context definitions](product.md#facts-about-contexts) · [Upper bound](sharp.md) · [Examples](scale.py) · [Lean witnesses](Grid.lean) · [Audit](../Audit2026/product.md)

Let $e$ count compact suffix-automaton edges with two fresh outer markers and $s$ take the smaller of the two orientations as in [the product theorem](sharp.md). Let $p\to\infty$ and $q\ge p$ be integer parameters along any sequence.

**Theorem.** Binary documents of sizes $s(A)=\Theta(p)$ and $s(B)=\Theta(q)$ with $s(A\#B)=\Theta(pq)$ exist **if and only if** $\log q=O(p)$. The criterion is the same for $AB$. The same witnesses attain both bounds simultaneously and give the indicated orders in **both directions** for every input and output. Constants may depend on the bound for $(\log q)/p$. The statement prescribes scales, without prescribing exact edge counts. The separator is fresh and outside the binary alphabet.

For growing alphabets the restriction disappears. Thus the product bound describes which sizes can be attained together more precisely than a worst case in the sum of input sizes.

## Necessity

Write $M_T$ for the number of nonempty maximal repeats of $T$, counting boundaries as contexts, and $x=|A|$. Then

$$M_{A\#B}\le M_B+4x.$$

Indeed a repeated word cannot contain the separator. Each maximal repeat outside the local list of $B$ has a side with at most one context in $B$, including zero for an absent word. Consider first the right side. At most $x$ words fork on the right in $A$, by counting branching nodes in the trie of its $x+1$ end-marked suffixes. Otherwise both right sets must be different singletons to produce a joint fork. The words of this kind have no common right extension, so form a prefix antichain. One occurrence start per word in $A$ costs at most $x$. Interchanging sides gives the other $2x$.

Over a binary alphabet both marked output counts are at most $5+4M_B+16x$, and $2M_B\le s(B)$. Deleting the separator costs at most a factor five plus four by [the same single-edit result as above](sharp.md#choosing-the-output-direction). Thus either product lower bound forces $x=\Omega(pq)$ as $p$ grows. An accepting path in an acyclic automaton is determined by its edge subset. In the cheaper orientation there are $x+2$ distinct nonempty suffixes, so $x+2\le2^{s(A)}$. In particular

$$\log_2 q\le s(A)-\log_2 p+O(1).$$

The reasoning applies to any fixed alphabet with a change of constants.

## A long seed with few maximal repeats

Use $\phi(a)=ab,\ \phi(b)=a$. Start at $a$ and iterate $Y\mapsto\phi(Y)a$ until the first word $Z$ of length $n\ge q$. Each step takes the length to at most twice the previous length plus one and two steps at least double it. Thus $q\le n\le2q+1$.

Every maximal repeat in $\phi(Y)a$ starts and ends with $a$ since $b$ has both neighbors forced. Every $a$ starts a codeword or is the extra final delimiter. Between the two delimiters the factor decodes uniquely, giving $\phi(W)a$. For nonempty $W$, occurrences correspond exactly and the contexts on each side exchange $a,b$ and preserve the boundary. The last delimiter is essential for the right contexts. The empty decoding gives the maximal repeat $a$ itself. Hence each step adds one maximal repeat and $M_Z=O(\log q)$.

## Two auxiliary documents

Use distinct symbols $a,b,c,d,\bar a,\bar b$. Index from zero, write $S_i=Z[i:n]$ and let $T_i$ be $S_i$ reversed and tagged by the bar. Form

$$
A_0=\prod_{j=1}^p Zc^j,\qquad
B_0=S_0c^pT_0\,d\,S_1c^pT_1\,d\,\cdots\,d\,S_{n-1}c^pT_{n-1}.
$$

There is no final $d$. Call $a,b$ real letters.

**First document.** $M_{A_0}=M_Z+2p-2$. Pure real maximal repeats are exactly those of $Z$. The right boundary becomes $c$. The left boundary can become $c$ or the initial boundary, but a word occurring only at the start of $Z$ then has a fixed successor. The powers $c$ through $c^{p-1}$ qualify. A full intervening run between real letters uniquely determines a block, while a proper prefix or suffix aligned at one end of $Z$ has its context inside $Z$ forced. A full $Z$ without trailing $c$ has fixed successor $c$. Thus the remaining candidates are $c^i Zc^j$ with $i\ge0,j\ge1$. They use blocks $t\ge\max(i+1,j)$. Left and right forks require reaching $t=i+1$ and $t=j$, respectively, and also exceeding each. Exactly $i+1=j<p$ works, including $Zc$.

**Second document.** $M_{B_0}\le p+5n-3$. Here is the full accounting.

* Pure real words need right forks in $Z$ since all suffixes end against $c$. Tagged words need the dual left forks. At most $n-1$ nonempty words per side qualify by the suffix trie including its branching root. Pure $c$ powers and the letter $d$ cost at most $p+1$.
* Meeting two distinct separator runs (each $c^p$ or $d$) exposes a full intervening $S_i$ or $T_i$. Its length identifies the block and the alignment is fixed. At just one $c$ run, a partial run in a mixed word forces the exposed context. For a full run the two flanks mirror each other. Unequal lengths force the neighbor on the shorter side, including length zero. Equal positive lengths give at most $n$ choices, since the left flank is a suffix of $Z$.
* At $d$ after $T_i$, let $h$ tagged letters precede it in the word and $j$ real letters follow it. The left flank records $Z[i:i+h]$ reversed and tagged. The right records $Z[i+1:i+1+j]$. For $1\le h\le j$ the predecessor is the tag of $Z[i+h]$, determined by the right flank. For $h\ge j+2$ the successor $Z[i+1+j]$ is determined by the left flank. For $h=j+1$ the left flank determines the word and the possible successors are successors of $Z[i:i+h]$ in $Z$, with the terminal renamed $c$. This costs at most $n-1$ right forks. For $h=0,j\ge1$ use right forks of the real flank directly, another $n-1$.

## Binary coding and the product

For related delimiter codes see [Pape-Lange, §2.4 and Lemma 7.3.9](https://d-nb.info/1309143757/34). Here we also need upper control of local repeats. Encode each auxiliary letter $u$ by $E(u)=10^{k(u)}$, with $k(d,c,a,b,\bar a,\bar b)=(1,2,3,4,5,6)$ in that order. Take $A=E(A_0)1$ and $B=E(B_0)1$. There are at most six pure zero repeats. A word containing a one parses uniquely as $0^h E(W)1 0^j$ with $0\le h,j\le6$. For fixed $h,j$ each new context is determined by its original letter or boundary. For example, the predecessor is zero when the preceding run is longer than $h$ and one at equality, with the initial boundary possible at $h=0$. On the right the last displayed one starts the next code or is terminal. Thus if $W$ is nonempty it must itself be a maximal repeat for this word to qualify. Allowing the empty decoding gives

$$M_{E(U)1}\le6+49(1+M_U).$$

Consequently the two local edge counts in either direction are $O(p+\log q)$ and $O(p+q)$. For direct lower bounds use $00E(c^i)1$ in $A$, $1\le i<p$. Compare block $i$ with the last $i$ copies of $c$ in block $p$. Their left contexts are zero and one, their right contexts zero and terminal. In $B$ use $0E(S_i c^p T_i)1 0$ for $1\le i\le n-2$. Compare block $i$ surrounded by $d$ on both sides to its aligned subword in block zero surrounded by real and tagged symbols. Both binary contexts change.

Finally, for $1\le i<n$ and $1\le j<p$, take

$$0 E(S_i c^j)1 00.$$

In block $j$ of $A_0$ the payload is between real letters. In block $i$ of $B_0$ it is between $d$ and $c$. The displayed binary factor therefore has contexts $(0,0)$ and $(1,1)$, internal to the respective documents. It is a maximal repeat in either join. Parsing recovers the suffix length and the number of final $c$ symbols, so these give $(n-1)(p-1)$ distinct words. Each contributes at least two edges in either orientation. Under $\log q=O(p)$ the local counts have the required orders. Apply [the product bound](sharp.md) for the upper estimate, using the first multi-document inequality (local costs plus a pair term) for each direction and then deletion for the plain join.

## Growing alphabets

Use the [valleys and peak construction](join.md) with $p$ valleys and $q$ copies of the peak, each copy after its own distinct $c_i$. For $p,q\ge2$ the four edge counts in either direction are

$$7p,\quad3p+3q+1,\quad pq+10p+2q-1,\quad pq+10p+2q-2$$

for $A,B,A\#B,AB$. In the table of that proof replace $m$ by $p$ for numbered letters, valley indices and $z$ degrees. Replace the copy count by $q$ in the alphabet, peak degree, contexts of letter 1 and descending words. Thus the marked column totals by row are $p+q+4,p,q+3,3(p-1),2(p-1),q,(p-1)(q+1),2(p-1)$. Left degrees exchange the last two totals. In the plain join $c_1$ is unique and keeps every repeated word on its own side. It replaces the separator as successor at the end of $A$ without colliding with other contexts, so only the source loses one edge.

See [independent checks and limitations](../Audit2026/product.md) and [literature comparison](../Audit2026/product-priority.md). The construction materializes long texts for experiments. It makes no claim about merging compressed indexes in product time.
