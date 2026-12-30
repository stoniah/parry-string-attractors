# Compressed EBF membership at every polynomial alphabet scale

31 December 2026 · [Balanced reduction](ebf_ov.md) · [Tagged batches](rectangular.py) · [Graph builder](ebf_ov.py) · [Lean](Tagged.lean) · [Audit](../Audit2026/separate.md)

## Result

An extended bispecial factor (EBF) is a present word $aXb$ whose middle has at least two real predecessors and at least two real successors in the document. Boundaries do not count. Ask whether **some** word is an EBF in the first document and in none of the other documents. The negatives may contain the word. Either allow all lengths or supply a list of $q$ permitted lengths.

Use the [two-list logarithmic-dimensional OV conjecture](ebf_ov.md#consequences-and-limits) on a logarithmic-word RAM. As in that reduction the algorithm receives the actual forward compact suffix automata (CDAWGs), with edge initials and lengths. Use either separate doubly padded graphs with local alphabet maps, or one graph for a joined string with distinct separators and two markers. Let $E$ be the sum of input edge counts, $N$ total padded length and $\sigma$ the number of real symbols.

**Conditional theorem.** For every fixed rational $0<\rho\le1$ and every $\epsilon>0$, no uniform deterministic algorithm decides this question in worst-case $O(E^{1+\rho-\epsilon})$ time, even on families satisfying

$$
\sigma=\Theta(E^\rho),\qquad N=\Theta(E^{1+\rho}),\qquad
\text{one positive and }O(\log E)\text{ negatives}.
$$

In the selected version $q=\Theta(E^\rho)$ consecutive lengths suffice. For all lengths the conclusion also excludes a bound with additive output size for reporting. It excludes preprocessing with that time bound followed by $O(E^{1-\delta})$ exact-length decisions for any fixed $\delta>0$.

Thus even on families where the alphabet is a small positive power of graph size, the power of $E$ in the [selected-length upper bound](prescribed.md#arbitrary-negatives-for-a-preselected-set-of-ebf-lengths) has a matching deterministic barrier. The upper construction uses expected dictionary costs. There is no randomized lower bound here. Constant alphabets and one fixed length lie outside this result.

## Prefix expansion with lengths chosen separately at each occurrence

First strengthen the [graph construction](ebf_ov.md#actually-supply-the-compressed-inputs). Take distinct spine letters $b_1,\ldots,b_w$ and their prefixes $X_j=b_1\cdots b_j$, including $X_0$ empty. Each of $s$ tokens $(c_i,k_i)$ spells $c_i X_{k_i}$ with $0\le k_i\le w$. Markers $c_i$ are disjoint from the spine. Require unique outer markers of length zero and at least one full block. **Equal markers may have different lengths.**

With ranked integer markers, deterministic $O(s+w)$ time and words suffice to produce the graph. Use words able to address $(s+w+1)^2$ positions. The following argument explains both the construction and the implementation in [ebf_ov.py](ebf_ov.py).

1. Order markers above all spine symbols. Sort suffixes of the token sequence with token keys $(c_i,-k_i)$. A longer prefix at equal marker goes first, since at the first difference it has a spine letter and the shorter one has the next marker. A unique final token rules out one token suffix being a proper prefix of another. Rank tokens by two stable counting passes. Use a linear integer suffix array, adjacent token LCPs and range minima, as in the [local suffix tree construction](explicit.md).
2. If two token suffixes share $r$ tokens, sum their $r$ expansion lengths by prefix sums. When the first differing tokens have equal marker, add **one plus the smaller prefix length**. This gives their exact expanded LCP even when the branch is inside a block. Build a compact trie for all marker-starting suffixes, and a trie for each $k>0$ on the marker-starting tails immediately after length-$k$ blocks. Filter the one sorted order into these groups. Each suffix belongs to at most one extra group. Use adjacent LCPs in each order and the rightmost-path stack, with expanded depths. A child representative and its parent depth specify the expanded position of an edge initial, and the depth difference is its length.
3. At spine state $k$ attach the outgoing edges of group $k$ and, for $k<w$, the step $b_{k+1}$ to the next state. Add an edge on $b_j$ from the global root to each state $j$. These choices give precisely all suffixes starting at a spine letter. The exits and the spine step have distinct initials. Share leaves and suppress unary states, processing the spine backwards. All edge-initial queries can be answered together by sorting expanded positions and merging with token offsets. Two radix digits in base $s+w+1$ suffice. At offset zero return the marker, at offset $j>0$ return $b_j$.
4. Compute the number of continuations and shortest continuation length bottom-up. These two integers identify a right language exactly. Two equal shortest lengths give a common suffix of the one expanded word. The reaching labels thus end in the same position, so are suffix-comparable and their languages nested. Equal counts imply equality, as in [Prescribed.merge](Prescribed.lean). This applies to every spine node as well as trie nodes because every path reaching a node admits precisely its outgoing tails. Unary suppression preserves these languages at every remaining state.
5. Both integers are at most the expanded length. Radix-sort states by the two integers, merging each equal class and keeping one representative's edges. After unary suppression continuation counts strictly decrease along edges, so descending count is already topological. This removes the balanced dictionary from the earlier proof. The total pre-merge size is linear by the trie leaf counts and the $w$ spine states.

The implementation directly ranks marker IDs below $(s+w+1)^2$ and has a comparison-sort fallback for larger IDs. The linear result assumes ranked integers and constant-time word operations. The constructions below can use these ranks. For separate graphs a final pass can also translate the relevant tokens to local dense alphabets by bucketing all document-letter pairs together.

## Tagged batches for $0<\rho<1$

Let the two lists have $n$ vectors each and $D=O(\log n)$ coordinates. Put

$$M=n(D+1),\qquad m=\lceil M^\rho\rceil,\qquad
g=\lceil n/m\rceil,\qquad G=\lceil M/m\rceil.$$

Take sufficiently large $n$ so that $2\le m\le n$. Split the second list into batches of $m$ columns, padding the last by repetitions. Pad the first list by repetitions to $gm$ rows. Number rows by $(i,t)$, $1\le i\le m$, $0\le t<g$. Write $H_t$ for the base-$m$ digits of $t$ in exactly $L=\max(1,\lceil\log_m G\rceil)$ positions, with disjoint alphabets by position. This length is bounded in terms of $\rho$ only. Use $W=X_{m+1}$. All row letters $a_i$, their fresh counterparts $a'_i$, and $z,y,u,h,f_0,\ldots,f_D$ are distinct and outside the spine and tags.

For a row set $I$ and column set $J$ take the following blocks in group order and then increasing index order.

$$
R(I)=\prod_{(i,t)\in I}a_i H_t W,\quad
Z=\prod_{t<g} z H_t W y H_t W,\quad
S(J)=\prod_{t<g}\prod_{j\in J}u H_t X_j.
$$

Put $D_k(I,J)=R(I)Z h S(J) f_k$. Use these documents.

* The positive $P=D_0(\text{all},\text{all})$.
* A negative prefix of $P$ through $h$ inclusive, and a second negative obtained from all of $P$ by the injective renaming $a_i\mapsto a'_i$.
* For each coordinate $k$, a negative $D_k(I_k,J_k)$ selecting the rows and columns having a one at $k$.
* One additional negative without row letters, $Z h S(\text{all})f_0$, using **all $G$ groups** in both products. This last document fixes the scale of $E$.

**Exact answers.** The two guards leave exactly the candidates $a_i H_t X_{j+1}$ for $1\le j\le m$ before applying coordinate tests.

Indeed, the renamed copy preserves every EBF containing no row letter. A bispecial middle cannot contain the unique $h$. If it contains a row letter, $z$ or $y$, all occurrences with their contexts lie in the prefix through $h$. The same holds for a middle ending with $b_{m+1}$ since no short block reaches it. This deals with a row letter at the right endpoint and a nonempty middle. All adjacent pairs involving a row letter qualify in the multiletter prefix as well.

It remains to consider a left endpoint $a_i$. A surviving middle must be a prefix of $H_t W$, since crossing the next block would include another row letter or $z$. For a nonempty prefix of the tag, every possible successor in a short block is reproduced among the full $Z$ blocks, which also supply two predecessors. Digit positions force alignment. The prefix guard therefore catches this case whenever it qualifies. A full $H_tW$ was already excluded. This leaves $H_t X_j$ with $1\le j\le m$. The row forces successor $b_{j+1}$, the $z$ block supplies another predecessor, and the short block of length $j$ has successor $u$ or $f_0$. The prefix guard lacks the latter fork and the renamed guard lacks $a_i$.

In coordinate $k$ the word occurs exactly for $(i,t)\in I_k$, an alternative predecessor is always supplied by $Z$, and the right fork exists exactly for $j\in J_k$. Shorter blocks cannot match, longer ones give the spine successor, and only the block ending at $j$ changes it. [Tagged.veto](Tagged.lean) proves this occurrence-to-fork criterion on lists with explicit marker and continuation hypotheses. The final row-free negative has no candidate. Thus the exact answers correspond to orthogonal pairs. Every index is recoverable from the word. The lengths are the $m$ consecutive integers from $L+3$ through $L+m+2$.

**Size.** Encode each digit as a marker. Only the last digit of each tag carries a nonzero spine length. Other markers and separators have zero length. Ordinary documents use $O_\rho(n)$ tokens each, the additional negative uses $O_\rho(M)$, and local spine widths sum to $O(M)$. Thus either graph input takes $O_\rho(M)$ edges and construction time. The additional negative supplies $Gm$ distinct maximal repeats $H_t X_j$, witnessed by $z,y$ and the two right continuations. All persist jointly, so $E\ge Gm\ge M$. The additional short blocks alone contain $Gm(m+1)/2$ spine symbols. Hence $E=\Theta(M)$, $N=\Theta(Mm)$ and $\sigma=\Theta(m)$.

## Endpoint $\rho=1$

Here one batch suffices. Use $n$ rows and $M$ columns with no tags. Take width $M+1$, full row blocks $a_iW$, the two full blocks $zW yW$, then $h$, short blocks $uX_j$ for $1\le j\le M$ and a final $f$. Use the same prefix and renaming guards. The preceding proof applies with the tag case omitted. The spine letters are distinct, so $X_j$ starts only at the first spine position. Add a negative with all rows and exactly the surplus columns $n+1,\ldots,M$ at full width. It vetoes precisely those candidate columns.

Each ordinary coordinate document uses only the first $n+1$ spine letters as its local full width, with selected rows and selected columns from $1,\ldots,n$. For $j\le n$ the forced successor and the right fork test are unchanged. Separately use local widths with maps, jointly treat the shorter full blocks as prefixes of the longer spine. The total number of tokens plus local widths is $O(M+nD)$. Root size gives $E=\Theta(M)$, and the short blocks give $N=\Theta(M^2)$. There are $M$ selected consecutive lengths, all realized before the additional veto.

## Time consequence

For $0<\rho<1$, summed over $\lceil n/m\rceil$ batches, construction costs $O_\rho(nM^{1-\rho})$ and hypothetical decisions cost $O_\rho(nM^{1-\epsilon})$. Both are truly subquadratic in $n$ after absorbing logarithms. For $\rho=1$ the corresponding costs are $O(M)$ and $O(M^{2-\epsilon})$. The bounds may always use a smaller fixed saving. This contradicts the stated OV conjecture. For reporting, run up to the uniform zero-output budget. An output or a timeout certifies nonemptiness. For indexing query the $m$ effective lengths per batch, or the first $n$ at the endpoint. The total query cost is $O(nE^{1-\delta})$ using the common size scale.

For rational $\rho\le\tau\le1$ one may separately increase **either** selected length count or alphabet size to $\Theta(E^\tau)$, keeping the smaller parameter at $\Theta(E^\rho)$. Extend the selected interval, as $|P|\ge nm$ eventually exceeds $M$ in the tagged case. Alternatively add a row-free negative of $\lceil M^\tau\rceil$ fresh letters, attaching one full spine to the first. Neither changes candidate survival or the asymptotic graph size. Only the smaller exponent enters the lower bound. The larger parameter in this variant can include inactive entries.

The [tests](rectangular_check.py) build the tagged inputs and compare three indexes. [Independent tests](../Audit2026/rect_oracle.py) check the unpadded construction and [a second oracle](../Audit2026/sep_radix.py) checks the untagged endpoint. Priority and limitations are discussed in the [audit](../Audit2026/separate.md).
