# Counting runs after a substitution

31 December 2026 · [Encoding and traces](probe_windows.py) · [Independent test](../../Audit2026/probe_check.py) · [Lean](../../Audit2026/Probe.lean)

**Research draft.** In the fixed-length binary substitution model of [the switch construction](switch.md), suppose one update costs $O(n^u)$ and one query costs $O(n^q)$ for constant nonnegative exponents. Allow polynomial preprocessing. Use the same word RAM as for OMv. Bounds can include polylogarithmic factors. For deterministic exact structures allow amortization over every mixed sequence, with a polynomial additive term per instance. For randomized structures assume worst-case time and marginal error at most $1/3$ per answer on every fixed sequence. The following proposed necessary conditions assume [OMv](https://arxiv.org/pdf/1511.06773#page=3).

| One supported query | Necessary condition |
| --- | --- |
| Exact number of linear runs in the BBWT of the entire word | $u\ge 1/3$ **or** $u+q\ge1$ |
| Same for a prescribed family of equal-width text windows, or nested suffixes, with only the designated column sites editable | $u+2q\ge1$ on the hard families below |
| LF, inverse LF, stable source to slot or slot to source on the whole word | $u+2q\ge1$ |

For instance, with polylogarithmic substitutions, **even the scalar whole-output run count admits no truly sublinear query** under OMv. Scanning the input and computing BBWT from scratch takes near-linear time. One can sort all cyclic readings by doubling within each factor through length at least $2n$, sufficient by Fine–Wilf. This matches the exponent at this endpoint. The question for faster queries with more expensive updates remains open.

An index for arbitrary windows with unrestricted substitution sites inherits both run bounds. One fixed proper interval already inherits the first by padding the exterior. The second uses several intervals and can constrain updates with $u\ge1/3$. Every interval is transformed as a word in its own right. Counting runs in a subarray of the global transform is a different query.

## 1. Simultaneous probes

Use [Sections 2–4](switch.md#2-a-switch-for-each-column) with $A$ of size $k\times h$, vector $v$, basic text $B(v)$, markers $P_i$, spare versions $P'_i$ and final guard $G$. Set $d_i=\sum_j A_{ij}v_j$. Choose **any** subset $S$ of rows. In the prefix of decreasing pairs $P'_iP'_i$ change the second copy to $P_i$ exactly for $i\in S$. Each change is one bit. Let $r(S)$ count runs in the resulting BBWT. Then

$$
r(S)-r(\varnothing)=2\sum_{i\in S}[d_i>0].
$$

Here is the point requiring proof beyond the one-row identity. Change one previously inactive row $i$ with an arbitrary subset of other rows already active. The displayed nonincreasing factorization persists. Removing the second spare copy preserves runs since the first still supplies every key with the same label. The remaining probes have no cyclic occurrence of $P=P_i$. Each has just one cyclic occurrence of `00011`, at its own start, and differs from $P$ within the common marker length. A marker never spans *different* cycles.

Insert the row of key $P^\omega$. The old interval of keys beginning in $P$ comprises the two guard occurrences followed by the basic marker rows. After the second guard occurrence come at least four zeros, including at the cyclic seam. Thus the second occurrence is smaller than the first, which is below $P^\omega$. The first emits 0. Every basic occurrence continues with 1, so lies above the new key. The first basic label is 0 precisely for $d_i>0$. Inserting 1 between the two neighbors therefore adds exactly $2[d_i>0]$ runs.

For any other rotation the inserted key is $UP^\omega$ for a nonempty proper suffix $U$ of $P$. The start at the corresponding offset of the first guard copy shares $UP$, exits below the new key and has the same label. Every intervening old key must share $UP$. A basic occurrence following $U$ continues too high, the first guard copy has predecessor 0 whereas $U$ ends in 1, and the second guard copy gives exactly the witness. Previously inserted rotations of this same cycle cause no interference either. In the periodic cycle an occurrence of $P$ must start at phase zero. For a fixed $|U|$ only this very rotation can match $UP$. Thus the left witness remains adjacent, so every such insertion preserves runs. Summing proves the identity.

This argument also proves the same increment when inserting a single $P_i$ with no spares at all, among any subset of the other markers in decreasing order.

## 2. A rectangular online product

For an online pair $(x,v)$ set the column switches, read $r(\varnothing)$, activate the support of $x$, read again and restore the probes. A positive difference gives the Boolean scalar $x^\top A v$. This takes $O(k+h)$ substitutions and ordinary work and **two** run queries. The length is $O(kh^2\log(2kh))$. Neither the sites nor the sequence for a fixed input depends on oracle answers.

Suppose $u<1/3$ and $u+q<1$. Choose a rational $t$ with $u<t<1-q$ and $t\le1/3$. Set $\gamma=1/t-2\ge1$, $k=\lfloor h^\gamma\rfloor$. The cost per pair up to logarithms is at most

$$
O\left(h^{\gamma+(\gamma+2)u}+h^{(\gamma+2)q}\right)=O(kh/h^\eta)
$$

for some $\eta>0$. Both exponents are strictly below $\gamma+1$. This contradicts [Henzinger, Krinninger, Nanongkai and Saranurak, Definition 2.6 and Theorem 2.7, p. 14](https://arxiv.org/pdf/1511.06773#page=14), on rectangular online vector-matrix-vector multiplication (OuMv). Using only square matrices here would lose the conclusion for $q\ge 2/3$.

For clarity, the following direct tiling argument also covers polynomial additive startup. It specializes the [witness method of the same paper](https://arxiv.org/pdf/1511.06773#page=15). On square OMv of dimension $M$, take $h=\lfloor M^\delta\rfloor$ with $\delta>0$ small enough for $kh\le M$ and polynomial setup over all $O(M^2/(kh))$ zero-padded tiles to cost $O(M^{2+O(\delta)})$ with exponent below 3. Use an independent instance per tile.

For each online vector and each row block, start with all real rows unresolved. Visit its column tiles in turn. Test the unresolved rows in that tile. A negative answer ends the visit. For a positive answer split the tested subset into halves, testing both recursively down positive branches to identify all its hits. Mark them positive and remove them before continuing. The remaining rows at the end are negative. A tile finding $w$ new hits takes $O(1+w\log(2k))$ tests and $O(k+h)$ overhead per test suffices, including masks. At most $M$ new hits occur in total per vector. Thus even allowing one test per tile for overhead, there are $\widetilde O(M^2/(kh))$ tests per vector. Summing all mixed sequences yields $\widetilde O(M^3/h^\eta)$ online work. This is truly subcubic.

For randomized bounds, amplify each scalar read by independent copies and majority using $O(\log M)$ replicas. Fix the input and consider the polynomial sequence that would result from exact answers. The first majority error on an actual execution must also occur on this fixed sequence with the same random tapes. A union bound suffices. To preserve worst-case running time even after errors, enforce the ideal test budget with a generous fixed constant and abort with arbitrary answers on exceeding it. All the above is about exact counts with possible answer errors. A multiplicative approximation need not distinguish the two counts.

## 3. Sliding the text endpoints instead of changing probes

Let $a=|P_i|$ and set

$$
T=P_{k-1}\cdots P_0 B(v)G\,0^{1+ka}.
$$

Edit only the $h$ column switches. For $i=0,\ldots,k$ start at $(k-i)a$ and take either the whole suffix or a window of width $|T|-ka$. These are fixed during preprocessing and every queried length is greater than half of $|T|$. Each word contains $i$ decreasing probe factors, $B(v)G$, and at least one trailing zero.

The trailing zeros are singleton factors. Their all-zero keys precede every other key. The smallest remaining key is the guard start by its unique six zeros, emitting 1. Any positive padding therefore adds exactly one run. From word $i$ to $i+1$ the only other change is inserting $P_i$. By Section 1 the adjacent count difference is exactly $2[d_i>0]$. The extra padding bit matters. Omitting it can make the final difference odd.

This recovers a Boolean matrix-vector product in $h$ or fewer substitutions and $k+1$ count queries. Apply the [rectangular tiling proof](switch.md#5-conditional-time-bounds) unchanged. In detail, if $u+2q<1$ choose $\gamma>0$ with $(\gamma+2)u<\gamma$ and $(\gamma+2)q<1$, now allowing $\gamma<1$. Both $h n^u$ and $k n^q$ save a fixed power of $h$ against $kh$ and the costs of generating operations fit. OR the per-row answers over column tiles. There is no adaptive search in this version.

## 4. More single-row queries

Return to $B(v)$ alone and the zero-based $p_i,b_i$ of [Section 3](switch.md#3-fixed-positions-reveal-the-product). Let $Z$ be the current number of zeros, maintained in constant time per substitution. Stable LF is the permutation mapping each last-column position to its position after stable sorting by label, with inverse $\Psi$. Thus

$$
\mathrm{LF}(p_i)<Z\ \Longleftrightarrow\ d_i>0,\qquad
\Psi(Z+b_i)=p_i+d_i.
$$

The query marker has a unique key by strict comparisons against every data marker. Its stable slot is $p_i+d_i$, and the source of slot $p_i$ is that query marker exactly when $d_i=0$. Each operation alone suffices for the same rectangular OMv argument. The $\Psi$ argument depends on $v$ through $Z$, which is known without querying the index. Together with [the proposed upper bound](tradeoff.md), this extends the conditional exponent match to all the listed periodic row operations.

## 5. Scope

The proof depends on the binary switch construction. The general OuMv reduction and witness technique are prior work. The proposed contributions here are simultaneous isolation, its quantitative consequence for **one whole-output number**, and the fixed-width text windows. These are extensions of a public draft, with no claim of worldwide priority. The [static interval reduction](run-product.md) has different preprocessing, query and conjecture assumptions. The high cost of counting all runs does not rule out output-sensitive reporting.

```sh
python3 -B Audit2026/probe_check.py --extended
lake env lean -t0 -DwarningAsError=true Audit2026/Probe.lean
```

Lean verifies a conditional stream-isolation lemma, composition of actual output-list changes and invariance under varying positive zero padding before a 1. It assumes the marker classification and the indicated edit trace. The mapping from text to sorted rows, the classification and the complexity reductions remain hand proofs.
