# A conditional quadratic barrier for compressed extended bispecial factors

30 December 2026 · [Reduction and graph builder](ebf_ov.py) · [Checks](ebf_ov_check.py) · [Lean lemmas](Prescribed.lean) · [Upper bounds](prescribed.md)

An extended bispecial factor (EBF) is a present $aXb$ with another real left extension of $X$ besides $a$ and another real right extension besides $b$, as in [Inenaga et al., §2](https://arxiv.org/pdf/2402.18090#page=3). The middle can be empty. We ask for a word that is an EBF in the first document and in none of the others. Failing to be an EBF does not require absence.

**Proposed conditional lower bound.** Under the logarithmic-dimensional two-list Orthogonal Vectors conjecture, no uniform deterministic algorithm decides nonemptiness in worst-case $O(E^{2-\epsilon})$ time for any fixed $\epsilon>0$, even with one positive and $O(\log E)$ negatives. Here $E$ can be either the sum of input forward CDAWG edge counts or the edge count of one joint forward CDAWG with fresh separators. In each model the input is the actual compact graph with initial letters and edge lengths. The alphabet grows with input size.

In particular this excludes a uniform deterministic reporter taking $O(E^{2-\epsilon}+z)$ time over all lengths. It also excludes deterministic $O(E^{2-\epsilon})$ preprocessing with $O(E^{1-\delta})$ exact-length nonemptiness queries for fixed $\epsilon,\delta>0$. There is an important distinction between indexing all lengths and being told one length during preprocessing. The latter has a [near-linear algorithm](prescribed.md#arbitrary-negatives-for-a-preselected-set-of-ebf-lengths).

The [explicit-input EBF algorithm](explicit.md) handles any prescribed vector in linear text time. The reduction below can use quadratic uncompressed lengths. The previously documented [MAW barrier](masks.md) uses other words and works even on explicit texts.

**31 December update.** The [tagged construction](rectangular.md) covers every fixed rational polynomial alphabet scale. Its linear graph construction permits variable lengths for equal markers. The [audit](../Audit2026/separate.md) records an optimized-Python bug in the former code. The original size argument below stands.

## Encode row membership and column branching separately

Take two lists of $m\ge1$ Boolean vectors of dimension $D$. Denote their supports by $A_i,B_j$ for $1\le i,j\le m$. Take a string $W=b_1\cdots b_{m+1}$ of distinct letters and its prefixes $X_j=b_1\cdots b_j$. All markers $a_i,z,y,u_j,t_0,\ldots,t_D$ are distinct and disjoint from $W$. Write products in increasing index order. Define

$$F(I)=\left(\prod_{i\in I}a_iW\right)zW yW,\qquad
S(J,k)=\left(\prod_{j\in J}u_j X_j\right)t_k.$$

Use $M=\{1,\ldots,m\}$. The positive text is $F(M)S(M,0)$. Add two negative guards

$$G_1=F(M),\qquad G_2=zW yW S(M,0).$$

For each coordinate $k$ add the negative document

$$F(\{i:k\in A_i\}) S(\{j:k\in B_j\},k).$$

There are $D+3$ distinct nonempty documents over $O(m+D)$ real symbols, including when some coordinate sets are empty or repeated.

**Claim.** The exact answers are

$$a_i X_{j+1}\qquad\text{for all }(i,j)\text{ with }A_i\cap B_j=\varnothing.$$

**Guards.** Every adjacent pair of the positive occurs in one guard because the guards overlap on two full blocks. Each guard has multiple real letters, so these pairs are EBFs there. A nonempty bispecial middle in the positive cannot contain a marker, each of which appears just once. It must start at $b_1$, since any later spine letter has only its fixed predecessor. Hence it is a prefix of $W$.

* For middle $W$, all occurrences with both endpoints are in the first guard except the last full block with predecessor $y$ and successor $u_1$, which is in the second. Both guards make $W$ bispecial. In the first the last three full blocks have predecessors $a_m,z,y$ and real successors include $z,y$. In the second the two predecessors are $z,y$ and the successors $y,u_1$.
* For middle $X_j$, $1\le j\le m$, every occurrence preceded by $z,y$ or some $u_\ell$ is covered with its real endpoints in the second guard. The two full blocks supply different predecessors. The block $u_j X_j$ supplies a real successor other than $b_{j+1}$, including $t_0$ when $j=m$. Thus these too are EBFs there.
* The remaining predecessor $a_i$ forces continuation $b_{j+1}$. These candidates are EBFs in the positive by the same witnesses. They fail in the first guard because every $X_j$ continues inside $W$. They fail in the second because $a_i$ is missing.

**Coordinates.** In document $k$ the candidate occurs exactly when $k\in A_i$. A different left extension always exists, supplied by $z$. A right extension different from $b_{j+1}$ exists exactly when $k\in B_j$. Shorter blocks cannot contain $X_j$, longer ones have its forced continuation, and a block of length $j$ has a following marker, even if last. Thus the coordinate veto is exactly a joint 1. This proves the claim. Each pair has a distinct answer with length $j+2$.

## Actually supply the compressed inputs

A small grammar alone would not prove a bound for CDAWG input. We give a construction that works for both models, including all inter-document boundary effects.

**Prefix expansion lemma.** Let $Q$ have $s$ marker positions including unique outer boundary symbols. Replace each marker $c$ by $cX_{\ell(c)}$, where $X_0$ is empty, the width of the distinct-letter spine is $w$, every marker has a fixed length in $[0,w]$, and some length is $w$. The boundary markers have length zero. The compact minimal automaton of the nonempty suffixes of the expanded string has $O(s+w)$ edges. Its topology, edge initials and lengths are constructible deterministically in $O((s+w)\log(s+w+2))$ time and linear working space.

1. Form the suffix array and adjacent LCPs of **just $Q$** and preprocess range minima. Store prefix sums of expanded block lengths. Build the compact trie of all marker-starting suffixes. Its branching is unchanged by expansion, since unequal markers already differ in their first symbol. Each edge length is the difference of two prefix sums along one representative suffix.
2. For each $k>0$ form another compact trie of the marker-starting suffixes immediately after a block of length $k$. The groups are disjoint, hence their total leaf count is at most $s$. Filter the suffix order into these groups. LCPs for consecutive group entries are minima over the intervening LCP intervals. The usual stack of ancestors on the rightmost path builds each compact trie in linear time in its group size. Use the same length translation. The code uses the [suffix and RMQ routines](explicit.py) already tested for explicit collections.
3. For each $1\le k\le w$ make a state with the outgoing edges of group $k$'s trie root. If $k<w$, add the edge labeled $b_{k+1}$ to the next state. Add an edge labeled $b_j$ from the global root to state $j$ for every $j$. A suffix starting at $b_j$ may continue along the spine to any block end $k\ge j$ and then take exactly a tail from group $k$. Hence the recognized language is exact. The two kinds of outgoing initials are disjoint. Share all leaves and suppress unary states, adding lengths. The promise at $w$ ensures that every spine state has an exit.
4. Minimize the remaining branching states bottom-up. A state's right language consists of whole tails after occurrences of a word reaching it. Compute its size by summing child counts, and its shortest tail length by minimizing edge length plus child minimum. The common sink has pair $(1,0)$. These **two integers** are a complete equality key. Indeed two shortest tails of equal length must coincide, since both are suffixes of one text. Hence the two reaching words end at a common position and are suffix-comparable. The longer word's right language is contained in the shorter word's. Equal cardinalities force equality. Conversely equal languages have the same pair. This works also after unary compression because the remaining states are branching or final, precisely the states retained after minimizing and compacting. A balanced dictionary gives the deterministic bound. The revised code instead radix-sorts these keys offline.

The construction uses no expanded edge labels. All group tries, the spine states and the root together have $O(s+w)$ edges before minimization. [Lean](Prescribed.lean) checks the laminarity and equality-key argument using a common enumeration of possible tails.

Apply the lemma locally or to the whole collection by inserting distinct separators as zero-length markers. The same shared marker always determines its block length, even across guards and coordinate documents. There are $O(m(D+1))$ block positions in total and $w=m+1$. Thus either input has $E=O(m(D+1))$ and can be produced in $O(m(D+1)\log(m(D+1)+2))$ deterministic time. Also $E=\Omega(m)$ from the source letters. Local code maps supply the same real alphabet across inputs.

## Consequences and limits

Use the two-list version of [Conjecture 1.1](https://cseweb.ucsd.edu/~dakane/OrthogonalVectors.pdf#page=2) with $D=\lceil c\log m\rceil$. For the usual single-list version one can separate every distinct pair by opposite values of some index bit, using $O(\log m)$ two-list calls and padding shorter nonempty lists by repetitions. This preserves a truly subquadratic saving up to a change in its exponent. Throughout, the machine words have logarithmic size in $m$.

The reduction preserves nonemptiness and adds only logarithmic factors in input size. For an output-sensitive algorithm, run for its guaranteed zero-output budget. An answer or a timeout certifies a yes instance. For a length-query index ask the $m$ lengths from 3 to $m+2$. Both hypothetical bounds give truly subquadratic OV decision time after absorbing polylogarithms. This argument concerns uniform deterministic worst-case guarantees. No randomized lower bound follows here without a corresponding hypothesis.

The dependence on growing alphabet is material. For constant alphabet the [selected-length algorithm](selected.py) is near-linear even for all lengths. Taking $D=O(\log m)$ gives an alphabet of size $\Theta(m)$ and $m$ relevant lengths. In particular a deterministic time bound $O(E\sigma^{1-\epsilon}\log^{O(1)} N)$ or $O(Eq^{1-\epsilon}\log^{O(1)} N)$ for deciding nonemptiness over $q$ selected lengths would also contradict the conjecture. Here $N$ is total padded text length. No optimality claim is made for the exponent of the number of negatives in [the split algorithm](prescribed.md), or for fixed document counts. The [research log](../research/log/2026-12-30.md#1831-utc05--prescribed-vectors-and-a-compressed-ebf-barrier) records the prior-art search and reproducible checks. Priority remains unconfirmed.
