# Independent comparison for the transversal enumeration

Reviewed 2026-12-31 UTC from the supplied statements attributed to 8b4ed35e61150421ddb1f35dd9f5d742b9e74452. This pass used no manuscript proofs, earlier reports or project executables. I take grammar completeness as a hypothesis throughout the enumeration derivations.

## Assessment

The strongest candidate contribution is the passage from a coverage condition on words to a unique grammar, followed by the parity-dependent asymptotics. A worthwhile focused result in combinatorics on words if the structural implication survives review. The length polynomial is a direct corollary of uniqueness. The DAG counting method has close antecedents, and the divisor estimates are classical. I found no exact antecedent for these word counts in the sources checked. Priority remains open. In particular, avoid suggesting the result classifies all words with smallest attractor size equal to alphabet size.

## Closest antecedents

| Prior result | Comparison |
|---|---|
| Mantaci et al., [A Combinatorial View on String Attractors](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=15), 2021, Example 24 and question across pp. 15–16 | Asks about existence of an attractor of alphabet size. For example, aabb has the attractor {2,3}, but {1,4} misses ab. This separates even the binary classes. [Saitoh's programs](https://github.com/toshikisaitoh/StringAttractors/blob/main/README.md) enumerate by minimum size or enumerate optimal sets of a supplied string. Filtering their output by the product of letter multiplicities could test the desired property. No grammar or asymptotic follows from that algorithm. |
| Faro, Marino and Pavone, [7 October 2026 v1](https://arxiv.org/abs/2610.10950), [Definition 3.1 and Proposition 3.2, p. 7](https://arxiv.org/pdf/2610.10950#page=7) | All finite words admit a test by the antichain of inclusion-minimal factor coverages. Their detailed evaluation concerns Thue–Morse. For the present class, this antichain must equal the partition into letter classes. Indeed, a coverage missing some occurrence of each letter can be avoided by one choice per letter. Conversely every coverage containing a whole class is hit. Since classes are themselves coverages and pairwise disjoint, the equivalence follows immediately. Claim the structural consequences separately. |
| Banbara et al., [18 February 2026 v1, 9 and 12 October v2 and v3](https://arxiv.org/abs/2602.16152), [v3 Theorem 23, p. 8](https://arxiv.org/pdf/2602.16152#page=8) | Describes all optimal sets of a fixed Fibonacci word, with other families treated separately. The test here is equality of the number of size-k attractors with the product of letter frequencies. It is necessary to require size k, since counting optimal sets without knowing their size loses this implication. |
| Elvey Price, Fang and Wallner, [29 August 2019 v1, 20 August 2020 v3](https://arxiv.org/abs/1908.11181), [Definition 2.1, p. 4, Theorem 2.5 and Proposition 2.6, pp. 6–7](https://arxiv.org/pdf/1908.11181#page=4). See also Wallner, [habilitation, Definition 2.1.1](https://dmg.tuwien.ac.at/mwallner/files/Habilitation_TUW_Wallner.pdf). | Relaxed binary trees already encode ordered DAGs by postorder pointers to earlier vertices or an empty sink. Compacted trees additionally identify equal subtrees, inappropriate for distinct separator letters. Earlier names include initially connected acyclic deterministic automata and decorated Dyck paths. |
| Ghosh Dastidar and Wallner, [18 July 2024](https://doi.org/10.4230/LIPIcs.AofA.2024.15), [Definitions 2–3, Lemma 7, Proposition 8, pp. 15:2–15:5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.15/LIPIcs.AofA.2024.15.pdf#page=2) | Fixed common outdegree with ordered slots and a sink. The mixed arities and exclusion of a left addition of indegree one need an extra argument. These works count graphs by vertex number. They do not address length of the expanded word. |

Searches included rainbow or transversal attractors, each letter or symbol, maximum number of minimum or smallest attractors, minimal factor coverages, alphabet-sized attractors, relaxed and compacted trees, acyclic deterministic automata, and the initial sequence 2,7,35,232,1938. This was a targeted search. Variant terminology and unindexed theses or code could hide matches.

## How much remains after known results?

**Counting shapes without listing them.** I independently obtained this extension of the relaxed-tree recurrence. In inclusion–exclusion mark any subset of offending left edges. Maximal marked chains contract uniquely to vertices of arity d at least two with d−1 additions and sign (−1)^(d−2). The removed vertices have no external references by indegree one. Conversely expand each into the left comb and mark just its internal left links. Unary vertices retain cost one and sign +1.

Read the resulting ordered graph in depth-first postorder, using the first encounter for the tree and later references for pointers. From initial state (t,j,h)=(0,0,0) keep total cost, completed vertices and stack height. Push a leaf with weight j+1 for the empty sink or any earlier vertex. Alternatively combine d≤h stack items into a vertex, adding the indicated cost and sign, increasing j by one and replacing h by h+1−d. End at h=1. The bound t+h≤K+1 follows since no remaining operation reduces h by more than its cost. States in order of increasing t then h suffice. This gives O(K⁴) arithmetic operations and O(K³) cells directly. An alternating diagonal running sum handles arities d≥2 in constant work per state, since their source states are (t−r,j−1,h+r) with 1≤r≤t and sign (−1)^(r−1).

An independent exact-integer V8 calculation with K=9 gave 2, 7, 35, 232, 1938, 19691, 236994, 3310255, 52790434. Reproduce in a JavaScript console. This verifies aggregate counts only.

~~~js
let K = 9
let A = Array.from({length: K+1}, () =>
  Array.from({length: K+1}, () => Array(K+2).fill(0n)))
A[0][0][0] = 1n
for (let t=0; t<=K; ++t) for (let j=0; j<=t; ++j)
  for (let h=0; h<=K+1-t; ++h) {
    let c = A[t][j][h]
    if (h<K+1-t) A[t][j][h+1] += c*BigInt(j+1)
    if (h>=1 && h<=K-t) A[t+1][j+1][h] += c
    for (let d=2; d<=h; ++d)
      A[t+d-1][j+1][h-d+1] += d%2 ? -c : c
  }
console.log(A.map(b => b.reduce((x,v) => x+v[1],0n).toString()))
~~~

**Word counts.** Under the bijection, shifted length adds under additions and multiplies by a fresh variable at each unary rule. Every expansion path is simple, giving multilinearity even with sharing. Let m and a be the unary and binary vertex counts. The reachability order of unary vertices has width w≤min(m,a+1), since a spanning tree reaching an antichain needs at least w−1 branchings. By [Dilworth, January 1950, Theorem 1.1, p. 161](https://mathweb.ucsd.edu/~asuk/dilworth.pdf#page=2), w chains suffice. Each chain lies on a path, so its product is bounded by N. In a dyadic box the product of lower endpoints is at most N^w. Solve for a variable of largest lower endpoint by strict monotonicity. For m positive this gives O((log N)^m N^{w(1−1/m)}) overall, negligible when w<q. With m=0 the length is fixed.

At w=q, m=q, a=q−1 the paths reaching the antichain exhaust all branchings. The binary skeleton must be a tree, with no sharing or missing children, and normality forces a right comb. Counting compositions with q parts at least three gives the odd leading term. In the even case m=q contributes at most O(N^{q−1}) by solving for one variable. For m=q+1 the one additional unary rule scales s of the q summands by d≥3, either above a subtree or shared below leaves. If 2≤s<q, solve using an unscaled summand and sum O(N^{q−1}/d^s). If s=q, sum over d dividing N, using ∑_{d|N}1/d ≤ 1+log τ(N)=o(log N) by the elementary subpower divisor bound. For s=1 there are q choices of a doubled unary chain, counted once irrespective of which vertex is designated as extra. The number of ordered pairs of factors at least three with product at most X is X log X + O(X). Summation against the remaining q−1 part compositions gives N^{q−1} log N/(q−1)! per choice by partial summation. Thus the parity effect requires a structural argument beyond the standard path recurrence.

**Quaternary check conditional on the supplied list.** Up to Oε(N^ε), the two copies of a+bc give 2D(N)−6N by excluding factors 1 and 2. The two copies of ab+ac give 2σ(N)−2N−N[2|N] by omitting a=1,2. The remaining linear terms 3 copies of 1+a+b, 5 of a+2b and 2 of 2a+2b give (11/2)N+N[2|N]. All other entries use at most bounded-depth divisor choices or constant counts. Hence the coefficient −5/2 and parity cancellation check out. The expansion after substituting [Dirichlet's 1849 estimate](https://encyclopediaofmath.org/wiki/Divisor_problems) is routine. The novel arithmetic content, if confirmed, is that these particular shape multiplicities yield this statistic. This comparison does not certify the full table, the recognition algorithm, its formalization or bit complexity.
