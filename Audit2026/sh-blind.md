# Independent statement review of universal-word counts

**Initial verdict.** I can derive the classification, fixed-alphabet leading terms, exact small counts and four-letter refinement from the supplied statements. I found no counterexample. My only input was the statement sheet, which itself contains a normal-form argument and table. I used no project code or earlier reviews. This confirms the mathematical targets independently of the specific proof, implementation, literature or formalization.

## Why the grammar is exact

For each factor take the union of the positions of all occurrences. Universality is equivalent to each such union containing a whole letter class, by choosing outside marks separately if possible. Rank letters by increasing global multiplicity, then first position. Cut at all ranks below x. In the remaining fragments, all right gaps immediately after x, stopping just before the next x or the fragment end, agree. Otherwise take a shortest right extension xWy occurring at some but fewer than all x sites, with W and y of rank strictly above x. The identical xW prefixes occur at every x. They fall into disjoint blocks up to the next cut or x. The unmatched block leaves x and every W-letter uncovered. A fresh y is covered fewer times than the multiplicity of x, hence cannot supply a whole class either. The same proof applies on the left. With a double occurrence anywhere, both gaps must be equal, say U. All fragments containing x are then U(xU)^p with the same p, since the longest such factor misses a whole shorter fragment, whose alphabet already contains every letter of that factor. Otherwise all are LxR.

This constructs a shared vertex per letter by increasing rank, splitting fragments and merging identical occurrences. Every arc increases rank. Conversely an expansion count c gives c occurrences at an addition and cp at a repetition, with child expansion counts at least c and c(p+1), respectively. Equal frequencies require two additions and just one incoming reference at the child. First-position order then excludes precisely the left case in the sheet. For any factor, choose its least-ranked letter x. It lies wholly in one x-rule expansion, since intervening ancestor separators have lower rank. Every such expansion is identical. In a repetition, a factor containing t separators can be placed over any contiguous t separators since the preceding and following copies of U are complete. Thus its union covers all x positions. The same rank cuts recover all vertices and edges, proving uniqueness.

## Independent asymptotics

Write r for the number of repetition vertices and s=k-r. Length plus one is obtained by adding children, assigning 1 to empty, and multiplying by p+1 at repetitions. Every variable occurs and no root path repeats a vertex. Coefficients count paths. For r=0 a shape eventually contributes zero.

Let w denote the width of the ancestry order on repetitions. It is at most r and at most s+1, by taking a rooted tree of selected paths to an antichain, with branching only at additions. Partition repetitions into w chains by Dilworth. Each chain fits on one path and its product is bounded by N. Products of j positive variables at most N have O(N log^(j-1)(2N)) assignments by harmonic summation. Some variable is at least (N/C)^(1/r) with C the sum of coefficients. Remove that variable from the counting problem, bounding the residual chain product by O(N^(1-1/r)), and recover the variable uniquely from equality. Even when its chain becomes empty this gives O(N^(w-1/r) log^r(2N)). Thus w<q is negligible.

For w=q and k=2q-1, all q-1 additions are branches on the selected tree and all q repetitions are leaves, with no possible unused arcs except empty inputs at leaves. The canonical condition forces the right comb. The coefficient is from compositions into q parts at least 3. For k=2q with r=q the polynomial is linear, giving O(N^(q-1)). With r=q+1 again all additions must branch. The extra repetition either sits on a selected path above h leaves or is used below h antichain leaves. In the latter case its input must be empty by acyclicity and incomparability. No addition has an arc left to provide a bypass. Up to permutation the equation is

    c(a_1 + ... + a_h) + a_(h+1) + ... + a_q = N.

For 2≤h<q, solve for a free unscaled variable and sum O(N^(q-1)/c^h). For h=q sum O(N^(q-1)/c^(q-1)) over divisors. When q=2 the reciprocal divisor sum is o(log N), by bounding divisors up to N^δ harmonically and the rest by τ(N)/N^δ for arbitrary δ>0. For h=1 the comb has precisely q choices of a doubled leaf. For fixed 3≤c≤N sum the number of compositions of N-ca_1 into q-1 parts at least 3 over a_1≥3. Monotone integral comparison gives N^(q-1)/(c(q-1)!)+O_q(N^(q-2)) uniformly, including q=2 by counting directly. This proves both constants.

## Exact counts and costs

For k=2 the shape list is 3, 4, two copies each of 1+a and 2a, and ab. This yields the stated divisor count. For k=3 reserve every root repetition for d≥3 in the divisor sum. The remaining addition shapes contain twice the binary *length polynomial* as a factor-2 scaling of each entry, supplying d=2. Remove two copies each of 1+2a and 1+ab for 2D_3(n), then two each of 2+2a and a+ab for 2D_4(N). The rest are 4, three 5s, 6, three 1+2a, three 2+a, a+b and 3a. These give exactly the sheet including n=3,4,5.

For k=4 the only contributions beyond O_epsilon(N^epsilon) are the following, including multiplicities. Terms omitted reduce to boundedly many fixed-order divisor counts by moving constants, extracting factors and using 1+a+b+ab=(a+1)(b+1).

* 1+a+b and a+2b give (3+5/2)N in total.
* 2a+2b gives [2 divides N]N.
* a+bc gives 2D(N)-6N by removing rows and columns 1,2 from bc≤N-3.
* ab+ac gives 2σ(N)-2N-[2 divides N]N by summing t-5 for divisors t≥6 with N/t≥3.

The total linear correction is -5N/2. Hyperbola summation evaluates the product inequality and trial division with recursive divisor enumeration suffices for the other terms in O_epsilon(N^(1/2+epsilon)) arithmetic operations, without implying a bit-cost or software benchmark. The prime and factorial subsequences give distinct behavior as claimed.

## Reproduction

Run `python3 -Bu Audit2026/shape_blind.py` with Python 3.11.12. This deterministic independent enumerator builds topologically ordered lists of rules, prunes by outstanding roots and deduplicates by ordered traversal. It gives 2,7,35,232,1938,19691 shapes, reproduces all 44 four-letter table entries with multiplicities, and checks binary and ternary formulas through n=300. The literal union oracle evaluates all restricted-growth strings of lengths 1 through 10 and compares counts for k≤6. Counts alone could miss cancelling errors. As a sensitivity check, replacing `indeg[row[0]]==1` with `False` admits both association orders and raises T_2(2) from one to two, detected at the smallest possible length.
