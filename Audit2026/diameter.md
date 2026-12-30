# Two-way BBWT diameter · 31 December 2026

[Original 8b4ed35](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT) · [Later theorem, tests and formal supplement](https://github.com/stoniah/parry-string-attractors/commit/0e85a3872bb13d06b167d306c70b1aed26acdfa7) · [Queue](queue.md)

**Verdict.** The original uniform two-way diameter proof passes. Revise the attribution before circulating it. The closest earlier argument already follows a descending chain for a fully sorted suffix. The important step here is to force one more letter of an arbitrary partial suffix, even when letters repeat on both sides. A [new bound](../BBWT/jumps.md) forces a whole batch.

## Separate initial assessments

* **Statement first.** The blind reviewer independently got the uniform volume bound and an ascending-prefix strategy that stalls at a tied boundary. After seeing the proof, the descending claim survived the repeated-letter and cycle-cut objections.
* **Proof and costs.** The reader checked 17 files against the frozen revision, including both examples and the concrete Lean statements. No false implication found. The reviewer asked for the bridge between ordinary finite lexicographic order and the periodic order in the formal definition.
* **Sources.** The independent literature review located Zheng's exact special case. It classified forward reachability as previous work and the lower bound as an extension of his counting argument.
* **Fresh attacks on the extension.** A separate reader derived the harmonic charge and a lower family for the greedy strategy. A further reviewer checked factor boundaries and found that the same family is sortable in one call. An attempted exact recurrence for permuted distinct low symbols failed on `azzzzzcb`, whose next state is `azzczbzz`. Only the proved inequality is retained.

## Dependencies and adversarial checks

Line references are to the [frozen LaTeX](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/linear.tex). A paid operation applies $B$ or $I=B^{-1}$ to the whole word. Rotations cost zero. Words have length $n>0$, minimum $a$ of multiplicity $k$.

| Claim | Required implication and check |
| --- | --- |
| Definition and inverse, L52–61 | Sort all rotations of the nonincreasing Lyndon factors by infinite repetition with multiplicity. Ties emit identical labels. Stable matching from sorted column to last column follows inverse LF. Read cycles from their least row, in descending order of least row. Row 1 begins the last factor, whose last letter is the first symbol of the last column. A maximal singleton contributes a last row up to identical ties. |
| Forced segment, L63–93 | In $L=vSa$, $S$ contains the top $t$ letters sorted. At positions $n-t,\ldots,n-1$ of $L$, one-based, there is no greater predecessor and exactly one smaller successor, even for equal copies. LF adds one. Row $k$ of the first column points to $n$ by inverse LF. The following $t+1$ indices down to $n-t$ all exceed $k$. The canonical cut cannot split the segment. This includes $t=0$. Merely assuming sorted $S$ fails on $acb$, since $I(cba)=bac$. |
| Sorting and pairing, L97–114 | The split inside the decoded text leaves a nonempty complement ending in $a$. The descending top block strips into singletons. The output starts in $a$, restoring the invariant. Reversing the second path preserves the inverse-then-forward pair structure. Each paid pair realizes a power of $BRB^{-1}$, so this generator with ordinary rotations is already transitive. Orbit finiteness removes inverse calls for reachability alone. |
| Time, L108 | Stable counting on dense ranks, linear cycle traversal recording the offset of row $n$, and a [linear forward primitive](https://doi.org/10.4230/LIPIcs.CPM.2021.7) cost $O(n)$ per round. Ranking arbitrary comparable symbols once adds $O(n\log n)$. The output path uses shift offsets. Expanding each offset to unit moves still takes quadratic time, printing an entire state per unit shift need not. The original Python comparator materializes rotations. |
| Volume, L116–121 | With $m=n-k\ge2$ distinct larger symbols there are $(n-1)!/k!$ classes since a singleton prevents periodicity. Each paid edge has at most $2n$ choices, including both directions. Count walks with padding to reach the lower bound. At least half the $m-1$ factors are at least $n/2$. This gives $\Omega(m)$ uniformly for growing $n$ when the alphabet is allowed to grow. For $m\le1$ the diameter is zero. Balanced binary volume yields only $\Omega(n/\log n)$. |
| Later [batch lemma](../BBWT/Jump.lean), L40–155 | With $r$ remaining copies and $m$ smaller letters, inverse LF falls by 1 through $m$ on the $r$ rows. The last guaranteed row requires just $dm<r$ for a batch of $d+1$. The formal proof uses the concrete decoder's adjacency at each step. The first occurrence of the shorter pattern may fail, as on last column $b^5ab^8a$. Record row $n$ instead. |
| [New recurrence](../BBWT/Jump.lean), L159–276 | Sortedness makes all equal copies contiguous. In the largest-first list after removing the head, integer division of the remaining copies by the number of smaller letters gives the additional copies to remove. Fuel $n$ suffices. The inductive path realizes exactly $2H$ calls to sort and $4H$ for two anagrams. Hand estimates and the greedy worst case are in [Sections 3–4](../BBWT/jumps.md#3-estimating-the-number-of-rounds). |

## Priority and significance

Checked 30 December UTC. [Badkobeh et al., journal §5, Conjecture 1, Lemma 4 and Theorem 5](https://doi.org/10.1007/s00224-025-10235-w) use direct prefix growth for binary and distinct-letter cases. Compare the [2024 preprint](https://arxiv.org/pdf/2406.16475v2#page=7), [2025 survey, Theorems 5, 22 and Conjecture 21](https://doi.org/10.4230/OASIcs.Manzini.2), [Shen, 26 November 2026, Theorem 3 and Corollary 2](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L171-L249) and [Köppl's code](https://github.com/koeppl/bbwtreachability/tree/ce33e96fe69ceed21ac400acd17edecbd291d2e9) which charges shifts separately.

[Zheng, 12 December 2026](https://doi.org/10.5281/zenodo.25117531) has one indexed version at this check. PDF SHA-256 `9f1d32e4670b0151afbaa5af07c3e2efbce2a39a5d46b985f33bb7e800b9df6a`.

* Theorem 1 and p. 2 give unrestricted reachability, the same cost model, orbit substitution and the all-distinct volume argument. Theorem 2 gives $Cn(Cn^3\log(2\sigma))^r$ for $r$ repeated interior classes, linear at $r=0$.
* Equation (1), p. 3 implies both elementary letter identities. Proposition 10, p. 7, empty cut, reads rows $1,m+1,\ldots,2$ with one marker and a fully sorted high block. The partial-suffix proof allows arbitrary residual letters before the block, including further copies of the marker. It dispenses with the recursive restoration problem by allowing that residual word to change.
* Theorem 11, pp. 8–10 gives a randomized expected-polynomial construction with reusable instructions. The uniform expanded cost and deterministic construction address two questions in §7. The auxiliary graph and forward polynomial questions remain.

Queries included shifts, rotations, anagrams, necklaces, Parikh vectors, transitivity, multiplicity, descent, sorting and directed diameter. The review checked Zenodo versions, DataCite title records, OpenAlex citing works and dissertation titles, arXiv, web and GitHub. No matching uniform or frequency-sensitive bound surfaced. The new displacement estimate is a short refinement once the partial suffix is known. Priority remains provisional.

| Result | Mathematics | Resources | Tests | Formal status | Originality and importance | Recommendation |
| --- | --- | --- | --- | --- | --- | --- |
| Sorting and two-way diameter | Pass | Quadratic with linear primitive | All local states through 9 | Concrete Lean paths | Uniform expanded result potentially significant | Revise attribution, then seek external review |
| Forward equivalence | Pass | No efficient forward guarantee | Small reversals | Concrete Lean theorem | Already Zheng | Credit as corollary |
| Counting lower bound | Pass for specified family | Volume estimate | Counts by formula | Informal | Direct extension | Include as context |
| Multiplicity refinement | Pass | Linear per round with primitive, doubling in code | See below | Exact recurrence verified | Useful for dominant nonminimum | Include with main result |
| Greedy lower family | Pass | Algorithm only | $m=2,\ldots,9$ | Informal | Explains possible approximation loss | Keep separate from diameter |

**Remaining issues in order.** Forward polynomial cost is the largest open question. A bound independent of the dominant multiplicity would improve the new estimate. The greedy witness proves no obstruction to such a diameter bound. A formally verified complexity analysis or fast primitive remains separate work.

## Reproduction

```sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 BBWT BBWT.lean BBWTAudit.lean lakefile.toml lean-toolchain | tar -x -C "$d"
(
  cd "$d"
  lake build BBWT
  lake env lean -t0 -DwarningAsError=true BBWTAudit.lean
  python3 -B BBWT/verify_linear.py
  python3 -B BBWT/check_facts.py
  python3 -B BBWT/stress.py
)
clang++ -std=c++17 -O3 -Wall -Wextra -pedantic Audit2026/diameter.cpp -o "$d/all"
"$d/all"
sh check.sh
```

Lean 4.19.0 release 6caaee842e94, Python 3.11.12, Apple Clang 21.0.0. The isolated audit printed concrete definitions and hypotheses. Linear.lean abstracts the transform. Books, Lyndon, Rotations, Column, Inversion and Definition supply the cycle order, factorization, stable rank, inverse laws, concrete facts and tie independence. [ProofBridge.lean](ProofBridge.lean) adds finite lexicographic and concatenation comparisons. The original conclusions and supplements report only propext, Classical.choice and Quot.sound. No custom axiom, placeholder or native evaluation was needed. No executable implementation is certified.

Frozen default Python tests replayed 598,445 patterns through 8, 169,562 cuts through 9, 1,500 random pairs plus special cases and 313,408 ternary ordered pairs. [Independent C++](diameter.cpp) uses adjacent Lyndon merges, literal periodic keys and a forward dictionary for inversion. It recovered 7,685,706 patterns including empty, 108,904 hard four-letter cases, 539,248 legal four-letter stages and 665,026 cuts through 10. It checked the stronger batch condition at 1,464,278 canonical stages through 9 including 3,419 nontrivial ones. This independently checks the local invariant underlying full paths. It does not claim a rerun of the original length-nine Python path generator.

[Python oracle](jump_check.py) uses least-suffix peeling, periodic comparisons, relabeling, replay and seed 213705. It passed 8,865 words, 19,285 rounds including 6,704 multi-letter jumps, 125 randomized pairs and 175 lower-family prefix checks. A proposed forward obstruction based on adding at most one circular minimum run per call failed on `abaaabbb` mapping to `babababa`. Rows starting in two minima need not emit a minimum. No resulting linear binary lower bound is claimed.
