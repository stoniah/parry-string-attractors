# Referee audit of BBWT descent · 31 December 2026

[Frozen claim](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/descent.md) · [Frozen Lean](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/Descent.lean) · [Subsequent results and checks](https://github.com/stoniah/parry-string-attractors/commit/79d43ad2d33d57af8a65559aa00843b4e445eef7)

**Verdict.** The 26-letter obstruction survives. I would submit a short corrective note with explicit credit for the inherited transform formulas. It answers a conjecture about strict descent in a public manuscript. It does not challenge unrestricted reachability. Further review is warranted for the new uniform algorithm.

## Independent first assessments

* **Statement first.** A reviewer derived the inverse templates by tracing LF from high positions, ordering cyclic records by gap and letter. This gave the claimed period and a separate forward path. A longest-Lyndon-prefix oracle found 52 and 2,629 exact levels before the reviewer read the proof.
* **Proof first.** A second reviewer found the template and closed-ball argument sound in the claimed range, including zero heights and repeated high letters. This reviewer obtained the prime-divisor tests for least period and a sharp small boundary pair.
* **Prior work first.** A third reviewer checked the source manuscript and code, reproduced all 4,017 earlier cases and found no earlier refutation. This review requested specific credit for Shen's Theorem 2.
* **New results.** A separate attack on the forward examples initially tested only the sorted target and reported mixed costs of three for the seven-call and ternary five-call examples. That inference fails. There are six and three earlier words respectively. Recomputing with all targets gave mixed cost two in both, preserving the forward lower bounds. The two length-21 examples instead pass a direct next-permutation check. Another reviewer checked the cone proof and observed that bounded witnesses also give a polynomial list of suffixes.

These are separate model reviews with a common coordinator. External peer review and independent priority confirmation remain open.

## Dependency and adversarial checks

Line ranges refer to the frozen note and Lean file above.

| Claim | Necessary argument checked | Verdict |
| --- | --- | --- |
| Obstruction and finite minimum, 5–30 | All cuts precede each paid operation. Canonicalizing never removes a possible next cut. Level two includes returns. The minimum other endpoint has suffix `bbbccbbcbccc`. The explicit three forward images give a common upper bound for both models. | Exact three in both. The lower bound tests mixed paths. |
| Closed neighborhoods, 34–42 | A path of length zero or one also has a meeting point. Reverse the second edge by bijectivity. Match every cyclic alignment of the high letters. | Valid for two-way paths. A directed search needs a backward ball from the goal. |
| F, 44–56 | A nonempty suffix after the run gives a last Lyndon block. Its high rows either mismatch before the low letter or meet that letter at different offsets. Moving the cut through the run supplies every split of $m-1$. The single exceptional emitted low letter can coincide with a variable gap. | Valid, including the all-singleton tail. |
| D and Q, 58–70 | Follow inverse LF, reading first-column labels. Chains on low ranks increase by $d$ or $q$. The cycle minimum is the smallest head. The heads' relative order and terminal assignment depend only on the residue. An initial run of singleton cycles becomes a trailing run on decoding. | Valid in range. D has $\min(m,d)$ positive gaps in general. The revised text states the range locally. Q permits zero-length low chains. |
| Intersections, 72–83 | F/F needs a common variable since some gap exceeds one. D/D forces equal support size. D has $\min(d,m-d)$ large gaps, forcing $d=2$ against F. Against Q, missing support forces zero height and only one large gap. For Q/F this unique large gap must be flexible. In Q/Q the same distinguished position permits subtracting the smaller height, leaving required cost at most $q+1$. Distinct positions force extras at most two, so shifting by $q$ is reversible inside the range. | One modulus per comparison. For descent a smaller word must start with all low letters, so the finite union suffices. |
| Calculation, 85–98 | The 47 earlier suffixes and 12 consecutive samples work only after proving the individual modulus bound. Q/Q may use $q$ even for constant cases. Direct path comparison through 150 checks the resulting union. | 182 failures modulo 3,960. The revised note proves least eventual period and sharpness of the uniform pair threshold. |
| Formal finite check, Lean 12–121, 123–219 | `valid_sound` constructs an LF book. The permutation check prevents omitted cycles, and uniqueness against `decode` fixes the word. Both proposals are certified by inversion. `spin_mem` covers every split. `transfer`, `Safe.rotate` and `Safe.walk` propagate the predicate through arbitrary zero-cost rotations and joins. | The final obstruction and negative universal statement match Shen's quantifiers. The formula for varying $m$ is outside this proof. |

## Priority

| Source | Scope compared with this work |
| --- | --- |
| [Badkobeh, Bannai and Köppl, SPIRE 2024](https://arxiv.org/abs/2406.16475), §5 pp. 7–9, v1 June 24 and v2 August 19. [Journal version](https://doi.org/10.1007/s00224-025-10235-w), July 3 2026, §5 pp. 11–13 | Conjecture 1 concerns reachability. The journal's Lemma 4 needs unequal letters at the first discrepancy and the end. Example 2 obstructs a prescribed choice, yet `abbcb` gives `bcabb` with least rotation `abbbc` in one forward step. The [survey](https://doi.org/10.4230/OASIcs.Manzini.2), §5.5, Conjecture 21 and Theorem 22, also concerns reachability. |
| [Köppl's search](https://github.com/koeppl/bbwtreachability/blob/ce33e96fe69ceed21ac400acd17edecbd291d2e9/findlexsmaller.py#L11-L34), June 2024 | Already searches for smaller endpoints. Charges shifts as edges. A longer path under that metric need not require additional transforms. |
| [Shen, Corollary 1 and Theorem 2](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L98-L126), [Conjecture 3](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L379-L383), [checker](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/code/audit_verify.py#L218-L229) | The exact conjecture predates the [byline change](https://github.com/huberyshen1/bbwt-reachability/compare/28976ae3025e925e6df8b5b39fb8caee324c7cc4...1ce64b75276779de5cc824f6cdb5d9a98160c55e) on November 26 2026. Free rotations, either transform, strict endpoint, two calls. The upper-bound singleton identity was already proved there. [Project counterexample](https://github.com/stoniah/parry-string-attractors/commit/9eb705b18c0730d39de8321039fdb53595c05d2b) dated December 30. |
| [Zheng, December 12 2026](https://doi.org/10.5281/zenodo.25117531), Theorems 1–2 and Lemmas 3, 5–6, pp. 1–5 | Eventual descent follows. Three calls lift an individual edge. The exposed neighbor in Lemma 6 can start above the second letter. Neither gives the claimed two-step decrease or these directed minima. |

The reviewers checked GitHub history, code, issues and forks, DataCite, citation and thesis records, and searches for the suffixes, cyclic shifts, lexicographic descent, directed diameter, reachability and Presburger descriptions. Some GitHub and Zenodo requests were rate limited. The Zheng comparison used the earlier primary PDF with a fresh metadata check. Indexes missed even relevant known work. No priority guarantee. The [logical argument](../BBWT/notes/presburger.md) already yields eventual periodicity for fixed $q$. The new claims concern a sharp explicit period and polynomial dependence on varying $q$ for selected transform patterns.

## Reproduction and recommendations

Use a fresh archive of `8b4ed35e61150421ddb1f35dd9f5d742b9e74452` for the first group. Use the subsequent revision for the second. Python 3.11.12, Lean 4.19.0 (6caaee842e94), Apple Clang 21.0.0. The suite passed. The larger checks below were also run separately.

```sh
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/Descent.lean
python3 -B BBWT/notes/descent.py
python3 -B BBWT/notes/check_period.py
python3 -B BBWT/notes/period.py --direct 150

python3 -B Audit2026/descent_check.py
python3 -B Audit2026/gap_rank_check.py
sh check.sh
```

See [strict descent](../BBWT/notes/strict.md#verification) for the C++ and isolated Lean commands. The pinned scripts gave 547 words, 34,616 cuts and agreement through 150. The independent [longest-prefix oracle](descent_check.py) reproduced the two levels, all 47-target residue rows, the boundary pair and Shen's table through length 13. Among singleton and interior cases respectively, 2,027 and 1,220 first descend at one move, 174 and 596 at two. The [gap oracle](gap_rank_check.py) uses seed 920004, exhaustive ternary words of lengths 1–9 with a high letter, binary high suffixes through 7, 600 random rank and 100 random chain examples. It verified 30,114 forward ranks by word, 18,566 D and 30,219 Q outputs by re-encoding, including 2,900 D cases below the positive-support threshold. It detected reversed token order and excluding longer runs from tie comparisons on `abc`, and missed singleton rows on `ba`.

| Result | Mathematics and resources | Experiment and Lean | Originality, significance, action |
| --- | --- | --- | --- |
| Ternary obstruction | Exact, finite exhaustive cost | Two independent Python definitions. `test_sound`, `obstruction` and `three` depend only on propext, choice and quotient soundness. `counterexample` adds Lean.ofReduceBool. | Specific refutation, useful corrective note. Submit after source recheck. |
| Period and threshold | Original proof sound. Sharpness additions hold within stated scope. No efficient target enumeration assumed. | Residues independently reproduced. Infinite extension informal. | Stronger than qualitative definability. Include with obstruction. |
| Forward 5, 7, 9, 11 | Exact finite searches. Exponential ball enumeration, millions of states. | All-target Python checks for 5 and 7. Independent layer and closed-ball searches for 11. [Nine](../BBWT/notes/Nine.lean) certifies 9 with native evaluation. Generic `lower` uses only the three standard axioms. | Quantifies direction asymmetry, no general growth law. Include as finite results. |
| [Bounded paths](../BBWT/notes/slice.md) | Polynomial for fixed pattern length in the stated class, including the space to store the list. Determinant bound impractical. | Independent challenge and tests of the affine formulas. Cone and algorithm informal. | Uniformity is the potential advance. Revise after a separate literature and complexity review. |

**Open issues in order.** First, formalize the eleven-call lower bound or validate a small independently checkable certificate. Second, audit the polynomial bound against alternate parametric integer programming literature and implement a small exact comparison. Third, examine smaller onset bounds for larger $q$. No general bound on strict forward descent or counterexample to three two-way moves follows.
