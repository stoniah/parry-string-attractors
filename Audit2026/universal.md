# Universal transversals, stability and second scores · 31 December 2026

[Original 8b4ed35](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals) · [Line-by-line checks](uni-proof.md) · [Prior work](uni-priority.md) · [Changes and ternary draft](https://github.com/stoniah/parry-string-attractors/commit/0d22de4504f22eb10a3642ded257c9a89a860892)

## Initial assessments kept separate

* **Statement only.** Given the scores, model, claimed equivalences and bounds, the blind pass recovered the competing-successor and run arguments for stability, the binary tables and the least-letter reduction and run criterion. It found no counterexample. It did not audit the implementation. Its [oracle](uni_blind.py) builds unions of intervals directly from literal factors. The grammar check deliberately keeps repeated copies when splitting rows.
* **Manuscript and implementation.** The [proof pass](uni-proof.md) found two gaps in the binary exclusion argument. Both are real. Its independent generating-function count agrees with the number of cases sent to the finite pair oracle. It also found a checker that accepted impossible certificates and an input on which the direct recognizer could loop.
* **Literature.** The [source review](uni-priority.md) derives the abstract coverage criterion and the periodic deficit independently. Those observations alone have low novelty. It found no comparable structural equivalence or second-place ranking. Its ternary comparison predates the new formula below. A Japanese enumeration presentation remains an unresolved lead.
* **Fresh attacks.** One review checked the two binary repairs, the six-cycle argument and the bounds on available offsets for the new periodic witnesses. Another independently checked the two-by-two component including clipped half blocks. The latter warned that two possible losses overlap. We use only the larger loss. The former noted a possible tie at $m=10$ in the singleton bigram bound. A non-strict bound suffices for the score, so we leave the full equality classification open.

## Decisions on the original claims

Paths and line numbers refer to the frozen revision. See the [dependency table](uni-proof.md) for individual steps. A transversal selects one occurrence per letter. Universal success asks that every selection hit some copy of each nonempty factor. It is stronger than existence of a size-alphabet attractor.

| Claim | Mathematics and resources | Evidence and Lean | Priority, importance and recommendation |
| --- | --- | --- | --- |
| `README.md` §2 stability | Defensible for independent uniform marks and least frequency $u\ge2$. The upper bound can exceed one for very unequal counts. No algorithmic claim. | Direct tests below. Lean proves the two numerical inequalities. The graph and conditioning are manual. | Medium interest as a uniform gap supporting the [maximum theorem](sturmian.md). Include it. |
| `runner.md` equal-content table | Revise the frozen proof. The one-transition branch repairs the $2uv$ step. Finite base through seven, hand proof from eight. | Blind pair oracle through $m=8$. Repository check through nine. Lean covers sufficiency for periodic rows A–C. | Medium. No matched ranking. Submit with the corrected length table and reproducible base. |
| `runner.md` fixed length | Both exclusions repaired. Hand proof from 27, finite nonalternating one-double cases through 26. The exponential enumeration is bounded to that base. | Independent base rerun and full binary enumeration through 17. Lean covers rows D–F. No formal ranking proof. | Medium. The extremal comparison and ties are stronger than counting a fixed family. |
| `recognition.md` | Least-letter reduction and grammar survive. Expected $O(kn)$ time and $O(n)$ space direct, $O(n\log(2n))$ time and space accelerated, with unit-cost dictionaries in expectation. | Literal factor checks and fast comparison. Lean proves the local coverage criterion, failed extension under row hypotheses and bridge inclusion. No formal grammar equivalence. | Coverage is an immediate prior-work consequence. Keep the structural theorem with the linear parser. |
| `linear.md` | Grammar uniqueness and explicit missed-word certificate survive. Deterministic linear time and space with integer alphabet in $[0,n)$, expected time with constant expected dictionary cost. | Expanded words, ordered marks and strict rank checked. No formal Cartesian parser. | High interest. A supplied-set checker alone does not give a linear universal test. Submit after verifying priority. |
| `runs.md` | Equivalence and path recurrence survive. $O(r)$ recognition on $r$ runs, $O(r+k(E+1))$ operations through inflation $E$, $O(r+E+1)$ slots. Python uses hashing. Large integer bit costs extra. | Four condition deletions detected and 660 explicit inflations checked. No Lean proof. | Medium. Eligibility and path structure matter more than the standard recurrence. Include as a corollary. |

**Defects by severity.** First, `0011` has three successful pairs while twice the product of the two longest-run counts is two. The same issue persists in the hand range. A missing transition gives exactly $n-1$ successes. Second, at length $3h+2$ the case of $h$ double gaps and $h+1$ ones meets the numerical upper bound too. One endpoint must be a one. Pairing an initial one with the first zero of a double misses `01`. Reflection handles a terminal one. Both repairs are in [runner.md](../Transversals/runner.md). The scores and maximizer lists survive.

Third, the original certificate test accepted negative indices on `abab` and checked expansion alone. It now rejects out-of-range or misordered marks and invalid rules, including a noncanonical parse of `ab`. The extractor itself produced no such failures. Finally the direct implementation mixed Python dictionary identity with nonreflexive equality on a singleton NaN. It now uses canonical integer labels consistently. The [frozen probes](uni-proof.md) retain the original behavior.

## New draft and dependencies

The [ternary table](../Transversals/ternary.md) gives the second distinct score with $m$ copies of **each** letter. For $m\ge10$ the largest success probability below first place approaches $1/4$, sharpening the stability ceiling of $1/2$. This is an extremal statement without a general fast counting algorithm.

| Step | Check and remaining risk |
| --- | --- |
| First place and small base | Uses the prior [maximum and equality analysis](sturmian.md) restricted to equal content. The small witness uses the alternating pair count. The C++ finite proof fixes first appearances, caps each letter at $m$ and prunes only on necessary conditions or a monotone decreasing candidate count. An error here would affect the range two through nine. |
| Graph reduction | A singleton edge costs at most $2m^2$. Otherwise a row or column of degree one forces an isolated edge by weight. A permutation visits every letter only on a three-cycle. This leaves precisely two nontrivial components to check. |
| Six-cycle and sharpness | Three interior marks must use all edges once. The two matching orientations count switches whose totals differ by at most one. For odd multiplicity, loss of a single switch is already fatal. Saturation forces the period-six permutation orbit. Lean checks all fitting phases for all retained coordinates. Testing only lengths through four would incorrectly give 275 instead of 268 on `(012210)^5 012`. |
| Two-by-two component | The four edge incidences force types S and E. Internal singleton twos force `120`. The end cases include both clipped and complete blocks. In the clipped even word, `2012` and the flank tests may exclude the same triples. The maximum of their two lower bounds suffices. For the odd periodic boundary the factor `10122` eliminates the last $h+2$ excess candidates. This case analysis is the largest informal dependency. |

**Recommendation.** Keep as a research draft. The new comparison is plausible and of medium interest. The strongest objection is dependence on an intricate hand enumeration and a compiled finite base. A machine-checked reduction to the two graph types and a second enumeration through nine would improve confidence. We verified [Faro et al., Proposition 3.2 and Lemma 6.9](https://arxiv.org/pdf/2610.10950) and [Banbara et al., Theorem 30](https://arxiv.org/pdf/2602.16152v3#page=10) and searched again for ternary attractor triplets, equal letter counts, second largest, Parikh vector and ZDD enumeration. No direct derivation of this ranking emerged. Claims of precedence remain open.

## Reproduction

Run at the original commit for the frozen files and at the linked changes for new files. Python 3.11.12, Lean 4.19.0 (6caaee842e94), Apple Clang 21.0.0. A first isolated run lacked the Sturmian helper. The export below includes it and the pair helper.

```sh
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 Transversals Sturmian PeriodDoubling/factors.py lean-toolchain | tar -xf - -C "$d"
(
  cd "$d"
  for f in Coverage Runner; do
    lean -t0 -DwarningAsError=true -o "Transversals/$f.olean" "Transversals/$f.lean"
  done
  for f in check normal_check runner; do python3 -B "Transversals/$f.py" --extended; done
)
python3 -B Audit2026/uni_blind.py 17
python3 -B Audit2026/runner_base.py
python3 -B Audit2026/ternary_check.py
python3 -B Transversals/normal_check.py --extended
c++ -O3 -Wall -Wextra -pedantic -std=c++17 Transversals/ternary.cpp -o "$d/tern"
"$d/tern"
lean -t0 -DwarningAsError=true Transversals/Ternary.lean
sh check.sh
```

* Blind enumeration passed on 26,442 words up to renaming through length nine, 131,050 nonunary binary representatives at lengths 4–17, and 1,000 random words with reversal and relabeling (seed 920435). Dropping each run condition admits `0101`, `0010`, `0110` or `0011`. [Separated subsets](runner_base.py) independently reproduced 831,894 candidates and scored 17,863 after the same mathematical pruning, recovering all target words.
* Extended baseline passed on 127,156 words for the maximum tests, 127,171 literal parser tests with 633 accepted, 33,088 equal-content binary competitors, plus the single-double tests. The enhanced parser suite passed again, including 5,004 additional certificate checks. Running shape tests here does not settle their asymptotics.
* Independent [triple-bitset oracle](ternary_check.py) enumerated 15, 280 and 5,775 equal-content words through four with no graph pruning. It tested both odd templates, the even witness and the near miss through $h=13$, all normalized six-blocks twice with all permutation tails, and 400 randomized block words with reflected relabeling (seed 251231). The compiled proof through nine and full project suite passed.
* `Coverage` and `Runner` import `Std`. `Ternary` uses Lean's implicit prelude. Clean checks found no proof placeholders or custom axioms. The printed dependencies of the 18 local results use only `propext`, `Quot.sound` and, for some, `Classical.choice`. None directly states a score maximum.
