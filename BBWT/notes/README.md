# Follow-up results on BBWT

Research drafts developed with OpenAI Codex. These follow the [linear theorem](../README.md). See the [research log](../../RESEARCH.md) for active questions and evidence about priority.

| Question | Finding | Verification |
| --- | --- | --- |
| [Which rotation minimizes BBWT runs?](optimal.md) | A proposed $O(n^{5/3}\log^4(2n))$ algorithm returns counts for all rotations, including powers. | [Sweep](optimal.py) · [Interval ranks](cycle_rank.py) · [Tests](optimal_check.py) · [Lean lemmas](Optimal.lean) |
| [Are two transforms enough for ternary lexicographic descent?](descent.md) | No. A 26-letter example needs exactly three. An elementary periodicity argument gives infinitely many such examples. | [Lean](Descent.lean) and [Python](descent.py) for the finite case. [Residue calculation](period.py) and [gap tests](check_period.py) for the extension. |
| [How far apart are words with two exceptional letters?](two-exceptions.md) | With rotations free, the exact forward diameter is zero, one or two according to the order type and length. | Hand proof and [all-cut checks](two_exceptions.py). |
| [What changes with three exceptional letters?](sharp.md) | Sharp worst-case diameter for every multiplicity. Four calls always suffice and $a b^k c d$ always attains the maximum. | [Affine lemma](three-exceptions.md), [first nine types](four-steps.md), [last three types](sharp.py) and [finite check](sharp_finite.py). |
| [Can four exceptions force five calls?](collisions.md) | Yes. A unique ordered pair at multiplicity 23 and rank one needs five. A separate general lower bound uses two-call collisions. | [Lean proof](Five.lean) · [Direct check](four_cross.py) · [Arithmetic lemmas](Collisions.lean) |
| [What do the gaps encode?](exception-code.md) | Two McMahon codes for any number of distinct exceptions. For four distinct exceptions with the repeated letter of interior rank, twelve calls suffice for every multiplicity. | [Direct and inverse algorithms](exception_code.py) · [Tests](exception_check.py) · [Lean arithmetic](GapCode.lean) · [Symbolic proof](isolated.py) |
| [Which fixed path bounds can be decided?](presburger.md) | Presburger formulas handle forward paths on definable input families and mixed paths with a bounded number of exceptions. The unrestricted inverse fails to preserve definability. | Hand proof and [finite checks](check_logic.py). |

Run `sh check.sh` from the repository root. The counterexample search uses Lean's native evaluator and reports `Lean.ofReduceBool`. The original linear theorem uses only standard Lean foundations. An additional slower test, `python3 -B BBWT/notes/period.py --direct 150`, compares the residue prediction to direct enumeration without using gap formulas.

The [symbolic checks](sharp.md#reproduction) use islpy. A separate Z3 check rederives the infinite four-call obstruction. The main check includes the first four-call example, the earlier lower-bound tests and the affine tests. These Python tests use only the standard library.
