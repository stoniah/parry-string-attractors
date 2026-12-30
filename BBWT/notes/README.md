# Follow-up results on BBWT

Research drafts developed with OpenAI Codex. These follow the [linear theorem](../README.md). See the [research log](../../RESEARCH.md) for active questions and evidence about priority.

| Question | Finding | Verification |
| --- | --- | --- |
| [Are two transforms enough for ternary lexicographic descent?](descent.md) | No. A 26-letter example needs exactly three. An elementary periodicity argument gives infinitely many such examples. | [Lean](Descent.lean) and [Python](descent.py) for the finite case. [Residue calculation](period.py) and [gap tests](check_period.py) for the extension. |
| [How far apart are words with two exceptional letters?](two-exceptions.md) | With rotations free, the exact forward diameter is zero, one or two according to the order type and length. | Hand proof and [all-cut checks](two_exceptions.py). |
| [What changes with three exceptional letters?](four-steps.md) | At most five forward calls. Four suffice for nine order types. Exact diameter for $a b^k c d$. | [Gap lemma](three-exceptions.md), [symbolic proof](four_steps.py) and [direct computation](four_finite.py). |
| [Which fixed path bounds can be decided?](presburger.md) | Presburger formulas handle forward paths on definable input families and mixed paths with a bounded number of exceptions. The unrestricted inverse fails to preserve definability. | Hand proof and [finite checks](check_logic.py). |

Run `sh check.sh` from the repository root. The counterexample search uses Lean's native evaluator and reports `Lean.ofReduceBool`. The original linear theorem uses only standard Lean foundations. An additional slower test, `python3 -B BBWT/notes/period.py --direct 150`, compares the residue prediction to direct enumeration without using gap formulas.

The [original six-call proof](three-exceptions.md#4-reproduction) and the [improved bounds](four-steps.md#reproduction-and-limits) use islpy and run separately. The main check includes the first four-call obstruction, the earlier lower-bound tests and the affine tests. These Python tests use only the standard library.
