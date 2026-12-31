# Minimal transversal failures and rare words · 31 December 2026

[Original 8b4ed35](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals) · [Later changes](https://github.com/stoniah/parry-string-attractors/commit/21af0b2f12bae8d936efd5bc16f9b67369f5bce4)

## Independent initial reviews

* The [statement-only pass](bas-blind.md) recovered the structure via a minimum-frequency anchor and a separate length argument. It supported the extrema and compressed criterion, conditional on the automaton convention.
* The [proof and cost pass](bas-proof.md) traces each dependency to frozen lines. The three basis theorems survive. A literal fixed-width translation of the rare comparison can fail. The original Python integers are exact.
* The [source pass](bas-priority.md) found the core frequency-drop observation and graph representation in prior work. It also distinguishes online selection of one attractor, automatic sequences, and suffixient sets from the arbitrary-input universal decision. A negative search does not establish priority.

## Adjudication

A failure is minimal under factor containment, using occurrence sets in the whole word for every subfactor. Given marks are a different problem. See the [detailed dependency table](bas-proof.md) for proof steps and the [previous audit](universal.md) for the universal parser.

| Claim | Mathematics and resources | Experiment and Lean | Priority, importance and action |
| --- | --- | --- | --- |
| `basis.md` Thm 1 | The two first-difference passes and equal-step windows cover all minimal failures, including overlapping copies. Linear time and space under dense integers or expected dictionary costs. Includes grouping and a shortest countercertificate. | Frozen checks below, including independently sorted suffixes. Lean leaves completeness, DC3 and extraction informal. | Medium. The new comparison is against enumeration of all minimal rare words and verification of supplied marks. Keep with the extrema. |
| Thm 2 | Ordered endpoints identify a word. Distinct members share at most one position. The length bound is sharp also for a shortest failure. No runtime claim. | Sharp examples and direct factors. `firstUncovered` and `endpoint` require the failed extension. `chainBudget` assumes the packing inequality. | High structural interest. No matching endpoint or extremal result located. Prepare with the hand argument. |
| Thm 3 | The twice-occurring letters cannot contribute loops. The matching walk construction covers small parameters separately and uses distinct directed pairs until saturation. | Frozen sharp instances through 100 plus larger graph sizes. `pairMonotone` proves only monotonicity. | Medium to high. Include with Thm 2. |
| `rare.md` criterion and graph | The padded-chain drops suffice. $O(e)$ on a topologically ordered, doubly padded graph with dense letters, suffix links and hard Weiner letters. Construction and annotation excluded. | Literal counts and independently minimized tries. No formal correspondence. | Credit the existing compressed representation. Keep the decision criterion and corrected arithmetic. |
| [Online draft](../Transversals/online.md) | The endpoint and chain results imply completeness of the left-context list. The total event count bounds heap work. A deterministic ordered-prefix version has linear space. Python uses expected dictionary costs and $O(n\log(n+2))$ space. | Incremental tests and independent group reconstruction below. Lean proves badness of the off-diagonal case under explicit occurrence hypotheses. | High interest if priority holds. Publish as a draft. The range reporting extension is a hand design without code. |
| [Stream draft](../Transversals/stream.md) | One drop per letter suffices. Deterministic one-pass records alone cost at least linear bits in alphabet size. Random access to frequencies permits logarithmic working bits for exact streams. | Direct coverage and frequency comparisons below. No formal lower bound or nesting theorem. | Promising separation with a narrow input model. Review the gap between bits and words and seek closer streaming precedents before submission. |

## Defects and attempted refutations

1. **Arithmetic qualification.** In `aaaabacada` all graph indices and the text length plus two fit in four bits. The product $4\cdot4$ wraps to zero. The [frozen probe](bas-proof.md) distinguishes the two arithmetic models. The revised graph implementation uses the one-drop test, avoiding products. A fresh pass checked the proposed max-drop versus minimum-frequency repair, then derived the simpler constant-drop condition. Tests deleting individual conditions fail on `aabb`, `aaba` and `aaaba`.
2. **Signed sum.** A separate reviewer derived the random-access improvement while attacking the lower bound. A fresh attack caught the need to keep the residual square when expanding the sum over actual records. Dropping it would give $-1$ on `aa` instead of zero. The published identity keeps it. The promise of complete, unduplicated records matters here. Reading a frequency list once before the stream still permits the lower bound.
3. **Dynamic scope.** An independent check of context changes confirmed that a strict shrink cannot put the old vertices in the diagonal class. A further pass checked light-to-heavy transitions and earliest-end reporting. The quadratic example changes minimality, even though its long factors stay bad. It excludes cheap explicit change reporting, leaving implicit indexes possible. The strongest unresolved implementation question is worst-case append latency. The current proof amortizes waiting-list activations and heap cleanup.

## Reproduction

Python 3.11.12 and Lean 4.19.0 (6caaee842e94). Run at the linked changes.

```sh
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 Transversals lean-toolchain | tar -xf - -C "$d"
(
  cd "$d"
  lean -t0 -DwarningAsError=true Transversals/Basis.lean
  python3 -B Transversals/basis_check.py --extended
  python3 -B Transversals/rare_check.py --extended
)
python3 -B Audit2026/context_groups.py
python3 -B Audit2026/repair_extrema.py
python3 -B Transversals/online_check.py --extended
lean -t0 -DwarningAsError=true Transversals/Online.lean
sh check.sh
```

* Frozen suite passed 142,418 words up to renaming through ten including empty, explicit selections through seven, 2,000 random words (seed 4589), six long cases and 26,443 graph decisions. The new graph test uses a literal reference through eight. The earlier graph suite passed again after the change.
* The independent [group oracle](context_groups.py) checked 142,417 nonempty words including candidate containment, the two-additions bound and witness positions. [Online tests](../Transversals/online_check.py) checked actual updates, scores and marks on that many words, frequency access, 1,000 random inputs and reversals (seed 61129), chain and context stress, 80,000 appends and six toggle phases for each walk size 3–13. The [replication oracle](repair_extrema.py) used seed 601301, 143,638 words and 1,804,637 shuffled records after replication, including direct transversals through eight. All passed, including the project suite. These checks do not prove the time bounds.
* Isolated builds of `Basis` (Std) and `Online` (implicit prelude) passed with warnings as errors. Six printed local results use only `propext`, `Quot.sound` and for some `Classical.choice`. No placeholders. Formalizing the classification and the nested-drop lemma would strengthen both new applications.
