# Binary Parry attractors · 31 December 2026

[Frozen revision](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [Proof and implementation audit](pa-proof.md) · [Prior work](pa-priority.md) · [Repairs, tests and pair counting](https://github.com/stoniah/parry-string-attractors/commit/e3181a3f2d5b9640df0b2b9c78cf3b98600e75a5)

**Revise and submit the prefix and factor results together after a final source check.** The binary prefix result is the strongest formally established claim. The first occurrence of three-mark factors after arbitrarily many initial Sturmian substitutions may have more mathematical interest. The original upper bound had a local proof error. An alternative occurrence fixes it. I would keep the [compressed pair algorithm](../Parry/pair-cells.md) as a separate draft until its complexity is independently compared with general enumeration algorithms.

The reviewed sources were unchanged between the frozen revision and [2be78e5](https://github.com/stoniah/parry-string-attractors/tree/2be78e5a8995b82cf5a1c5ef9411dc5b36e27f96). All coordinates are one-based in the manuscripts. In $X_i=\varphi_i(X_{i+1})$, zero and one expand to $0^{p_i}1$ and $0^{q_i}1$ with $p_i>q_i\ge1$. The order of composition matters. The separate reviews used model instances and are internal to this project.

## Separate first verdicts

* The statement-only reviewer derived both prefix intervals, the switch obstruction, the direct lower witnesses, the length recurrence and a node interpretation of the one-map test. At $p=2q+3$ an initial suspicion of an overlap vanished on counting the two inclusive pieces. Their lengths sum to $p$, leaving no common zero. This pass did not establish the full shortest-word exclusion argument or the three-mark algorithm.
* The [proof reviewer](pa-proof.md) checked those exclusions and the actual algorithms. The main defect is the three-ones stopping case. A separate test generator had incorrect tiny parameter cases. Both are recorded below.
* The [source review](pa-priority.md) found that the first interval with **constant** parameters follows by a short extension of [Dvořáková and Moravcová, Lemma 41 and Theorem 42, p. 25](https://arxiv.org/pdf/2511.00650#page=25). The second interval likewise follows by periodicity once its pair works at the switch. The new proof obligations include that switch, the shifted pairs, exact failure outside the ranges and the arbitrary directive.
* A fresh reviewer checked the stopping repair and attacked the gap reduction. Extreme offsets and a possible overlap suffice as representatives for existence. They need not enumerate all pairs. In the tight image of `001` at $(4,1)$, positions 7 and 10 work and use an interior zero offset 2 outside the overlap. The counting algorithm retains every cell. That review also yielded the fixed-end injection.

## Claims and dependencies

The [line references and checks](pa-proof.md) use the original tree. Here $N$ is explicit word length, $m$ the number of ones for the new algorithm, and $d$ the number of initial unit differences.

| Exact claim | Mathematical verdict and dependencies | Resource verdict | Experimental evidence | Lean coverage | Originality and importance |
|---|---|---|---|---|---|
| [Prefixes](../two-marks.md), size one through the first long run, two thereafter, both families of pairs | Defensible for every varying directive. Requires the common prefix and suffix identities, induction in the two intervals and the alphabet lower bound. | $O(\log(2N))$ parameter accesses and arithmetic operations, constant working integers. | Independent prefix and shift checks below. | End to end for minimum and positions. | The second range at its left boundary and varying directives extend the known iterate formula. High confidence, narrower priority. |
| Exact common length $T_n$ at levels $n\ge2$ | The two specified pairs fail on opposite sides by the forced mismatch. Other choices overlap more widely. | Same arithmetic model. | Switch checks and alternate-pair control. | `onlyOverlap` plus both failure theorems. | Useful refinement of a constructive answer. |
| [Three shared marks](../Parry/factors.md) and ordinary worst case | Defensible with the repair. Projection, stopping cases and contraction give the upper bound. Unique disjoint pieces survive earlier maps. All-unit case follows from existing Sturmian work. | $O(N)$ time and space on an explicit promised factor, without directive access. | Exhaustive directive union, mixed windows and shared-trim oracle. | Gap-coordinate induction step only. | Strong structural distinction between internal factors and prefixes. |
| [First non-unit map](../Parry/shortest.md), all shortest examples | Three branches with first threshold $2q+3$. Depends on disjoint or incompatible hits, short codes and the repaired upper bound. | Constant arithmetic for length given two levels, linear spelling cost. | 45,145 original parameter/factor cases and separate language enumeration. | Hand proof. | Specific new candidate. Include with the delayed result. |
| [Delayed case](../Parry/delayed.md), all shortest examples | First threshold changes to $2q+2$. Projection, one-sided certificates, exclusion of shorter parents, and strict length comparison are all needed. | $O(d)$ arithmetic, constant working integers given indexed parameters. Spelling is linear in output. | 29,693 original cases and independent one- and two-level checks. | Conditional local hits and length lemmas. | Especially informative since a two-mark parent can lose its pair immediately. |
| One-map test for mixed parents without `11` | Equivalent via opposite-letter neighbor hits. For `010` invoke the two-ones base case. | A characterization. The enumerator has no claimed fast query time. | Both directions and constructive mutants below. | No full formal equivalence. | General criterion outside the directive family. Related [iterated result](sturmian.md) reviewed separately. |
| [Pair cells, Thms 1–3](../Parry/pair-cells.md) | Threshold rounding, fixed occurrence classes, and a bound on code diversity give the algorithm. Three affine regions apply to tight images. Monotonicity of counts assumes fixed flanks and mixed complete code. | $O(m^2)$ time, $O(m\log(2m))$ words, independent of expanded length in the index-operation model. Eight sample counts for a tight image signature. | Literal counts, reflected witnesses, large parameters and monotonicity checks. | All-padding equivalence in coordinates. | Potentially useful compressed enumeration. Shortest representatives and the diversity bound have clear precedents. No optimality claim. |

## Ranked objections

1. **Original false inference.** In [the stopping case](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Parry/factors.md#L86), the suffix `01` of `101001` has only its initial zero marked. This is forbidden by the stronger induction invariant. Copy it to positions 2–3. In general with at most one leading zero, the marked second one has enough room on both sides after either trim. With two or more, the last leading zero is a valid hit. Without this correction the derivation of the general upper bound and both shortest classifications was incomplete. The marks themselves are unchanged.
2. **Remaining formal risk.** A verified conversion from a word to the gap array and an induction including all stopping cases would close the largest outstanding gap. The Lean proof of the prefix theorem is independent of it.
3. **Priority.** The [2025 thesis record](https://tigr.fjfi.cvut.cz/?loc=absolventi) and broad seminar wording need resolution before a strong novelty claim. Existing results already cover ordinary all-unit factors. The paper's special-prefix result does not by itself settle all lengths. We found no evidence resolving precedence worldwide.
4. **Test scope.** The original `exact_language(1,4)` and `(2,4)` returned empty sets. At `(3,2)` it admitted `000`. The repaired base takes prefixes and excludes the impossible triple. The published ranges did not use those defective cases.

## Formal audit and reproduction

Python 3.11.12 and Lean 4.19.0 (6caaee842e94). Run from the revision containing this review. The original tests need the period-doubling pair helper. Omitting it caused an import failure in the first isolated run. The commands include that dependency.

~~~sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 TwoMarks.lean Audit.lean verify.py Parry PeriodDoubling/factors.py | tar -xf - -C "$d"
(
    cd "$d"
    export LEAN_PATH=.
    lean -t0 -DwarningAsError=true -o TwoMarks.olean TwoMarks.lean
    lean -t0 -DwarningAsError=true Audit.lean
    lean -t0 -DwarningAsError=true -o Parry/GapLift.olean Parry/GapLift.lean
    lean -t0 -DwarningAsError=true Parry/Delayed.lean
    python3 -B verify.py
    for f in factors shortest delayed
    do
        python3 -B "Parry/$f.py" --extended
    done
)
lean -DwarningAsError=true Parry/PairCells.lean
python3 -B Audit2026/pa_blind.py
python3 -B Audit2026/pa_blind_lift.py
python3 -B Parry/factors.py --extended
python3 -B Parry/pair_check.py --extended
sh check.sh
~~~

* [TwoMarks](../TwoMarks.lean), [GapLift](../Parry/GapLift.lean) and [PairCells](../Parry/PairCells.lean) import Std. [Audit](../Audit.lean) imports TwoMarks and [Delayed](../Parry/Delayed.lean) imports GapLift. No project axioms or proof placeholders were found in these files. All 22 queried axiom reports across these checks use only subsets of `propext`, `Classical.choice` and `Quot.sound`. `Minimum` counts a list, equivalent to sets since duplicate positions can be removed. `substitutionTheorem` uses the letter indexed by $i$ in iterate $i$, and length growth plus `parryLimit` remove the lookup fallback. `literalBlocks` and `limitPrefix` connect the varying word to the recursion. Levels for the mark formulas are shifted by one. `lift` assumes `Window` and `Shared`. `liftHit` assumes an already certified occurrence. The new `sufficient` assumes gap capacities, and `third` checks just the repaired arithmetic split.
* [Independent tests](pa_blind.py), seed 170291, used literal overlapping occurrence unions. Once both image blocks exceed or equal the length bound, windows occur in images of `00`, `01` or `10`. All three occur in every tail. This provided 120,138 factor/directive cases through the first obstruction for 45 direct and 49 delayed specifications, maximum length 101, including 27,722 simultaneous-trim checks. Separately 14,940 prefix/directive cases at 507 levels, 595 short mixed parents and 90 random longer parents passed. The original prefix verifier covered 10,800 constant, 200,771 four-level and 2,880 longer cases. The original and repaired extended construction checks both gave 35,081 distinct words, 420 lifted witnesses and 120 longer windows.
* The [constructive lift oracle](pa_blind_lift.py) passed 26,682 lifts from 8,894 oriented certificates over 1,580 parents. Omitting the endpoint adjustment fails six times, first at `01` with $u=2$ where marks 1 and 5 in `00101` miss `010`. This breaks only the mutant. The original delayed tests covered 4,162 parents through length 15 and 7,502 lifts. Their ordinary pair helper is shared with the direct classification.
* The [new checks](../Parry/pair_check.py) compared exact counts and example membership with literal supports on 30,180 clipped inputs and 1,026 tight images, plus the displayed separators. Seed 774901 gave 80 monotonicity chains. Eighteen tests with 41-digit $p$ compared the index with affine interpolation. Finite tests establish no asymptotic running time.
