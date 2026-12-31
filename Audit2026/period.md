# Period-doubling prefixes, arbitrary factors and the distribution of optimal pairs

31 December 2026 UTC+05 · [Frozen source](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/PeriodDoubling) · [Formal extension and new counts](https://github.com/stoniah/parry-string-attractors/commit/62b37dbc496e72ae2a9bab3f8ff034fdbbbe4ceb) · [Line-by-line dependency audit](pd-proof.md) · [Primary sources](pd-priority.md)

**Recommendation.** Lead with arbitrary factors. The sharp shared three-mark theorem, four exceptional seeds and the 44-pair extremum survived this audit. The [distribution and sliding-window result](../PeriodDoubling/spectrum.md) adds explicit counts for all 27 possible bins and locates windows needing three marks. Present the six prefix rows as an evaluation of a previously published automaton. This audit does not cover the separate triple-count, flank or interaction drafts.

## Independent opening judgments

* **Statement first.** Without the manuscript proofs or implementations, the first reader derived parity by neighborhoods of actual factors. An odd zero mark and a one mark cannot cover all the tests of length at most five with their two nine-letter neighborhoods. A factor at the beginning can be embedded later to supply a left context. Projection then gives the two flags, with `000` forcing a marked center for the projected singleton one. The independent enumeration found the 44-pair case, with next value 40. The reviewer recovered the four exceptional rows, the margin counts and both prefix recurrences.
* **Manuscript.** The [proof reviewer](pd-proof.md) accepted both manuscripts subject to the finite lemma and arithmetic model. The short branch does construct the whole input at lengths below 32. The docstring now gives the actual 32-letter cap. Example starts omitted from a particular finite assertion were checked separately. No wrong answer was reproduced on valid input.
* **Sources.** The [source reviewer](pd-priority.md) extracted the six rows by removing loops from the known 14-state automaton. I independently counted 31 accepting paths after loop removal, including 19 ending at state 4 and six at state 9. The printed split in Schaeffer–Shallit Theorem 4 fails at $n=12,i=3$. The claimed one-based pair $(3,6)$ misses the unique `10100` at 8–12. The all-pairs automaton is unaffected.
* **New results.** A separate reader derived the signed alternating sum, the four seed offsets in each block type and the two block counts for the zero bin. That pass checked the initial projection predicate. The later `trims` equivalence closes the gap between that predicate and four explicit trimmed tests. A second implementation checked the histogram by substitution of full blocks, without using projection for expected values.

## Verdicts and dependencies

The [companion review](pd-proof.md) traces the original arguments to source lines, including seed alignment, the finite certificate, public functions and the binary automaton comparison. The resource column counts arithmetic on words holding endpoints and constant-factor intermediates, with bit length, shifts and division available. Python has additional bit costs.

| Result | Mathematical verdict and dependency | Time and space | Experiment | Lean coverage | Originality | Importance and action |
|---|---|---|---|---|---|---|
| Prefix formula and six-way coincidence | Pass. Even-mark lemma plus paired halving and the length-15 base. | Constant arithmetic and output via six rows. | All prefixes 2–257 and all 82 product states. | All increasing pairs and minimum size, count corollary informal. | Prior predicate. Short extraction from existing code. | Supporting result. Narrow the novelty claim. |
| Common three marks | Pass. Short parity fillings and upward lifting, sharp by three disjoint supports. | A short base witness can be scaled by halving in logarithmic steps. | 153 parity fillings, 835 actual factors through 32. | `sharedThree`, `three`, `sharp`. | Prior generic finite bound and decidability, no sharp common bound found. | High. Retain. |
| Four seeds and 44 | Pass given finite table. Needs parity, two-way projection, residue recovery and forced exterior bits. | Constant bounded queries on coordinates, including a triple if needed. | 2,765 endpoint tests plus 10,408 direct projections. | New one-step equivalence. Classification and maximum informal. | Strong candidate beyond decision machinery. | High. Submit with the table checker. |
| Counts of distinct exceptional words | Pass. Requires injectivity, not just seed coverage. Parity excludes adjacent competing seeds. | Three tent evaluations. Spelling answers costs output length. | 13,067 distinct factors through 128. | Informal after projection. | Regular counting is available. Exact tents require more. | Medium. Retain. |
| Pair distributions and rare values | Pass given one-step equivalence and finite histograms. The starting phase recovers the reduced word, and vice versa with the phase supplied. | Fixed tables, at most four phase ranges. Constant arithmetic. | 112 direct histograms, 658 extrapolations and a second 54-length comparison. | No formal iteration or enumeration. | Individual frequencies known. The pair spectrum uses the projection. | Strong consequence. Include with the classification. |
| Runs of starts and discrepancy | Pass. Two substituted block types have a common proper prefix. The seed placements give the exact runs, and the known digit law gives discrepancy. | At most 128 pieces per type. Prefix counts logarithmic in full blocks, constant working words. | Direct position and mask checks, $2^{20}$ digit sums. | Hand proof. | General digit identity and individual return words have precedents. | Medium for explicit locations. Keep limits as a corollary. |

### Strongest objections

1. **High, priority.** The old arbitrary-prefix relation and the short path extraction rule out treating the rows alone as a major independent result. The useful distinction is a theorem for every starting position. A previous all-factor classification or an equivalent computation would change that assessment.
2. **Medium, finite dependence.** The new Lean theorem makes the projection independent of the Python length-32 parity table. The four-seed classification, 44 and support table still require the finite enumeration. A kernel-checked certificate for all reduced words and flags would remove the principal remaining computational dependency. The distribution algorithm can count shared pairs directly without assuming the four seeds. The specific zero-bin interpretation uses the three-mark theorem, and the run formulas use the seeds.
3. **Boundary traps.** Shortening the uniform projection threshold to 31 fails at $D[17..47]$, where the relative pair $(5,10)$ has odd first absolute mark. Removing one deletion gives the length-35 counterexamples in the companion review. A preliminary range for 40 pairs began at $31h-1$. Direct checking refuted it at $n=29$ already. The untrimmed 29-letter case and both single-trim 30-letter cases move the first length to $30h-1$. The regression table checks each reduced state. These are failed variants, not errors in the frozen factor theorem.

## Lean scope

The chain is `Std` → `TwoMarks` → `PeriodDoubling` → `PeriodDoubling.Factors` → new [`PeriodDoubling.Projection`](../PeriodDoubling/Projection.lean). Offsets are zero-based, marks one-based. The original `characterize` assumes length at least two and increasing marks. Its target is a six-seed recursive window test. `minimumTwo` gives existence and minimality for lists. `Shared` requires the replacement copy to avoid each extreme avoided by the input occurrence. This is equivalent to shared coverage by taking the smallest allowed trim containing the input. Repeated marks in a length-three list can be dropped.

New `halving` quantifies over the interval $(l,r]$ with $l+32\le r$, two propositions enabling endpoint deletions and two absolute marks. It proves exact equivalence with even marks and the corresponding parent predicate. The flags grow by $l\bmod2=1$ and $r\bmod2=0$ respectively. `AllTrims` imposes hits without separately requiring distinct in-range marks. The two singleton tests force both conditions on these nonunary intervals. An aligned prefix of length 15 and the missing test `00100` supply the earlier local parity lemma. `prepare` moves a singleton one to the interior to permit both padding zeros. `phase` locks alignment and `projectPair` and `liftPair` handle the directions separately. `trims` proves equivalence to the four explicit tests. None of these takes the conjectured classification as a hypothesis.

All printed axiom reports for the main statements use only propext, Classical.choice and Quot.sound. No added axioms, placeholders or native decision shortcuts. Finite base cases use kernel reduction. Builds used Lean 4.19.0 (6caaee842e94), CPython 3.11.12 and enabled assertions.

## Reproduction

Run from the reporting revision. The isolated extraction includes the original Python helper omitted by a directory-only copy. The last Lean file and the two independent test drivers are additions.

~~~sh
set -eu
d=$(mktemp -d)
base=8b4ed35e61150421ddb1f35dd9f5d742b9e74452
fix=62b37dbc496e72ae2a9bab3f8ff034fdbbbe4ceb
git archive "$base" TwoMarks.lean PeriodDoubling.lean PeriodDoubling lean-toolchain research/experiments/period_doubling.py | tar -xf - -C "$d"
git archive "$fix" PeriodDoubling/Projection.lean Audit2026/pd_oracle.py | tar -xf - -C "$d"
(
  cd "$d"
  export LEAN_PATH=.
  for f in TwoMarks PeriodDoubling PeriodDoubling/Factors PeriodDoubling/Projection
  do lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
  curl -fsSL https://raw.githubusercontent.com/hdbn/allstringattractors/e15f617ce4ab9d74aea3cbd2c7ebcbcc57def8b3/automata/pdfa2.txt -o pdfa2.txt
  python3 -B PeriodDoubling/check.py --walnut pdfa2.txt
  python3 -B PeriodDoubling/factors.py --independent --through 128
  PYTHONPATH=. python3 -B Audit2026/pd_oracle.py --deep --baseline-only
)
PYTHONPATH=. python3 -B Audit2026/pd_oracle.py --deep
PYTHONPATH=. python3 -B Audit2026/pd_starts.py
python3 -B PeriodDoubling/spectrum.py
sh check.sh
~~~

[First oracle](pd_oracle.py), seed 926107, enumerated 12,875 distinct words through 127, 835 shared checks and 48 larger starts. Omitting both trims changed 656 pair sets and 20 minimum sizes. Assuming equal word frequencies failed at 109 lengths. Extrapolation from small direct histograms through scale $2^{512}$ tests algebraic consistency, without expanding enormous inputs.

[Second oracle](pd_starts.py), seed 3979, represented each position by a bit set of all unordered pairs containing it. It checked the two blocks at 54 lengths, 3,931 distinct words, 432 additional starts and the first $2^{20}$ digit sums. Reversing the digit sign failed 1,161 bin tests, swapping block weights failed all 54 histograms and swapping the last two tent coefficients failed 13 lengths. The automaton comparison checks the published file including its digest. It does not regenerate the machine in Walnut. The full project suite passed. The added final explicit trim wrapper and rare-entry assertions were also run separately.
