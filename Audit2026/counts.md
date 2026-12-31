# Counting words on which every transversal works · 31 December 2026

[Frozen 8b4ed35](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals) · [Later correction, proofs and checks](https://github.com/stoniah/parry-string-attractors/commit/5b4e13fa626217b162ef64743f82a7e8ffca9b40)

We count words up to alphabet bijection, using all $k$ letters. For every selection of one occurrence of each letter, each nonempty factor must have a copy meeting the selection. The principal scientific result is how a grammar for that predicate leads to different asymptotics by alphabet parity. The [new draft](../Transversals/secondary.md) gives secondary terms for every fixed $k\ge4$. The five-letter coefficient involves the sum of reciprocal divisors of $n+1$. From seven letters on, the odd-alphabet secondary coefficient becomes constant. Even alphabets retain fluctuations.

## Initial reviews

* The [blind review](sh-blind.md) used the definitions, normal-form condition and target formulas, including the table. It derived coverage, a width argument and the leading contributions, then checked the small counts without the project generator.
* The [line-by-line review](sh-proof.md) checked both manuscripts and implementation costs. All positive-alphabet results survived. It found an empty-alphabet omission and an important distinction between checking a family and checking only an aggregate bound.
* The [primary-source pass](sh-priority.md) found the coverage reduction and ordered graph machinery in existing work. With a grammar assumption it independently derived the leading constants and a stack recurrence using contraction. It found no matching universal enumeration theorem. This search does not establish global priority.

## Decisions and dependencies

The [proof table](sh-proof.md) pins the original steps by section and line. The [structural review](universal.md) covers the common dependency on the universal grammar. Failure of its converse or uniqueness would affect the word counts even if all graph computations were correct.

| Claim | Mathematical and cost verdict | Evidence and Lean | Priority, importance and action |
| --- | --- | --- | --- |
| `counting.md` 5–34, binary and ternary counts | Pass for positive $k$. The separation by singleton counts respects renaming. Binary uses $O(\sqrt N)$ and ternary $O_\epsilon(N^{1/2+\epsilon})$ arithmetic operations, $N=n+1$. | Independent histograms through adjusted lengths 1500 and 700. No exact count proof in Lean. | Moderate interest. The divisor identity follows quickly given classification. Include with the grammar. |
| `counting.md` 36–110, fixed-$k$ leading terms | Pass. Reserving a terminal multiplier chain permits paths entering midway. The independent width proof gives an alternative for lower-order shapes. No growing-alphabet estimate. | Explicit leading families and coefficient checks. Asymptotics informal. | High interest conditional on grammar priority. Prepare with the structural theorem. |
| `shapes.md` 5–29, polynomial representation | Pass with the empty case restored. Traversal preserves order, sharing and multiplicities. Histograms enumerate assignments and their cost depends on $k$ and the cutoff. | Two topological enumerators. [Ranked.lean](../Transversals/Ranked.lean) checks unfolded injectivity under rank hypotheses. | A direct consequence of the normal form. Keep as a lemma. |
| `shapes.md` 31–68, four letters | All 44 entries and total multiplicity 232 confirmed. The evaluator costs $O_\epsilon(N^{1/2+\epsilon})$ arithmetic operations and a bounded number of $O(\log N)$-bit integers. This is measured in numeric $N$. | Independent multilinear fingerprints and each row through $N=250$. Formula and analysis remain hand proofs. | Moderate interest. The multiplicities and parity cancellation matter. The divisor estimates are classical. |
| [Shape recurrence](../Transversals/sources.md) | Contract marked chains and apply source inclusion–exclusion to labelled contracted graphs. Ordered reachability gives rigidity. $O(K^3)$ integer operations and $O(K^2)$ integer cells for one weight. | Independent stack counts through nine and weighted graph counts through six. No formal enumeration. | Useful algorithm. Source counting and relaxed-tree techniques have precedents. Include as an application. |
| [Even refinement](sh-even.md) | A fresh attack checked linear and star multiplicities. The two uniform coefficient-two graphs restore the missing divisor two exactly. Partial summation gives the claimed remainder. | Finite checks through eight letters. Analytic steps informal. | High interest as a generalization of the four-letter observation. Prepare as a draft with all assumptions. |
| [Odd refinement](sh-odd.md) | A separate fresh attack checked saturation, mixed supports and the exceptional convolution. Weighted tails ensure an absolute error tending to zero after normalization. | Shape checks through seven letters and double-product tests. Analytic steps informal. | High interest as a change of behavior at five letters. Credit the [classical sum of two products problem](https://doi.org/10.1112/plms/s2-31.1.123). |

## Objections ranked by consequence

1. **Formal dependency.** The most consequential missing formal step is passage from literal coverage to the canonical ranked grammar, especially the tie between equally frequent additions. Frozen `Coverage.lean` proves local statements about coverage, extensions and bridges. The new `Ranked.unique` proves equality of two unfolded separator trees spelling the same word if the same rank function strictly increases from each root to all letters in its gaps. The proof splits at the first minimum and recovers the number of copies. That rank premise, existence, recovery of shared vertices by letter and counting are still hand arguments. No full theorem is advertised as formal.
2. **Uniformity and priority.** The odd estimate needs an absolute little-oh even when the reciprocal divisor sum is large. The manuscript uses the spacing of primes in two residues modulo six. The independent check bounds a tilted divisor sum instead. The direct [comparison](sh-priority.md) covers grammar and enumeration antecedents. Additional searches included the initial sequence through 19691, inclusion–exclusion for labelled acyclic digraphs, mixed arities and additive divisor sums. [Graph Enumeration, §6.8.1](https://web.mat.upc.edu/marc.noy/uploads/2013/05/enhandbook-419-458.pdf#page=31) supplies the source recurrence. [The additive divisor survey, equation 3](https://encyclopediaofmath.org/wiki/Additive_divisor_problem) identifies the classical arithmetic problem. We found no prior transfer of these secondary coefficients to the present word class. A further literature review before submission should look for the grammar under different names.
3. **Boundary and tests.** At the frozen revision `counts(0,0)[0]` returned zero despite vacuous acceptance. Restoring one empty shape exposed the negative-cutoff case `lengths((),-1)`. Both are now fixed. A fresh pass checked limits from −10 through 20, normalization and polynomial 1, plus 32 unchanged positive-alphabet histograms. No positive-alphabet formula changed. The original four- and five-letter check at large cutoffs only required a total at least as large as the proposed families. The new test spells the witnesses individually.

## Reproduction

Python 3.11.12, Lean 4.19.0 (6caaee842e94), Node 26.0.0 for the optional stack comparison. Run from the revision with changes.

```sh
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 Transversals Sturmian PeriodDoubling/factors.py lean-toolchain | tar -xf - -C "$d"
(
  cd "$d"
  lean -t0 -DwarningAsError=true Transversals/Coverage.lean
  python3 -B Transversals/normal_check.py --extended
  python3 -B Transversals/check.py --extended
  python3 -B -m Transversals.shapes
)
lean -t0 -DwarningAsError=true Transversals/Ranked.lean
for t in shape_blind shape_audit shape_mutants shape_stress; do
  PYTHONPATH=. python3 -B "Audit2026/$t.py"
done
python3 -B Transversals/shape_check.py --extended
sh check.sh
```

The original suite and revised project checks passed. The [blind oracle](shape_blind.py) compared direct coverage through ten and the [proof oracle](shape_audit.py) enumerated transversals on 26,442 words through nine. Both reproduced the small graph counts. The [mutation run](shape_mutants.py) tested seven weights on 3,718,239 topological configurations including empty. Five recurrence mutations failed by size two. Counting duplicate child references once also fails at two. Omitting square subtraction fails at nine in the hyperbola count.

[Stress tests](shape_stress.py) used seed 61174 for 500 shared grammars up to length 85, reversals, renamings and replacements. There were 413 actual changes and 116 accepted replacement outputs including unchanged inputs. Direct and oriented double-product counts agreed on 156 sizes through 10080. The [shape profiles](../Transversals/shape_check.py) checked all 3,310,255 shapes at size eight, including the four weights and the selected linear and star forms. These are finite checks. Isolated Lean builds reported only `propext`, `Quot.sound` and for some coverage results `Classical.choice`. The first reconstruction build failed on a list membership coercion. The corrected proof supplies it explicitly and prints no placeholder axiom.
