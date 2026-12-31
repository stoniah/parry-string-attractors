# Edge occurrence audit · 31 December 2026

[Original 8b4ed35](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals/containment.md) · [Clarifications, inverse bounds and weighted queries](https://github.com/stoniah/parry-string-attractors/commit/a202aa92e3de3cdd8878087c11fcd0b9ab6d98f5)

**Retain the original arithmetic theorem.** The [blind derivation](oc-blind.md) and [dependency and cost ledger](oc-proof.md) agree on the circuit and link recovery. The inherited block argument works at the first enclosing vertex with a successor. Added the missing detail and changed the indicator bound to padded length times edges, necessary at empty text with a selected sentinel. The blind review's upward closure assertion fails on `0101`. The actual filter needs only that every bad word contains a minimal bad word and the [local flag test](compact.md) is exact on words with good proper factors. It passes.

| Claim | Mathematics | Resources | Tests | Lean | Originality and significance |
| --- | --- | --- | --- | --- | --- |
| Four transforms | Supported by independent recurrences | Linear arithmetic and cells with links | Literal matrices below | None for circuit | [Prior art](oc-priority.md). Inversion follows from monotone triangularity. Lead with the addition circuit |
| Recovery and all minimal failure descriptors | Supported under promised graph | Linear expected with expected constant dictionary cost or deterministic log overhead, linear space. Python circuit uses dictionaries | All placements and mutations | Only local flag arithmetic | Encoding established. Bare preprocessing and filtering worth retaining |
| [Inverse growth](../Transversals/inverse.md) | [Both signs and column norm](oc-fresh.md), [binary attack](oc-binary.md) pass | Constant words via modular evaluation for polynomial inputs | Independent substitutions and constructions | Five local lemmas | No exact precedent located. Strongest structural result. Develop for submission |
| [Weighted intervals](../Transversals/weighted.md) | [Independent recurrence](oc-query.md) and [implementation review](oc-impl.md) support | Deterministic edge-log-edge preprocessing and space, log-length times log-edge queries | Direct intervals and arc prefixes | Informal | [Comparison](oc-query-prior.md). Label shifts established. Retain the compressed weighted tradeoff only |

Main residual risk is priority for a combination of known compressed navigation techniques. Check for an earlier weighted arc construction. For correctness the largest formal gap is connecting actual automaton paths to emissions and end-position classes. The implementation uses one correction per positive prefix instead of two sequence records. A nonroot shift preserves the arc length and drops exactly the candidate at its first cell. A root shift removes the whole first cell. Tree potentials are separately scheduled at maximum depth, avoiding any assumption that minimum-depth arc ordering alone computes the potentials.

## Reproduction

Python 3.11.12 and Lean 4.19.0. All passed.

```sh
python3 -B Transversals/containment_check.py --extended
python3 -B Audit2026/oc_links.py
python3 -B Audit2026/occurrences.py --extended
python3 -B Audit2026/mirror.py
lean -t0 -DwarningAsError=true Transversals/Inverse.lean
sh check.sh
```

The original export reproduced 142,418 words and depth-60 examples. Seed 761147 gave 5,408 graphs, 58,343 placements and all three mutants detected. Seed 4891 plus the end-set builder tested 26,923 words, 5,536 matrices by independent substitution, 1,471,312 intervals, reversal with relabeling, 30 signed constructions and 600 compressed queries. A separate suffix scan gave binary entries −2 through −64 at doubling scales. These finite checks provide no asymptotic evidence. The standalone clean Lean build imports Std, uses only propext and Quot.sound, and covers interval intersection, consecutiveness, counting under a single-block hypothesis and minimal superinterval intersection. The bounds and binary construction remain hand proofs.
