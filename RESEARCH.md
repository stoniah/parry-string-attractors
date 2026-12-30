# Stringology research log

[Results and proofs](README.md) · [Dated entries](research/log/)

This project studies combinatorics on words, compression and string algorithms. The notes are research drafts. The history below separates the evidence for correctness from the evidence about who obtained a result first. A successful search for related work can reveal prior results. A search that finds nothing cannot establish priority.

## Research threads

| Thread | Current evidence | Next question |
| --- | --- | --- |
| [Forward-only BBWT diameter](BBWT/notes/two-exceptions.md) | Exact for two exceptions. [Sharp worst-case formula for three](BBWT/notes/sharp.md), always at most four. The [general linear theorem](BBWT/README.md) permits inverse steps. | Can four exceptions force five moves? Can the four-call obstruction for three exceptions be proved by hand? |
| [Ternary descent](BBWT/notes/descent.md) | A two-step obstruction, with an explicit three-step path and infinitely many examples. | Is three a universal bound for strict descent, or can one force a fourth move? |
| [Logical descriptions of BBWT](BBWT/notes/presburger.md) | Forward closure, an obstruction to inverse closure, and decidability for fixed move budgets with bounded exceptions. | The [affine gap lemma](BBWT/notes/three-exceptions.md) gives explicit formulas. Can an independent certificate checker verify the integer-set inclusions? |
| [Zheng's auxiliary graph](https://doi.org/10.5281/zenodo.25117531) | An absolute bound on distance to an exposed vertex remains unresolved here. The linear construction bypasses this graph. | Check whether any vertex needs more than one edge, including all marked cuts and both directions. |
| [String attractors](two-marks.md) | Optimal positions for all prefixes in the binary non-simple Parry family. An internal factor can need three marks. | [Finite search](research/experiments/parry_factors.py) found three marks sufficient through length 50 for $p\le6$. Can one construct simultaneous witnesses under unequal block lengths? |
| [Period-doubling prefixes](PeriodDoubling/README.md) | Six-row formula for all smallest pairs. [Lean proof](PeriodDoubling.lean) and exact agreement with the known automaton. | Is there a comparable formula for bidirectional macro schemes? |
| [Period-doubling factors](PeriodDoubling/factors.md) | [Lean proof](PeriodDoubling/Factors.lean) of a sharp three-mark bound, including simultaneous endpoint deletions. Four exceptional words determine the size at every scale. At most 44 minimum pairs. | Does simultaneous coverage extend to variable-length Parry substitutions? |
| [Counting minimum triples](PeriodDoubling/triples.md) | The first count conjecture holds. Four exact counts, extension of attractors and a unique maximizer per dyadic length block. [364-state proof](PeriodDoubling/triple_counts.py). | The [arbitrary-flank extension](PeriodDoubling/flanks.md) supplies the lower extrema. Can the exact counts be simplified? |
| [Arbitrary flanks](PeriodDoubling/flanks.md) | [Exact algorithm](PeriodDoubling/flanks.py), unique minimum at each core, and a uniform leading term proportional to the total flank length. | [Exact additivity](PeriodDoubling/interaction.md) holds in rows 1 and 3. |
| [Two-end interaction](PeriodDoubling/interaction.md) | Classified all profiles involving both ends and counted them exactly. [Finite proof](PeriodDoubling/interaction.py) and [Lean lemmas](PeriodDoubling/Interaction.lean). | What is the largest possible correction at fixed total extension length? Is a balanced split optimal? |
| Open-problem search | New directions can begin independently of BBWT. | Look for explicit questions in current papers on compression measures, Lyndon factorization and repetitive strings. Record the exact formulation and existing bounds before attacking one. |

## Sessions

* [30 December 2026](research/log/2026-12-30.md) · Earlier work, periodicity, bounded paths, sharp forward bounds for two and three exceptions, the period-doubling prefix formula, the sharp three-mark theorem for arbitrary factors and exact triple counting with upper and lower extrema. The next entry resolves two-end interaction and tests internal Parry factors.

## Keeping the record

Append an entry for each session, including sessions that close a line of inquiry or produce only a counterexample to an attempted lemma. Give the time and zone, problem and source, attempts, decisions and reasons, reproducible evidence, unresolved assumptions, priority search and next test. Distinguish derived results from earlier ones. Record corrections alongside the original claims and link superseding work. Commit history identifies the revision for each entry.
