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
| [Binary non-simple Parry words](two-marks.md) | Optimal marks for every prefix. [Three marks for all factors](Parry/factors.md), with the exact worst case across varying substitutions. [Lean for the recursive step](Parry/GapLift.lean). | Can the gap argument handle simple Parry substitutions whose second image has no final one? |
| [Shortest three-mark factors](Parry/shortest.md) | [Exact shortest length and all examples at arbitrary depth](Parry/delayed.md). [Lean lemmas](Parry/Delayed.lean) and [checks](Parry/delayed.py). | Which factors at later lengths require three marks? |
| [Pairs under Sturmian substitutions](Sturmian/tight.md) | Pair existence stabilizes after one shortest expansion. [Exact counts](Sturmian/tight.py) for arbitrary depth. | Can neighbor conditions classify partially padded images of unbalanced words too? |
| [All smallest attractors of Sturmian factors](Sturmian/README.md) | Uniform recursion with 25 states per level. [Direct indexing](Sturmian/pairs.py) for any standard-word interval and [comparison with the Fibonacci automaton](Sturmian/walnut.py). | The [closed formula](Sturmian/complete.md) and [binary maximum](Sturmian/extrema.md) are established here. What is the minimum at each length? |
| [Sturmian partner graphs](Sturmian/partners.md) | Exactly eleven reduced graphs. Four rectangles suffice and can be necessary. [Linear preparation and constant delay](Sturmian/partners.py). | Can unbalanced binary words admitting a pair have unboundedly many distinct partner sets? Five already occur. |
| [Attractors of alphabet size](Sturmian/extrema.md) | Exact maxima at lengths congruent to zero or minus one modulo the alphabet size. | Resolve the other residues, starting at ternary length $3m+1$. |
| [Period-doubling prefixes](PeriodDoubling/README.md) | Six-row formula for all smallest pairs. [Lean proof](PeriodDoubling.lean) and exact agreement with the known automaton. | Is there a comparable formula for bidirectional macro schemes? |
| [Period-doubling factors](PeriodDoubling/factors.md) | [Lean proof](PeriodDoubling/Factors.lean) of a sharp three-mark bound, including simultaneous endpoint deletions. Four exceptional words determine the size at every scale. At most 44 minimum pairs. | The [variable-length case](Parry/factors.md) uses directed hits. Can such hits sharpen the period-doubling construction? |
| [Counting minimum triples](PeriodDoubling/triples.md) | The first count conjecture holds. Four exact counts, extension of attractors and a unique maximizer per dyadic length block. [364-state proof](PeriodDoubling/triple_counts.py). | The [arbitrary-flank extension](PeriodDoubling/flanks.md) supplies the lower extrema. Can the exact counts be simplified? |
| [Arbitrary flanks](PeriodDoubling/flanks.md) | [Exact algorithm](PeriodDoubling/flanks.py), unique minimum at each core, and a uniform leading term proportional to the total flank length. | [Exact additivity](PeriodDoubling/interaction.md) holds in rows 1 and 3. |
| [Two-end interaction](PeriodDoubling/interaction.md) | Classified all profiles involving both ends and counted them exactly. [Finite proof](PeriodDoubling/interaction.py) and [Lean lemmas](PeriodDoubling/Interaction.lean). | What is the largest possible correction at fixed total extension length? Is a balanced split optimal? |
| Open-problem search | New directions can begin independently of BBWT. | Look for explicit questions in current papers on compression measures, Lyndon factorization and repetitive strings. Record the exact formulation and existing bounds before attacking one. |

## Sessions

* [30 December 2026](research/log/2026-12-30.md) · Earlier work, periodicity, bounded paths, sharp forward bounds for two and three exceptions, the period-doubling prefix formula, the sharp three-mark theorem for arbitrary factors and exact triple counting with upper and lower extrema. Further entries resolve two-end interaction and establish the Parry factor bound and shortest examples, including arbitrary initial strings of Sturmian maps. The [Sturmian session](research/log/2026-12-30.md#1541-utc05--all-smallest-attractors-of-sturmian-factors) gives all minimum attractors on finite Sturmian factors and counts on repeated shortest expansions. The follow-up classifies partner graphs, simplifies counts on complete standard words and studies extremal counts.

## Keeping the record

Append an entry for each session, including sessions that close a line of inquiry or produce only a counterexample to an attempted lemma. Give the time and zone, problem and source, attempts, decisions and reasons, reproducible evidence, unresolved assumptions, priority search and next test. Distinguish derived results from earlier ones. Record corrections alongside the original claims and link superseding work. Commit history identifies the revision for each entry.
