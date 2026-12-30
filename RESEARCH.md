# Stringology research log

[Results and proofs](README.md) · [Dated entries](research/log/)

This project studies combinatorics on words, compression and string algorithms. The notes are research drafts. The history below separates the evidence for correctness from the evidence about who obtained a result first. A successful search for related work can reveal prior results. A search that finds nothing cannot establish priority.

## Research threads

| Thread | Current evidence | Next question |
| --- | --- | --- |
| [Forward-only BBWT diameter](BBWT/notes/two-exceptions.md) | Exact for two exceptional letters. The [general linear theorem](BBWT/README.md) permits inverse steps. | Can three exceptional letters be handled with a uniform number of forward calls? Test the gap transformations for each order type. |
| [Ternary descent](BBWT/notes/descent.md) | A two-step obstruction, with an explicit three-step path and infinitely many examples. | Is three a universal bound for strict descent, or can one force a fourth move? |
| [Logical descriptions of BBWT](BBWT/notes/presburger.md) | Forward closure, an obstruction to inverse closure, and decidability for fixed move budgets with bounded exceptions. | Can explicit formulas for small numbers of exceptions turn a finite search into a uniform proof? |
| [Zheng's auxiliary graph](https://doi.org/10.5281/zenodo.25117531) | An absolute bound on distance to an exposed vertex remains unresolved here. The linear construction bypasses this graph. | Check whether any vertex needs more than one edge, including all marked cuts and both directions. |
| [String attractors](two-marks.md) | Optimal positions for all prefixes in the binary non-simple Parry family. An internal factor can need three marks. | Determine the worst-case minimum for internal factors and check the literature on factor attractor profiles. |
| Open-problem search | New directions can begin independently of BBWT. | Look for explicit questions in current papers on compression measures, Lyndon factorization and repetitive strings. Record the exact formulation and existing bounds before attacking one. |

## Sessions

* [30 December 2026](research/log/2026-12-30.md) · Earlier work, the finite obstruction, periodicity, two exceptional letters, and bounded paths.

## Keeping the record

Append an entry for each session, including sessions that close a line of inquiry or produce only a counterexample to an attempted lemma. Give the time and zone, problem and source, attempts, decisions and reasons, reproducible evidence, unresolved assumptions, priority search and next test. Distinguish derived results from earlier ones. Record corrections alongside the original claims and link superseding work. Commit history identifies the revision for each entry.
