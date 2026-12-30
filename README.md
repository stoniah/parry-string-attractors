# Stringology research notes

Proofs, executable examples and Lean formalizations in combinatorics on words. These are research drafts. The results have not undergone independent peer review.

[Research directions and dated log](RESEARCH.md) · [Current literature review](research/log/2026-12-30.md)

| Topic | Main result | Materials |
| --- | --- | --- |
| [Bijective Burrows–Wheeler transform](BBWT/README.md) | Any two anagrams are connected by at most $4(n-k)$ forward or inverse transforms with rotations free, where $k$ counts the smallest letter. | [PDF](BBWT/output/pdf/linear.pdf) · [Lean](BBWT/Inversion.lean) · [Code](BBWT/linear.py) |
| [Optimal BBWT rotation](BBWT/notes/rotation-index.md#4-faster-optimal-rotation) | Proposed solution to the [subquadratic rotation question](https://arxiv.org/pdf/2406.16475#page=6). Compute every run count in $O(n^{3/2}\log^5(2n))$ total time over any ordered alphabet. | [Algorithm](BBWT/notes/rotation_index.py) · [Earlier partition proof](BBWT/notes/optimal.md) · [Checks](BBWT/notes/rotation_index_check.py) |
| [BBWT of any substring](BBWT/notes/rotation-index.md) | A single index uses $O(n\log^2(2n))$ words for polylogarithmic access, rank and select on every substring's transform. | [Index](BBWT/notes/rotation_index.py) · [Lean lifetime lemma](BBWT/notes/RotationIndex.lean) |
| [Substring run counts](BBWT/notes/substring-runs.md) | Count runs in the transform of any length-$m$ substring in $O(\sqrt m\log^5(2m))$ time for BBWT and $O(\sqrt m\log^4(2m))$ for circular or sentinel BWT. | [Index](BBWT/notes/substring_runs.py) · [Lean core](BBWT/notes/SubstringRuns.lean) · [Checks](BBWT/notes/substring_runs_check.py) |
| [Run selection and sliding windows](BBWT/notes/output-runs.md) | Count runs in any output interval or select a run by number. Fixed widths admit near-linear preprocessing and logarithmic counts after opening a view. | [Index](BBWT/notes/output_runs.py) · [Lean core](BBWT/notes/OutputRuns.lean) · [BW-distance](BBWT/notes/multiple-edits.md) |
| [Matrix products from binary BWT run counts](BBWT/notes/run-product.md) | Proposed reduction for BBWT and both ordinary conventions. Improving both preprocessing and query exponents would give truly subcubic Boolean matrix multiplication by the same type of algorithm. | [Reduction](BBWT/notes/run_product.py) · [Lean core](BBWT/notes/RunProduct.lean) · [Checks](BBWT/notes/run_product_check.py) |
| [Ternary descent](BBWT/notes/descent.md) | A 26-letter counterexample to Shen’s Conjecture 3 and an infinite family needing three transforms. | [Lean for the finite case](BBWT/notes/Descent.lean) · [Check](BBWT/notes/descent.py) |
| [Two exceptional letters](BBWT/notes/two-exceptions.md) | Exact forward-only diameter with free rotations, always at most two. | [All-cut test](BBWT/notes/two_exceptions.py) |
| [Three exceptional letters](BBWT/notes/sharp.md) | Four forward calls always suffice. The maximum diameter is exactly four at multiplicities 21, 22 and every multiplicity from 25 onward. | [Symbolic proof](BBWT/notes/sharp.py) · [Enumeration](BBWT/notes/sharp_finite.py) · [Z3 lower bound](BBWT/notes/obstruction_smt.py) |
| [Five forward calls](BBWT/notes/collisions.md) | Four distinct exceptions can force exactly five moves. A paired-cut construction gives a diameter lower bound of $q$ for $q$ distinct exceptions below a letter repeated at least $q^2+4$ times. | [Lean witness](BBWT/notes/Five.lean) · [Enumeration](BBWT/notes/four_distinct.cpp) · [General checks](BBWT/notes/collisions.py) |
| [Gap codes and four exceptions](BBWT/notes/exception-code.md) | Twelve forward calls suffice for four distinct exceptions on both sides of the bulk letter. With any number of distinct exceptions, two McMahon codes give a direct transform and inverse on gaps. | [Algorithms](BBWT/notes/exception_code.py) · [Lean arithmetic](BBWT/notes/GapCode.lean) · [Symbolic checks](BBWT/notes/isolated.py) |
| [Bounded paths and logic](BBWT/notes/presburger.md) | Forward BBWT preserves Presburger-definable word families. The inverse can fail to do so. | [Finite checks](BBWT/notes/check_logic.py) |
| [Maximum attractor count](Transversals/README.md) | Exact maximum number of size-$k$ attractors and every maximizing word at every length over $k$ letters. | [Formula and classification](Transversals/transversals.py) · [Lean lemmas](Transversals/Coverage.lean) · [Checks](Transversals/check.py) |
| [When all choices work](Transversals/recognition.md) | A [canonical grammar](Transversals/linear.md) and linear test giving either the grammar or a missed substring and a bad choice. [Run-length recognition](Transversals/runs.md) also takes linear time in its input size. | [Parser](Transversals/linear.py) · [Run algorithm](Transversals/runs.py) |
| [Shortest missed factors](Transversals/basis.md) | List every minimal failure and every copy in linear time. Sharp counts and sharp length at every length and alphabet size. | [Algorithm](Transversals/basis.py) · [Lean lemmas](Transversals/Basis.lean) · [Constructions](Transversals/basis_extrema.py) |
| [Minimal rare words](Transversals/rare.md) | Test every choice from endpoint letters and frequency drops, in linear time in the size of an annotated CDAWG. | [Algorithm](Transversals/rare.py) · [Graph tests](Transversals/rare_check.py) |
| [Exact-length absent words and bispecial factors](ExactLength/README.md) | Proposed answer to the IWOCA 2024 question. Report in $O(1+z)$ time for $z$ outputs, using $O(1+e_{\min})$ index space and constant query workspace. | [Reference index](ExactLength/index.py) · [Checks](ExactLength/check.py) · [Path audit](ExactLength/charge.py) |
| [Multiple documents and symmetric differences](ExactLength/collection.md) | Proposed compressed construction for a fixed number of documents. Expected linear preprocessing in joint CDAWG edges, constant-time counts and output-sensitive reporting by length and membership. | [Index](ExactLength/collection.py) · [One target](ExactLength/target.py) · [Prior OV barrier](ExactLength/masks.md) |
| [Separate compressed inputs](ExactLength/separate.md) | For fixed document count, index exact MAW and EBF masks in space linear in the sum of the individually smaller graph sizes. Theoretical expected build time $O_d(E\log(N+2))$. | [Implementation with one extra logarithm](ExactLength/separate.py) · [Lean lemmas](ExactLength/Separate.lean) · [Tests](ExactLength/separate_check.py) |
| [One vector on separate graphs](ExactLength/prescribed.md) | Index MAWs and EBFs in $O(E2^{\lceil r/2\rceil})$ words for $r$ negatives and any number of positives. A preselected EBF length permits arbitrary negatives. | [Index](ExactLength/prescribed.py) · [Selected lengths](ExactLength/selected.py) · [Checks](ExactLength/prescribed_check.py) |
| [Compressed EBF lower bound](ExactLength/ebf_ov.md) | Under the Orthogonal Vectors conjecture, deciding whether any EBF has the target membership needs near-quadratic worst-case time in separate or joint graph size, even with one positive and logarithmically many negatives. | [Reduction](ExactLength/ebf_ov.py) · [Lean core](ExactLength/Prescribed.lean) · [Checks](ExactLength/ebf_ov_check.py) |
| [Arbitrarily many positive documents](ExactLength/explicit.md) | Deterministic linear preprocessing for the intersection of all MAW sets and up to twice the binary logarithm of the positive count in negatives. Linear for every EBF target. | [Index](ExactLength/explicit.py) · [Lean core](ExactLength/Contexts.lean) · [Checks](ExactLength/explicit_check.py) |
| [CDAWG size under concatenation](ExactLength/product.md) | The smaller graph size of a concatenation is at most a constant times the product of the two smaller graph sizes. A binary family attains quadratic growth. Includes a general bound for separated collections. | [Lean lemmas](ExactLength/Product.lean) · [Checks](ExactLength/product_check.py) · [Earlier family](ExactLength/join.md) |
| [Occurrence counts on a CDAWG](Transversals/containment.md) | A linear circuit for counts within edge representatives, inversion and transposition. Find every minimal transversal failure in compressed form. | [Algorithm](Transversals/containment.py) · [Tests](Transversals/containment_check.py) |
| [Shortest certificates on a CDAWG](Transversals/compact.md) | Find all shortest missed words and marks missing one of them in linear time in the edge count. Edge initials and lengths suffice. | [Algorithm](Transversals/compact.py) · [Lean lemmas](Transversals/Compact.lean) · [Large cases](Transversals/compact_demo.py) |
| [Checking arbitrary marks on compressed input](Transversals/marked.md) | After preprocessing, find a shortest miss for any $g$ positions in $O(e+g\log(n+2))$ time. The executable uses simpler AVL balancing with a higher bound. | [Verifier](Transversals/marked.py) · [Tests](Transversals/marked_check.py) |
| [Counting such words](Transversals/counting.md) | Exact counting by [grammar shapes](Transversals/shapes.md), including a four-letter formula with a sum-of-divisors term. | [Evaluator](Transversals/shapes.py) · [Tests](Transversals/normal_check.py) |
| [Second-largest pair counts](Transversals/runner.md) | All binary runners-up from length eight and at every fixed equal multiplicity from two. | [Lean lemmas](Transversals/Runner.lean) · [Finite proof](Transversals/runner.py) |
| [Sturmian factors](Sturmian/README.md) | Generate every smallest attractor. Count and select pairs in any interval of a standard word in time linear in the number of directives, using unit-cost arithmetic. | [Algorithm](Sturmian/pairs.py) · [Lean lemmas](Sturmian/Edge.lean) · [Checks](Sturmian/check.py) |
| [Eleven partner graphs](Sturmian/partners.md) | Every family of smallest attractors of a nonunary Sturmian factor is a union of at most four Cartesian products. Four are sometimes necessary. | [Constant-delay enumeration](Sturmian/partners.py) · [Lean lemmas](Sturmian/Partners.lean) · [Finite proof](Sturmian/partner_check.py) |
| [Counting attractors](Sturmian/complete.md) | Two products give the count on complete standard words. [Initial extremal bounds](Sturmian/extrema.md) cover two residue classes. | [Formula](Sturmian/complete.py) · [Extremal checks](Sturmian/extrema.py) |
| [Iterated shortest expansions](Sturmian/tight.md) | For binary inputs using both letters and avoiding `11`, pair existence stabilizes after one step. Exact counts for any positive depth. | [Formula and checks](Sturmian/tight.py) |
| [Period-doubling prefixes](PeriodDoubling/README.md) | Six formulas give every smallest attractor. Exactly six pairs occur at lengths one below a power of two from 15 onward. | [Lean](PeriodDoubling.lean) · [Enumeration and automata](PeriodDoubling/check.py) |
| [Period-doubling factors](PeriodDoubling/factors.md) | Three marks suffice for every factor, and this is sharp. Four short words determine exactly when three are needed. | [Lean for the sharp bound](PeriodDoubling/Factors.lean) · [Classification and counts](PeriodDoubling/factors.py) |
| [Counting minimum triples](PeriodDoubling/triples.md) | The largest number of minimum attractors among period-doubling factors up to length $n$ grows as $\Theta(n\log^2 n)$. The exact maximum in each dyadic block has a unique witness. | [Finite proof and checks](PeriodDoubling/triple_counts.py) |
| [Arbitrary period-doubling factors](PeriodDoubling/flanks.md) | Count all smallest attractors from the start and length in logarithmically many steps. Among factors requiring three marks, the minimum count per dyadic length block grows as $\Theta(n\log n)$. | [Algorithm](PeriodDoubling/flanks.py) · [Finite proof](PeriodDoubling/flank_check.py) |
| [Extending both ends](PeriodDoubling/interaction.md) | In two of the four families, each minimum triple depends on at most one end. In the other two, exact formulas count the triples that depend on both. | [Finite proof](PeriodDoubling/interaction.py) · [Lean lemmas](PeriodDoubling/Interaction.lean) |
| [Binary non-simple Parry factors](Parry/factors.md) | Three marks suffice simultaneously for a factor and its endpoint deletions. The ordinary worst case is three exactly when some level has $p_i-q_i>1$. | [Lean for the recursive step](Parry/GapLift.lean) · [Construction](Parry/factors.py) |
| [Shortest three-mark Parry factors](Parry/shortest.md) | Every shortest example for arbitrary varying parameters, including a [first non-unit difference at any depth](Parry/delayed.md). | [Direct case](Parry/shortest.py) · [General case](Parry/delayed.py) · [Lean lemmas](Parry/Delayed.lean) |
| [String attractors](two-marks.md) | Exact minimum attractors for every prefix of a binary non-simple Parry word. | [Note](two-marks.md) · [Lean](TwoMarks.lean) · [Code](verify.py) |

Run `sh check.sh` from the repository root to build the Lean developments, print the main declarations and axiom reports, and run regression tests. The [follow-up notes](BBWT/notes/) distinguish the native computation used for the counterexample from the proof of the linear bound. The [BBWT instructions](BBWT/README.md#reproduce-the-checks) cover the larger exhaustive batches.

## String attractors for every prefix of a binary non-simple Parry word

[Mathematical note](two-marks.md) · [Lean proof](TwoMarks.lean) · [Axiom audit](Audit.lean) · [Finite tests](verify.py)

A **string attractor** marks positions in a finite word so that every distinct nonempty substring has at least one occurrence crossing a mark. How many marks are needed as the word grows?

Start with $0$ and repeatedly replace $0$ by $0^p1$ and $1$ by $0^q1$, where $p>q\ge 1$ are integers. For the resulting infinite word $x$, **one mark suffices through length $p$, and exactly two are needed for every longer prefix**.

For example, when $p=3$ and $q=1$, the word begins with `00010001000101`. Positions 5 and 12 work for every prefix of length 14 through 23. Positions 2 and 14 work for lengths 23 through 47. Both pairs work at length 23. Positions are counted from one.

The [construction](two-marks.md#1-construction-and-example) gives optimal positions for every length and extends to parameters that vary from level to level. The conclusion depends on taking prefixes. An internal substring of the same example needs three marks. The [factor theorem](Parry/factors.md) gives a sharp upper bound and the [shortest examples](Parry/shortest.md) show exactly when this happens first for constant parameters.

**Research status** · This note and its Lean formalization were developed with OpenAI Codex. The results have not undergone independent peer review. The case $p=q+1$ and the sizes at complete substitution iterates were already known. The [literature review](#literature-and-priority) explains which extensions may be new. Priority remains open to correction.

## Reproducibility

Use Lean 4.19.0, pinned in `lean-toolchain`, and Python 3.11. The proof imports only Lean's standard library. The finite checks use only the Python standard library. From the repository root run

```sh
sh check.sh
```

This [script](check.sh) checks the proof with warnings treated as errors, builds the project, prints the theorem statements and axiom dependencies, and runs an independent enumeration. Two labelled negative controls deliberately test pairs just outside their valid intervals. A successful run ends with `All checks passed`.

## What was checked

The Lean namespace is `Parry`. In the mathematical note levels start at 1. In Lean `a c n`, `b c n`, `e c n`, `T c n`, `c.p n` and `c.q n` refer to level $n+1$. The lengths `L c n` and `M c n` retain the paper's indexing.

| Lean declaration | Meaning |
|---|---|
| `Same`, `Hit`, `Attractor` | Each occurrence of a nonempty factor has an equal occurrence in the same prefix meeting a mark. A zero-based offset $r$ and length $k$ cover one-based marks $r<z\le r+k$. |
| `Minimum` | There is a list of the stated length and no shorter list works. Duplicate marks cannot improve a minimum, since removing a duplicate leaves every witness available. The pairs constructed here have distinct positions. |
| `literalBlocks`, `limitPrefix` | The indexed word model agrees with actual lists of letters obtained by composing the indicated substitutions. Every finite block is a prefix of the stream. |
| `parryLimit`, `Lbig` | Ordinary iteration of a single substitution gives the same prefixes. Iteration $i$ has length greater than $i$, so the fallback in the optional list lookup in the next theorem is never used. |
| `substitutionTheorem` | Direct statement for literal iteration of $0\mapsto0^p1$ and $1\mapsto0^q1$. |
| `allPrefixes` | Minimum for every positive length, even when the parameters vary by level in the stated recursion. |
| `earlyPair`, `latePair` | Explicit attractors throughout the two intervals, including all permitted extra shifts. |
| `earlyFails`, `lateFails`, `onlyOverlap` | For levels at least two the two specified pairs work simultaneously in the level only at $T_n$. |

Lean accepted the listed results. The axiom report contains only standard Lean principles drawn from `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or project axioms. The operation count in the note, the literature review and the extra finite scope examples are outside the universal Lean proof.

## What changed after trying to break the proof

1. **Suffix inheritance needed a second argument.** A suffix of the previous block is not automatically a suffix of the current one. The revised proof maintains both suffixes simultaneously. The formal lemma `suffixMatch` proves equality of the required positions using periods and the two final letters.
2. **The very first level needs a qualification.** The common suffix is empty there. The two windows exclude the positions immediately to their left. The base case handles this separately.
3. **The first-range argument is shorter.** At the previous level the first pair covers the entire prefix through $a_n-1$. Shift its witness by one or by $p_n-1$ copies of the previous block, according to which mark it meets. This avoids reasoning about all possible occurrences at the right boundary.
4. **Sharpness belongs to the two displayed pairs.** At $p=3,q=1$, the pair $\lbrace 6,14\rbrace$ covers lengths 22, 23 and 24. A universal requirement to move a mark at length 23 would be false.
5. **The prefix restriction matters.** A 15-letter internal factor in the same example has minimum three. The disjoint witnesses and a matching upper bound are in the note and in `verify.py`.

## Literature and priority

**Review dated 30 December 2026.** The search found no earlier proof of the all-prefix result for $p\ge q+2$, the extension to varying parameter pairs or the exact boundary for the displayed choices. The search was necessarily incomplete. References to earlier or related results are welcome.

* Dvořáková and Moravcová, [Attractors of sequences coding β-integers](https://doi.org/10.46298/dmtcs.16852), [journal PDF, pp. 24–28](https://dmtcs.episciences.org/en/articles/16852/download#page=24). Definition 37 gives this family. Remark 39 identifies the already known Sturmian case $p=q+1$. Theorem 42 gives the first pair at complete iterates. Section 6 identifies the partial scope of the non-simple result. The paper also treats all prefixes of **simple** Parry words, which use a different last-letter substitution. The journal [records](https://dmtcs.episciences.org/en/articles/16852) acceptance on 28 October and online publication on 24 November 2026. A [preprint](https://arxiv.org/abs/2511.00650) appeared in 2025.
* Gheeraert, Romana and Stipulanti, [String attractors of some simple-Parry automatic sequences](https://arxiv.org/abs/2302.13647). Their Conjecture 42 concerns a different family. In the binary case its last letter maps to a string of zeros. The present note's last letter maps to zeros followed by a one.
* Dvořáková, [String attractors of episturmian sequences](https://www.sciencedirect.com/science/article/pii/S0304397523006540). The binary Sturmian overlap is substantial and already covered, even for factors. For $p\ge q+2$ one sees both $0^{q+2}$ and $10^q1$ in the fixed point. They have the same length and their one-counts differ by two, violating Sturmian balance.
* Restivo, Romana and Sciortino, [String Attractors and Infinite Words](https://arxiv.org/pdf/2206.00376#page=6), Theorems 2 and 5, and Cassaigne et al., [New string attractor-based complexities for infinite words](https://www.sciencedirect.com/science/article/pii/S009731652400075X). General boundedness results for linearly recurrent or primitive morphic sequences leave the exact minimum and matching positions to be determined. Both images contain both letters here, so the constant-parameter morphism is primitive.
* Schaeffer and Shallit, [String Attractors for Automatic Sequences](https://arxiv.org/abs/2012.06840), address the period-doubling example and other automatic sequences. The [bi-infinite setting](https://arxiv.org/abs/2403.13449) asks about one set of marks on a two-sided word. In this problem the marks may change with the prefix length.

**Search scope.** Web and arXiv full-text searches included binary non-simple Parry words, β-integers, prefix attractor profiles, size-two attractors, varying substitutions and S-adic words. The review also covered author and thesis searches, Crossref publication metadata, OpenAlex title and text queries, and the [OpenAlex forward citations](https://api.openalex.org/works?filter=cites:W4415938433) for the paper. The three records returned concerned [alternate bases](https://arxiv.org/abs/2603.17819), [codings of B-integers](https://www.mdpi.com/2073-8994/18/3/538), and [critical exponents for simple Parry numbers](https://arxiv.org/abs/2612.03610). Screening these records and available abstracts or text did not reveal the all-prefix result. Semantic Scholar's API denied the request. Recent, differently named or unpublished work may be absent from these indexes. No authors were contacted.
