# Audit of the two largest-row tests · 31 December 2026

**Defend the stated sufficient tests.** [Original open direction](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L33) · [Baseline for this extension](https://github.com/stoniah/parry-string-attractors/tree/b8e2c0905f708680f26d8100db75bb9db14b8c65) · [New argument](../BBWT/notes/tail.md). This is separate from the [one-edge theorem](slots.md), which bounds the number of symbols *above* the minimum. Here even a bounded number of minima permits unboundedly many larger occurrences.

## Independent initial verdicts

* **Statement only.** Partial. The blind attempt recovered doubled ends after correcting a dropped final $b$ in the marked word and a shift in the reverse $J$ formula. It tried the full cut and found the remaining singleton obstruction. A concrete instance also appears in the [earlier review](zh-binary.md). It did not derive the present route.
* **Proof and costs.** Pass. Using $J$ first yields the precise marked word $pz$. At least one nonterminal $b$-run exists. Both the row-order and stable LF arguments give the claimed two possibilities. The sign changes by $(-1)^{h+1}$, counting only unequal letters. Testing two columns and constructing a bounded number of neighbors incurs the stated conservative explicit costs.
* **Primary sources.** No matching distance statement found. Earlier ingredients include Zheng's projection and the standard-permutation sign argument below. No evidence that parity as a technique is original.
* **Fresh attack.** Independently derived the exact obstruction through four minima by comparing block continuations. Confirmed the argument when the final block ends below the maximum. Found the consecutive failures with three maxima now included in the note.

## Dependencies and objections

| Result and location in the note | Critical check | Remaining scope |
|---|---|---|
| First test, Path and parity | [Empty cut](../BBWT/notes/exposure.md#three-useful-routes) uses [Zheng](https://doi.org/10.5281/zenodo.25117531), Lemmas 3–4 and (4). $B^2(z)$ starts high if $B(z)$ ends high. | Earlier sufficient test |
| Second test, Path and parity | Lemma 4 identifies $S(pz)=J(z)$. Equation (4) traversed backwards reaches $S(B(pz))$. The marked column starts with $bx$, then a non-$b$ predecessor. Its last $b$ moves to the front. Stable matching of the remaining $b$ rows shifts both their ranks and LF targets by one, so none can become fixed. The new first row maps to 2. This also follows directly by counting earlier $b$ entries. | If the single marker cycle is the entire inverse, the target can be closed. The fallback uses Lemma 3(3) and Lemma 6, costing two more edges. |
| Even $h$, same section | Stable sorting has the parity of the strict inversions. Original column has one cycle since $pz$ is Lyndon. New cycle count has parity $h$, forcing at least two for even $h$. | Counting distinct letters or dropping the marker would invalidate this implication. |
| Mixed suffix test, Which words can escape | All unmarked factors start in $b$, and the marked word ends in $b$. Thus no high block splits or continues across a wrap. Maximal unequal suffixes are decided before any subsequent high block. | A tie is necessary, insufficient on its own. |
| $k\le3$ and $k=4$, same section | A block-prefix comparison either ends the shorter word or encounters a separator below every high letter. Thus even an empty middle block is legal. The terminal singleton $b$ is separate. For $A=T$ the first continuation is $T^\omega$, and the marked middle wins precisely when $D<C$ and it ends properly in $T$. For $A<T$, exhausting the two other possible locations of a whole $T$ rules out failure. | $J$ suffices to leave the obstruction if $C$ ends below the maximum, by the singleton maximum rule. With three maxima the proposed one-$J$ escape can fail. |

## Separate assessments

| Statement | Mathematics | Resources | Experiments | Lean | Originality and scientific value |
|---|---|---|---|---|---|
| Marked test and even refinement | Pass | ≤4 or ≤2 edges | Full path replay and LF cycle counts | Decoder implication | Short partial answer. Likely elementary from the existing graph once the right marked word is chosen |
| Maximal suffix and ≤3 minima | Pass | Same | Exhaustive plus randomized | Informal | A structural sufficient condition, independent of the sparse upper-letter theorem |
| Four minima | Pass in the stated cases | One extra edge | Classification and exceptions replayed | Informal | Useful reduction of the open case. No general upper bound inferred |
| Explicit implementation | Hand cost bound | $O(m^3)$ character work and $O(m^2)$ space, constant transforms on a word of length $m$ | Oracle uses small explicit rotations and a bounded cache | None | No algorithmic priority claim |

**Ranked issues.** (1) The two tests miss `bdbcdbdb`, although that word has an exposed neighbor. To settle the constant question, bound the distance from all residual vertices to the covered class or exhibit an unbounded family. (2) The formal proof does not cover the graph or block-order reductions. (3) Priority is uncertain for a question less than three weeks old. Recommend incorporating this as a short structural lemma in the exposure note. Defer a general submission claim.

## Reproduction and failures

Use CPython 3.11.12 and Lean 4.19.0, with assertions enabled.

```sh
python3 -B Audit2026/routes_tail.py
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/Tail.lean
```

[Independent code](routes_tail.py) rebuilds rows by least suffix and decodes via stable sorting. It imports no project helpers. It tries both tests whenever applicable. The categories prioritize the doubled endpoints and then the marked test, so counts are disjoint.

| Closed inputs | Total | Doubled end | Multiple cycles | One cycle | Empty cut only | Outside tests |
|---|---:|---:|---:|---:|---:|---:|
| bcd, lengths 3–12 | 88,562 | 49,196 | 21,103 | 2,667 | 15,380 | 216 |
| bcde, lengths 3–10 | 87,372 | 38,220 | 20,301 | 2,981 | 25,746 | 124 |
| Seed 25117531, lengths 11–64 | 500 | 154 | 73 | 3 | 270 | 0 |

Random tests include increasing renamings. The negative controls distinguish a mixed tie from actual failure, one cycle from automatic exposure, and the intended path from the full cut. For a missing final-letter guard, the first proposed negative control `bdbcdbdb` failed because the unchecked target happened to be exposed. Replaced with `bcbcdb`, whose target is `bdbccb`. For `bcb` one cycle survives, contradicting the sign rule obtained by omitting the marker. [Tail.lean](../BBWT/notes/Tail.lean) imports BBWT.Inversion. Its theorem `endDichotomy` uses only propext, Classical.choice and Quot.sound. It treats a unique rank-zero marker, rank-one minimum, a higher third entry and fourth entry different from one. A clean isolated build passed with warnings as errors. No claim that Lean checks the parity or path length.

## Primary sources and overlap

* [Zheng, 12 December 2026](https://doi.org/10.5281/zenodo.25117531), pp. 3–6, Lemmas 3–4, 6, 8 and Proposition 9, then §7 p. 10. Lemma 3 already uses absence of fixed minimum rows. Lemma 8 uses the full cut $R^{-1}B(pz)$ to obtain adjacency. Applying $S$ to $B(pz)$ after $J$ instead gives the distance test here. The published growth bound still depends on the number of arrangements and the multiplicity above the minimum. The [DataCite concept record](https://api.datacite.org/dois/10.5281/zenodo.25117530) links version 25117531. The review matched the PDF hash in the [previous source check](zh-prior.md). The Zenodo version endpoint rate-limited this run. [OpenAlex](https://api.openalex.org/works?filter=cites:W7250716180) showed zero indexed citations.
* [Giuliani, Lipták, Masillo and Rizzi, v3, 12 March 2021](https://arxiv.org/pdf/1908.09125#page=15), Lemma 2 p. 7 and Theorem 7 p. 15. Moving the inserted sentinel through a last column changes permutation sign by adjacent transpositions. The theorem constrains valid sentinel positions. Here the moved letter is a repeated minimum above the marker, and the conclusion concerns a projected vertex.
* [Badkobeh, Bannai, I and Köppl, §5, July 2026](https://doi.org/10.1007/s00224-025-10235-w) and [code](https://github.com/koeppl/bbwtreachability) concern whole-word reachability. See [earlier citation and thesis checks](zh-prior.md) for further distinctions. English and Chinese searches for BBWT reachability, exposed suffix, marked graph, cyclic shift, LF parity, standard permutation, dollar insertion and GitHub code revealed no independent statement of the present sufficient tests. This is a limited search.
