# Audit of exposure through six minima · 31 December 2026

**Defend the restricted upper bounds.** This is a follow-up to an [open direction at the frozen revision](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L33). The [previous tests](https://github.com/stoniah/parry-string-attractors/blob/2592ea0bfab8d73ac488afc9b08176e92356d3ff/BBWT/notes/tail.md) guaranteed four edges through three minima. The [new proof](../BBWT/notes/blocks.md) reaches six. The separate [sparse certificate](slots.md) instead bounds multiplicity **above** the minimum.

## Independent passes

* **Statement first.** Asked about six edges for **four** minima. The reviewer observed that the residual word starts at the greatest minimum row. The marker then moves into a high row under right shift. This gives two edges for the residual itself, superseding a more complicated proposed six-edge path for that case.
* **Proof and complexity.** Independently checked the cut, marker wrap and upper bound on explicit rotation work. Extended the argument through five minima by direct factor comparisons. Identified `bdbbdbccdbcdb` as a six-minimum word that defeats the first two marker tests together with the older tests.
* **Prior work.** Separate reviews checked the auxiliary graph and the order lemma. The latter is a short derivation of an existing construction invariant. The report below credits the ingredients.
* **New proofs.** A fresh reviewer checked the first-mismatch argument and deduction for three arbitrary high blocks. Another attempted to break the extension to six minima. The proposed exception placed a whole $T$ last after an arbitrary block. But its terminal $bp$ loses to even $bb$ after the initial $T$. A later whole block that beats the first must be internal. The note makes this explicit. The reviewer also replayed all 135 short residuals on two high symbols.

## Dependency and verdict table

| Claim and proof section | Mathematics and strongest objection | Time and space | Tests | Lean | Originality and value |
|---|---|---|---|---|---|
| Initial row and isolated minima, Two marker tests | Pass using [Zheng](https://doi.org/10.5281/zenodo.25117531), Lemmas 3–4 and (4). A high follower can wrap. The high ending or identical first letter repairs the implication. | At most two graph edges. Constant transforms | Includes `bcbcb` with actual wrap | [Cut identities](../BBWT/notes/Slot.lean) only | The marker observation extends Lemma 6. The uniform cut is useful. |
| Periodic vs linear comparison, Why the order matters | Pass. A mismatch in the later factor is necessary. A numerical inequality between individual suffixes and periodic rows alone would not prove the pairwise comparison. | Mathematical lemma, no data structure | 2,565,270 strict implications on exhaustive inputs, plus random cases | [RowOrder.lean](../BBWT/notes/RowOrder.lean) | Older ideas. Include proof for ties and scope. |
| Up to three high blocks or five minima | Pass conditional on [previous tests](tail.md) including the even refinement. The proper winner must be later and nonterminal. Endpoints with doubled minimum are handled first. | Four edges, two for even $h$ | Two exhaustive alphabets and long runs | Comparison formal. Winner indices and graph informal | A partial answer distinct from a bounded number of larger occurrences |
| Six minima, Four high blocks | Pass. The location of the double is forced after the earlier tests. Check $H=A$ by comparing the continuation after the block. The two cuts around the double have different wrap guarantees. | Same total bound, one edge on the residual | 216 short residuals plus 5,044 seeded residuals | Informal | Most substantive extension in this pass. No general constant or tightness established. |
| Explicit cost | Pass, by forming keys of length $2m$ and stable LF tables. Equal periodic rows have equal predecessors. | $O(m^3)$ character work and $O(m^2)$ space. The list of candidate paths has bounded length. | Test scripts can spend extra work on pairwise order checks | None | No implementation novelty claim |

## Reproduction

Run in the project root on CPython 3.11.12 and Lean 4.19.0 with assertions enabled.

```sh
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/RowOrder.lean
python3 -B Audit2026/blocks_check.py
python3 -B Audit2026/six_check.py
```

[The oracle](blocks_check.py) imports no project helpers. It uses Duval factorization, periodic keys of twice the input length, and direct LF. The six categories are disjoint by the displayed order of preference. Outside means the initial and length-two marker tests and both previous tests fail. The six-minimum cuts are checked separately.

| Exhaustive closed words | Total | Doubled end | Initial row | Length two | Empty | Older marked | Outside |
|---|---:|---:|---:|---:|---:|---:|---:|
| bcd, length 3–12 | 88,562 | 49,196 | 16,564 | 15,682 | 2,558 | 4,560 | 2 |
| bcde, length 3–10 | 87,372 | 38,220 | 27,341 | 16,972 | 2,057 | 2,782 | 0 |

All ternary strings of lengths 1–10 and quaternary strings of lengths 1–8 were checked for the order implication, including strings lacking the nominal minimum. An additional 1,200 trials with seed 25117531 include long minimum runs, isolated minima, small block counts and increasing alphabet renamings. The converse fails for `cbcc` at zero-based positions 0 and 2. Replacing the strict premise by a weak comparison fails on `bb`. The earlier guard against assuming automatic success on wrap remains necessary.

[Six-minimum replay](six_check.py) enumerates four nonempty high words with one doubled internal separator in all three possible locations. There are 115,248 words over high letters cd with block lengths 1–3 and 62,208 over cde with lengths 1–2. The residual branch counts in proof order (first block $T$, middle split, before the double) were (42,48,45) and (29,33,18). The 10,000 additional structured trials with seed 25117531 gave (3752,442,850). These numbers count only the inputs reaching the new cuts. The short and seeded populations can overlap other checks. Replacing the Duval and direct-LF operations in the six-minimum replay with the [least-suffix and inverse-LF oracle](routes_tail.py) and testing the initial suffix directly reproduced both short tables. The full `sh check.sh` passed in an isolated tree. The six-minimum sweep was run separately.

The fresh isolated Lean build passed with warnings as errors. `RowOrder.lean` imports BBWT.Lyndon. Both `mismatch` and `suffixOrder` use only propext, Classical.choice and Quot.sound. Given the earlier factor split, a nonincreasing chain, the order between containing factors and a strict periodic comparison, the proof compares streams padded by zero (represent letters by positive ranks). The later continuation may be arbitrary. Extracting these hypotheses from particular indices, identifying the two winning rows, and lifting the cuts remain informal.

## Priority

* [Zheng, 12 December 2026](https://doi.org/10.5281/zenodo.25117531), pp. 3–6, §7 p. 10. Equation (1) gives the singleton identities. Lemma 6 pushes a marker into the last row. Lemma 7 uses the second output character to count cuts. Lemma 8 uses separated words and the full cut to create high adjacency. These arguments do not give the present fixed list of successful tests. The growth estimate in Proposition 9 depends on the number of multiset arrangements. Even substituting at most $k-1$ high blocks in the adjacency count leaves dependence on that number. The live [Zenodo listing](https://zenodo.org/records/25117531) matched the previously recorded PDF MD5, [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25117530) linked one version and [OpenAlex](https://openalex.org/W7250716180) showed zero indexed citations. See [the earlier review](zh-prior.md) for missing supplement, theses and code.
* [Burns, 2 July 2014, lines 62–124](https://github.com/NealB/Bijective-BWT/blob/ae591b1ae66d690c6e9a348adca504683498598c/mk_bwts_sa.c#L62-L124) already uses the direction in which a position can cross a later position. [Bannai, Kärkkäinen, Köppl and Piątkowski, v2, 22 April 2021, p. 7 following Lemma 4.2 and footnote 6](https://arxiv.org/pdf/1911.06985v2#page=7), [2024 journal manuscript, §3.2.2, pp. 12–13 following Lemma 3.2](https://koeppl.github.io/bin/paper/infcomp24bbwt.m.pdf#page=13), discuss suffix domination and right shifts in the reduced text. [Mantaci et al., 2013, Theorem 3.1](https://arxiv.org/pdf/1306.1366) compare finite suffixes at a common factor boundary. The short proof here supplies the mismatch argument explicitly. We make no priority claim for the order lemma.
* [Badkobeh et al., July 2026, §5](https://doi.org/10.1007/s00224-025-10235-w) concern whole words. Searched for BBWT and bijective Burrows–Wheeler with cyclic shifts, exposed suffix, four or six minima, reachability, marker, inf-suffix, suffix ordering and GitHub implementations. No matching guarantee located. Priority is provisional.

**Remaining issues by importance.** First, extend the structural reduction beyond six minima or find unbounded distances. The word `bcbdbbcdbbdb` has seven minima and escapes the initial list, though a cut near a double still works. Second, connect the formal row comparison to whole-word winners. Third, repeat the literature and supplement search before submission. Recommend a combined note on restricted families.
