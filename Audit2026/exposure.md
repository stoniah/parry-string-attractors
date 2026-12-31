# Distance to an exposed vertex · 31 December 2026

**Defend two special cases. Keep the general question open.** The [frozen inventory entry](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L33) asked a question. There was no repository proof of an absolute bound to certify. The [case bounds, proofs and tests](https://github.com/stoniah/parry-string-attractors/commit/3bce05dfbb2ecc060b0c29e8d552fcc45d095bbd) came later. All distances below count undirected edges of [Zheng's auxiliary graph, equations (2) and (4)](https://doi.org/10.5281/zenodo.25117531), with linear high words as vertices. A marker is extra. In particular a binary high alphabet gives three symbols in a marked word.

## Separate verdicts

The [statement-only reviewer](zh-blind.md) recovered the double-minimum route and a one-step criterion. A purported general proof dropped the last minimum under left shift. The review records the correction and a three-letter counterexample to that witness. The [proof reviewer](zh-proof.md) audited the external result including every counting step in §§3–4. The [source reviewer](zh-prior.md) checked versions, citation chains, other algorithms and code. Fresh [binary](zh-binary.md) and [single-run](zh-run.md) attacks then checked the [new arguments](../BBWT/notes/exposure.md).

| Claim | Mathematics | Costs | Experiments | Lean | Originality | Importance and recommendation |
|---|---|---|---|---|---|---|
| General distance bound in Proposition 9 | Pass. Same growth argument admits a small constant improvement in [proof review](zh-proof.md) | Edge count $6+4h(h+2)\log N$ with $h$ letters above the minimum and $N$ arrangements. Search costs separate | Rebuilt all sample edges, no contradiction | None for growth | Zheng, 12 Dec 2026 | Credit as the baseline |
| One step for a leading double minimum or the sufficient row condition in [blind report](zh-blind.md) | Pass | A specified cut and transform | Both signs checked against full incidence | Informal | Lemma 6 and direct extension | Supporting lemma only |
| Binary high alphabet | Pass, at most three edges, no claim of tightness | Constant transforms, explicit polynomial construction | 8,178 nonexposed words through length 14 checked for route conditions | Two fixed rows formal | No matching theorem located. Uses Lemma 6 and the reverse cut | Useful partial answer. Include as a short note |
| Single run of maximum | Pass, at most four, three in stated subcases including unique maximum | Same model | 71,327 reduction checks and separate route replay | Same fixed-row step for bracketed case | Provisional. Empty cut is immediate from Lemma 4 | Extends to unbounded alphabet. Combine with binary result |
| One edge for every vertex | Open | Testing all cuts at one vertex is finite, no general search guarantee from tests | No exception through length 13 over $b,c,d$ with minimum $b$ | None | Zheng reports observation through 8 | Most important unresolved question. Do not claim a solution |

## Critical dependencies

| Location | Inference and check | What a failure would affect |
|---|---|---|
| Zheng pp. 3–4, Lemmas 3–5 | $J(bVb)=bI(V)b$. Exposed inputs stay exposed. Every marked word comes from one cut. Traversing the marked edge backwards uses $B$. Free rotation of the high word is unavailable. | All distances. Lifting only controls cost before restoring the low prefix. |
| Zheng pp. 5–6, Lemmas 6–8, Proposition 9 | Double-minimum route, endpoint counts with multiplicity, charging nearby high pairs, ball growth. See the [detailed ledger](zh-proof.md). | The new proofs use Lemma 6 only from this group. |
| New note, route 2 | For the empty cut, $W=B(z)p$ and $S(B(W))=J(B^2(z))$. The last letter of $B(z)$ is the first of $B^2(z)$. | Single-run case |
| New note, route 3 and binary section | Full cut gives first letter maximum and last two minima in $W$. Two singleton cycles immediately precede the marker factor in inverse order. They force a double-minimum ending after splitting. | Binary and bracketed case. Removing the maximum condition fails on `bcbbbdccb` as detailed in the [repair check](zh-binary.md). |
| New note, one run | The predecessor of the sole maximum run survives removal of the boundary minima if the run is noninitial. Otherwise leading maximum singletons move to the end. Inversion preserves uniqueness but can split repeated maxima. | Single-run and unique refinements. See `beeecbdb` in the [attack](zh-run.md). |

## Reproduce

CPython 3.11.12, assertions enabled, Lean 4.19.0. The full `sh check.sh` passed. The extended graph search and route replay ran separately. Run in the project root.

```sh
python3 -B Audit2026/exposure.py --thin 13
python3 -B Audit2026/max_run.py
python3 -B Audit2026/routes.py
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/Exposure.lean
```

* [Independent graph](exposure.py) constructs every directed generator first by inserting the marker everywhere, then compares undirected incidence multisets with the two marked slots per cut and both interior directions. Through length eight there are 9,322 vertices, 79,512 directed marked generators and 868 directed loops across both types. Multisource distances give 8,236 exposed and 1,086 at distance one. All five mutations failed. The 300 larger trials use seed 25117531, lengths 9–32, alphabets up to 16, and increasing renamings.
* Through length thirteen the total is **265,708 nonexposed** words with minimum $b$ over $b<c<d$. The extension stops at three exposing slots, replaying every sparser row in full. Fifteen words have exactly two slots and just one has exactly one. For `bbcbdbbbbbdbb` the only success among 30 slots is `I2` to `dbdbbcbbbbbbb`. Conversely `bdbbccbb` succeeds only in the reverse marked direction, at cuts 2, 3, 4, 6, 7 and 8. Either restriction to one direction can give a false negative.
* [Independent run tests](max_run.py) use successive minimum suffixes and a bounded common periodic horizon. [Route replay](routes.py) checks actual walks against labeled slots. It used 15,751 one-edge, 8,196 two-edge, 2,118 three-edge and 26 four-edge routes over overlapping alphabets, plus 250 larger cases with seed 41077. These are construction costs, not lower bounds. On $bbcbd\,b^q d b^q$ for $5\le q\le60$ only `I2` succeeded except when $q\equiv1\bmod3$, when `I3` also succeeded. This last regularity is experimental.
* [Exposure.lean](../BBWT/notes/Exposure.lean) compiled against a clean export of the original BBWT library. It imports BBWT.Inversion. `twoFixed` proves the order of the three smallest cycle starts under two fixed points. `markerBlock` gives a contiguous block $110$ in the concrete inverse of $d11U$ for $d>1$ and exactly one zero in $U$. Both use propext, Classical.choice and Quot.sound. No placeholders. The generation of that column, splitting, the graph and the route bounds are informal.

## Ranked objections and next work

1. **Generalization.** Repeated, separated maxima can change order when the two boundary minima are removed. A counterexample to one edge must survive all cuts and both directions. Try exact bounded-exception arithmetic with three occurrences above the minimum and one extra marker below it. Investigate the equal-gap family before extrapolating its measured residue pattern.
2. **Priority.** The cited work is recent. Its live public file list contained only the paper. We could not replay the supplementary archive mentioned on p. 11. Seek the archive and later versions before submission. The [search record](zh-prior.md) distinguishes auxiliary exposure from two-way reachability and lexicographic descent.
3. **Formal coverage.** Bridge sorted rows to the full-cut last predecessor and formalize $S$ before claiming an end-to-end certificate. No inference here settles polynomial forward-only diameter.
