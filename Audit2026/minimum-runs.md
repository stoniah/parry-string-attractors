# Audit of cuts at repeated minima · 31 December 2026

**Recommendation.** Keep [the two restricted three-edge bounds](../BBWT/notes/minimum-runs.md) as a combined research note with the [earlier results](blocks.md). The most useful step is that the symbol *before* the marker can settle a case where its follower gives no information. A submission claiming a general solution would be premature.

The [frozen revision](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L33) predates the new claims. The comparison point for this extension is [5f8374f](https://github.com/stoniah/parry-string-attractors/tree/5f8374f51b87d2ca5734da559cc40fc0e58a4c9c). No change to the original six-minimum proof is required.

## Separate verdicts

* **Statement first, one competing run.** Asked about four edges with a suffix-maximum hypothesis. Recovered the marker test independently, used a penultimate cut, then found the clip and the split giving three. The proof did not need the marked largest-row test.
* **Proof and costs.** Confirmed the maximum factor at the split. Observed the weaker whole-block hypothesis suffices using the empty cut for a strictly greater proper suffix. Suggested the intervening-block criterion, and found an actual wrap on `bcbbdb`. A fresh reader attacked both strengthened hypotheses and checked that a tied one-letter first block still beats the clipped row.
* **Statement first, several runs.** Independently derived the LF test including the singleton exception. Flagged that the full cut can lose to a proper suffix, and left the maximal-row tie at the split open. The proof reviewer checked that tie directly via the periodic row $(Tb)^\omega$. The distinction is essential because the split forces a complete factor $bT$ at the start of $D$.
* **Proof and costs, several runs.** The proof reviewer found the failure on two triples. A fresh review of the extension to long runs distinguished an intervening isolated occurrence from the two largest rows beginning $bbX$. It also extended the proof to one other run of length at least four. We checked both possibilities and retained the exception for a single other triple.
* **Prior work.** A separate reviewer checked the source PDF, code and earlier reachability literature and pointed out the overlap with a few applications of $J$. The comparison below keeps this separate from the path proofs.

## Dependencies and scope

The section names refer to the [new manuscript](../BBWT/notes/minimum-runs.md). Distances count edges in Zheng's undirected auxiliary graph on **linear** arrangements.

| Result and section | Mathematics and objection | Cost | Experiment | Lean | Originality and scientific value |
|---|---|---|---|---|---|
| Marker tests and cut orientation, How to read the cuts | Pass from Zheng (4) and [the cut lemma](../BBWT/notes/blocks.md#two-marker-tests). Moving the marker past the last high row requires separate treatment. | One edge, then at most two for a doubled end | Wrap, nonwrap, actual fallback | [Slot](../BBWT/notes/Slot.lean) and [wrappedPair](../BBWT/notes/Exposure.lean) under its explicit hypotheses | Cut orientation known. The wrap observation is a useful local consequence. |
| Theorem 1, First block and clipped block | Pass. For $X=A$ the next $b$ beats $p$. For $Y<H$ a different intact $H$ remains even if $D$ begins high. | One edge, or two via the initial row | Both alphabets include clips, ties and intervening rows | Selecting the cut is informal | Extends the earlier isolated-minimum criterion. Modest independent value. |
| Theorem 1, Splitting before a greatest block | Pass. The [empty cut](../BBWT/notes/exposure.md#three-useful-routes) handles $T>H$. When $T=H$ the complete first factor $bT$ dominates all tied continuations. | At most three | Includes closed wrap outcomes, with fallback edges replayed | Only local marker and wrap results | A restricted answer without bounds on alphabet size or multiplicities |
| LF lemma, A test on the other side | Pass. Count the fixed minima after the first nonminimum. A single such minimum can prevent both conclusions. | One inversion and a scan | Exhaustive marked columns and named mutations below | [Earlier two fixed rows](../BBWT/notes/Exposure.lean) and [special tail shape](../BBWT/notes/Tail.lean) only | The most reusable extension. Related high-ending case checked separately. |
| Least-first-block corollary, A test on the other side | Pass. A fresh reader checked the high-ending LF test and the tie at $X=A$. Two contributing rows survive left shift since the marker row is first. | At most three | 981 short cases and 1,000 seeded | Informal | A direct application allowing no greatest block after a repeated run |
| Theorem 2, Many repeated runs | Pass conditional on the split and LF lemma. Isolated rows may force zero preceding minima even for long runs. Only when they do not intervene do we use the two largest remaining rows. | At most three | Doubles, long runs and the exceptional triple | Informal | Allows arbitrarily many competing repetitions. Still leaves mixed lengths and block orders. |
| Explicit construction | Pass by boundedly many transforms. A naive scan of all candidate distinguished runs tests conditions before constructing a single witness. | $O(m^3)$ character work and $O(m^2)$ space | The oracle additionally checks inverses and alternatives | No complexity formalization | Conservative implementation bound. No claim of efficiency relative to existing BBWT algorithms. |

## Reproduction

Run in a clean tree with CPython 3.11.12 and Lean 4.19.0.

```sh
lake build BBWT
for n in Exposure Slot Tail RowOrder
do
  lake env lean -t0 -DwarningAsError=true "BBWT/notes/$n.lean"
done
python3 -B Audit2026/runs_check.py
python3 -B Audit2026/blocks_check.py
```

[The new oracle](runs_check.py) imports no project helpers. It merges increasing adjacent Lyndon words, builds periodic keys, then follows forward LF independently. It checks inversion of all 21,844 words of lengths 1 through 7 on four symbols using a complete forward table as the reference. For paths it checks the actual marked edge and any reverse $J$ and double-prefix steps. This tests witness construction, without estimating shortest paths.

A second run using the earlier least-suffix transform and inverse permutation instead of the stack and forward LF gave identical counts in all tests. The branch logic is shared.

```sh
cd Audit2026
python3 -B - <<'CROSSCHECK'
import runs_check as r, routes_tail as t
r.B, r.I, r.J, r.S = t.B, t.I, t.J, t.S
r.guards()
r.run()
r.extra()
r.long_runs()
CROSSCHECK
```

| Isolated endpoints | Inputs | Initial | No counted run, cut | Intervening | Clip | Proper | Split exposed | Split fallback | Outside first set |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| bcd, lengths 3–12 | 39,366 | 14,981 | 14,055 | 2,224 | 1,542 | 1,807 | 2,998 | 316 | 1,443 |
| bcde, lengths 3–10 | 49,152 | 26,438 | 16,777 | 762 | 435 | 1,742 | 2,272 | 264 | 462 |

The multiple-run check separately covers 428 and 76 inputs with at least two repeated runs. An initial assertion of disjointness failed. Exactly 39 of the 428 ternary words also meet the intervening-block condition, including `bcbbdbbdbcb`. Counting each word once gives 87,078 covered so far. The least-first-block corollary applies to 755 and 226 words, adding 61 and 2, respectively. In total **87,141 of 88,518** are covered. The remaining 1,377 are outside these tests. The proof does not predict failures for those words. In particular, Theorem 2 now covers the previous seven-minimum test case `bcbdbbcdbbdb` via cut 9 and target `bdcbbdbcdbbb`.

* Seed 25117531 gives 3,000 further inputs and their increasing alphabet renamings. Fourteen were outside the first set. Seed 25117532 gives 1,500 multiple-run inputs, including 388 uses of the fallback. Seed 25117533 tests another 1,000 least-first-block words, with 285 fallbacks.
* Insert the marker at every gap of each ternary string of lengths 1–8 containing a high symbol and append $bb$. Among 83,608 marked inputs, 17,488 have the excluded count one. All 66,120 remaining cases pass, including 1,984 with two or more fixed minima after the first nonminimum. The high-ending variant checks another 14,216 marked words of total length at most ten.
* Mutation guards retain explicit failures. For `bcbabb`, the excluded count one, $B(W)=$ `bbabcb` and $S(B(W))=$ `bbbcb`, neither high-ending nor double-ending. For `bcbbdb` cut 3 wraps and gives `bcdbbb`, defeating automatic exposure. Clipping `bcbbdbdcb` at 5 without the common initial letter, or splitting `bcbbcbbcb` at 3 with two equal competing runs, puts $b$ immediately after $p$. In `bcbbdbdcddb`, splitting at 3 below the greatest block gives an isolated terminal minimum and a closed target. On `bcbbbdbbbdb`, the sole other triple defeats the split. None of these establishes a distance lower bound.

The new theorem `LinearBBWT.Exposure.wrappedPair` takes a word $w$ with exactly one zero. Given $B(w11)=u0$, it proves $I(0u)=v110$ for some $v$, where ranks are $p=0,b=1$. The proof derives the second column symbol from the LF step, then removes three fixed cycles. It imports `BBWT.Inversion` and reports only `propext`, `Classical.choice` and `Quot.sound`. No placeholders were found in the four checked note files. This is a local theorem. Neither the general trailing-run count nor the path construction is formalized end to end.

**Exploratory follow-up.** Run `python3 -B Audit2026/seven_runs.py` from the root. Among 60,000 deliberately biased trials with seed 25117534, 63 escaped both earlier largest-row tests, the initial-row and length-two tests and all three families here. In every one, some split inside a repeated run exposed or produced a double ending. These are trial counts with possible repetitions. The generator plants whole and proper occurrences and samples only four or five blocks. No seven-minimum theorem follows.

## Priority and decision

[Zheng, 12 December 2026](https://doi.org/10.5281/zenodo.25117531), eq. (4) p. 4, defines the graph. Lemma 6, p. 5, gives the two endpoint bounds used here. Lemma 8 includes $bdb$ and a population estimate. Proposition 9, p. 6, gives $6+4h(h+2)\log N$, depending on the number of high positions and multiset arrangements. Section 7, p. 10, asks for an absolute constant and reports one edge on a small ternary sample. The current [deposit](https://zenodo.org/api/records/25117531) lists only the PDF, matching the prior digest. Its p. 11 supplement remains unverified. [OpenAlex](https://api.openalex.org/works?filter=cites:W7250716180) returned zero indexed citations in this check. The separate DataCite refresh timed out.

There is an immediate four-edge consequence of Lemmas 3 and 6 for $z=bVb$ if any of $V,I(V),B(V),I^2(V),B^2(V)$ begins or ends in $b$. The new script exhibits inputs surviving all five checks, both older largest-row tests, the initial-row test and the length-two cut criterion. One is `bdbbcdbdbbdb`. Other paths may still be shorter.

[Badkobeh et al., 2024 preprint §5](https://arxiv.org/abs/2406.16475) and [July 2026 journal version, Lemma 4 and Theorem 5](https://doi.org/10.1007/s00224-025-10235-w) concern full words, as do the [associated scripts](https://github.com/koeppl/bbwtreachability) and [2025 survey, §5.5](https://doi.org/10.4230/OASIcs.Manzini.2). See [the earlier comparison](zh-prior.md) for the thesis, manuscript, version and code checks. New searches combined BBWT, cyclic shift, Zheng, exposure, auxiliary graph, fixed multiset, repeated minima, reachability, diameter and rotation. No matching guarantee surfaced. Indexing of a recent deposit may be incomplete. Priority remains provisional.

**Remaining issues in order.** First, remove the ordering and run-length conditions or prove a lower bound against all paths. Second, connect the LF and cut arguments in Lean. Third, repeat the citation and supplement checks before submission. A proof of bounded exposure alone would still require a separate argument for polynomial forward diameter.
