# Distinct complexity sequences and isolated ties · 31 December 2026

[Counting proof](../DynamicBWT/profiles.md) · [Independent membership bits](../DynamicBWT/gaps.md) · [Earlier review](epochs.md)

**Decision.** Seek independent external review of the counting theorem first. The upper bound contradicts two explicit conjectures and follows from established ingredients. The matching binary lower bound is the more substantial new candidate. Neither requires the dynamic suffix oracle. Keep the 8b4ed35 baseline and the preceding [ee5bd86 revision](https://github.com/stoniah/parry-string-attractors/tree/ee5bd86661ec42385c69309d6f2a8c6d93790fd3) separate.

## Review and priority

* [Vogel v2, 13 September 2014, §7 p. 26](https://arxiv.org/pdf/1309.3441#page=26) counts precisely these finite profiles, allowing letters to be absent. Conjecture 7.1 credits Enayati and Green for the binary exponential estimate. Conjecture 7.2 extends it to larger alphabets. See [CMU 2012](https://www.cmu.edu/math/undergrad/suami/2012/index.html), the [2021 Burch, Kalarickal and Shoung abstract](https://www.cmu.edu/math/undergrad/surf-sems-2021.html) reporting an exponential upper estimate, and [OEIS A282949](https://github.com/oeis/oeisdata/blob/main/seq/A282/A282949.seq). The search included alternative terminology, author names, OEIS, repository paths and [OpenAlex citations](https://api.openalex.org/works?filter=cites:W2097265259). The poster and some citation services were inaccessible. No earlier sharp result was identified. Priority remains open.
* **Statement first.** A reviewer derived the upper bound independently by splitting PLCP into descending runs. The two endpoint multisets determine the histogram, hence all counts. Their total weight after shifting by one is bounded by twice the sum of irreducible PLCPs plus linear overhead. Compare [Fischer, Kurpicz and Nalbach, December 2026, equations 1–3](https://arxiv.org/pdf/2610.39482#page=3) and [the sum bound restated by Kempa and Kociumaka, Theorem 2.2](https://arxiv.org/pdf/1910.10631#page=5). The partition step then suffices. That reader also suggested cyclic columns, two tours and decoding in increasing expanded length.
* **Proof attack.** A second reader checked the sentinel correction and obtained a second charge. Within a group with $a$ predecessor letters and mode $x$, refine by the next letter. The drop from $a-1$ to the sum of child alphabet sizes minus one per child is at most the number of children missing $x$. Each such child saves at least one error by reoptimizing. Therefore positive slope loss at $j$ is at most $E_{j-1}-E_j$. Summing with weights $j$ gives the same order.
* **Lower construction.** Replaced the two-tour splice and auxiliary advice with full tables on a spanning tree and odd columns. A fresh reader checked binary marker synchronization, neighboring tables and padding. The critical risk was a repeated factor whose endpoints lie inside tiles. The anchor fixes the phase and the next or previous bit fixes the whole neighboring tile. Hence a partial endpoint forces one extension. A second risk was collision of a correction with a target. Every correction occurs at a strictly greater length than its own target, which suffices for triangular recovery.
* **Gaps.** [Gheorghiciuc, 2005, Proposition 3.2 p. 9](https://arxiv.org/pdf/math/0512256#page=9) already expresses right-special growth through the gap intervals in the infinite injective setting. Finite truncation needs care. [Kawamoto and I, 2022, Lemmas 6–7](https://arxiv.org/pdf/2205.12421#page=6) support run-sensitive profile bounds. Linear multiplicity for integral density was already implicit in [Stewart words](epochs.md). The new target is an arbitrary membership pattern at fixed nonintegral density. Separate readers attacked the half-integer and general rational constructions and checked the capped potential. Counting all singleton offsets past the final gap can give spurious ties. The cap in the proof is essential. The recurrence uses actual distances between consecutive ones, so the first padding distance may coincide with a real gap.

## Additional priority correction

The [external dynamic length-profile manuscript](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/dynamic-substring-profiles/DYNAMIC-SUBSTRING-LENGTH-PROFILE.md) is a direct precedent. Git history for this path points to 27 December 2026 at 04:26:56 UTC. The downloaded file and that revision's API record agree on blob `24185683e48ba0bc7b0088da80321ccd9c95f55c`. Sections 1–4 already give the position-independent run statistic. Its run-head $u_R$ gives our boundary, with an extra initial zero, and $v_R$ gives our gap or a missing value. Sections 5–8 claim deterministic soft square-root edits and moves and polylogarithmic length-count and exact maximum queries. Withdraw any priority for that statistic or the single-edit profile target. Our batch and adaptive bounds and the all-ties interface need separate comparison. This is a scope and attribution check. A full review of that algorithm is pending.

## Evidence

Run from the root with CPython 3.11.12 and Lean 4.19.0. The checks were run individually, with the formal files built afresh in an isolated tree.

~~~sh
for f in rare_check gaps_check tiles_check
do
  python3 -B "DynamicBWT/$f.py"
done
mkdir -p .lake/build/lib/lean/Audit2026
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/Audit2026/Context.olean Audit2026/Context.lean
lake env lean -t0 -DwarningAsError=true DynamicBWT/Rare.lean
~~~

| Claim | Mathematics and resources | Independent evidence | Formal coverage and recommendation |
|---|---|---|---|
| Partition upper and denominator bound | Accept. Counts distinct vectors, with no index construction needed | [Literal test](../DynamicBWT/rare_check.py) on 5,527 instances including binary through 10, ternary through 7, reversals and seed 8801 | [Lean](../DynamicBWT/Rare.lean) checks cumulative modal errors under the multiplicity hypothesis, using only propext and Quot.sound. Sentinel interpretation and partition counting are informal. Include with lower bound |
| Binary lower | Accept by hand. Circle size independent of switch choices, linear spelling time given graph and tiles | [Checker](../DynamicBWT/tiles_check.py) found 2,048 different signatures for all four-column assignments. Independent binary suffix sorting decoded six four-column tests at length 17,983 and one six-column test at 422,276, seed 2301 | No formalization. Highest priority for external review. Verify the synchronization argument and the signed changes again before submitting |
| Rational ties | Accept under stated parameter range. Output size linear in spelled length | [Checker](../DynamicBWT/gaps_check.py) tested 378 words, 869,244 lengths and 462 swaps, including all interior bit strings for small parameters and seed 8802. Eight cases also used literal factor sets | Hand proof. Separate result. Check unrestricted binary upper bounds next |

These tests do not establish growth rates. Two four-column negative controls exposed the predicted failures. Removing the phase from tile lengths merged 11 target lengths into nine. Erasing every terminal data bit changed the first expected second-difference signal from $-2$ to zero. Next add a formal bridge from the weighted distributions to the profile. The exact counting exponent for maximizing sets on unrestricted words remains open in this review.
