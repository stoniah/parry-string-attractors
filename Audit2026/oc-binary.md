### Binary inverse entry · independent check of the new construction

**Pass**, conditional on the padded edge characterization and the maximal-interval inverse formula. The construction in the binary section of [the inverse note](../Transversals/inverse.md) is separate from the pinned manuscript. For any permutation of the k=2^h codes, h≥1, the unpadded input length is n=3k(4h+5)+5. B branches to 0 and 1, and U has predecessors 0 and 1. Thus T=B1 is an edge word. H=111 is one too, since 11 branches and 1 has both predecessors.

Fix one marker H in T. Consider an interval containing it and let a count its symbols before the marker. If it ends on the marker and a>0, the prefix ends in 011, forcing 1. Otherwise let d count symbols after this marker **in the prefix excluding the endpoint**, and write L=|0W|. All runs of ones have length one or three.

* For d<L and a>d the prefix displays the entire marker and at least d+1 preceding symbols. Reflection forces the next symbol in every copy. When a=0=d the marker forces 0. For a=0<d the interior starts with 110, which forces predecessor 1. When 0<a≤d<L the interior displays the marker and at least a right symbols, determining the omitted first symbol by reflection.
* For d≥L and an endpoint within B, the prefix identifies a full marked right code, hence one block within U. Every copy has the same continuation up to the end of U.
* For endpoint y at the end of T, a proper interval starts at s≥2 (one-based). Even for a start at the last marker, the interior ends with `11 0W_last`. Every 110 begins at the second one of a marker, and W_last pins the last block of U. Thus every copy ends at the end of a copy of U. The interior has length |U|−(s−1), forcing predecessor U[s−1] within that copy.

Therefore every copy of H is maximal proper. None can be an intersection of distinct maximal proper intervals, giving C[T,H]=−k, of order n/log n in magnitude along the family.

**Finite check.** Ran CPython 3.11.12 inline via `python3 -B` using Python string slicing and successive `find(x,p+1)` to retain overlaps. For all permutations at h=1,2 and lexicographic and reversed orders at h=3,4,5 (32 inputs), tested each T-interval X containing 111 against two distinct followers of X[:-1] and two predecessors of X[1:-1] in the padded input. Exactly k+1 qualified in every case, the k markers and T. This checks maximality, without independently testing the underlying inverse formula or any implementation bound.
