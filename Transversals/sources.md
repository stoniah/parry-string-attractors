# Counting canonical grammar shapes without generating them

31 December 2026 · [Implementation](shape_counts.py) · [Tests](shape_check.py) · [Normal form](linear.md) · [Length polynomials](shapes.md)

**Claim.** For a fixed integer $u$, the weighted numbers of canonical ordered grammar shapes of every size through $K$ can be computed in $O(K^3)$ integer arithmetic operations and $O(K^2)$ integer cells. Size counts distinct rules. The weight is $u^t$ for $t$ multiplication rules. At $u=1$ the first values starting with the empty shape are

$$
1,\ 2,\ 7,\ 35,\ 232,\ 1938,\ 19691,\ 236994,\ 3310255,\ 52790434,\ 948543550.
$$

There are $399443683565818782070986$ shapes at size 20. This counts graphs before parameter choices. Computing $T_k(n)$ at a prescribed **expanded word length** is a separate problem.

A nonempty shape is a rooted acyclic directed graph. All vertices are reachable from the root. A multiplication has one input and an addition has ordered left and right inputs. Each input names a child or denotes the empty word. Two references to the same vertex count twice. The single exclusion is an addition whose left child is an addition of indegree one. Isomorphisms preserve the root and every slot.

## Contract marked chains

Begin with all shapes before the exclusion. Mark any subset of the forbidden edges and give each marking the sign $(-1)^{\#\text{marks}}$. The sign sum retains exactly the permitted graphs.

Marked edges form chains. Fuse a maximal chain of $j$ additions into one vertex of arity $j+1$, including unmarked individual additions as $j=1$. Order the slots as the bottom vertex's left slot, then the right slots from bottom to top. The head is the only vertex that can receive an external reference, since every other chain vertex has indegree one. From the head every exit is reachable. Thus contraction preserves reachability and acyclicity. In particular a return to the head from an exit would already be a cycle before contraction.

Conversely expand such a vertex into the unique left comb with these slots. Redirect all incoming references to the head and mark the internal left edges of the comb. Other forbidden edges can be present without being marked. This is inverse to contraction, including when multiple exits point to the same target.

With $p$ choices of target per slot, counting the empty word, the generating function for one contracted vertex is therefore

$$
Q_p(z)=u z p+\sum_{j\ge1}(-1)^{j-1}z^j p^{j+1}
=u z p+\frac{z p^2}{1+pz}.
$$

The exponent of $z$ records the original number of rules. The first term is a multiplication and the others are chains of additions.

## Count by sources

Give labels to **contracted** vertices. Let $A_m(z)$ count all acyclic graphs on $m$ labels with the preceding vertex weights, allowing several sources. Let $R_m(z)$ require exactly one source, a vertex of indegree zero. Put $A_0=1$, $R_0=0$.

For $h\ge1$ put

$$
B_{h,s}=(-1)^{s-1}\binom hs A_{h-s}(z) Q_{h-s+1}(z)^s.
$$

Then
$$
A_h=\sum_{s=1}^h B_{h,s},\qquad R_h=\sum_{s=1}^h s B_{h,s}.
$$

Indeed select $s$ vertices required to be sources. No input anywhere can target a selected vertex, so the remaining graph is arbitrary acyclic and each selected slot has $h-s+1$ choices. An acyclic nonempty graph has at least one source. A graph with $b$ sources is counted with weight $\sum_s(-1)^{s-1}\binom bs=1$ in the first sum and $\sum_s(-1)^{s-1}s\binom bs=[b=1]$ in the second.

A unique source reaches all vertices by following incoming arcs backwards from any vertex. A rooted reachable ordered graph is rigid, since every path of slot choices from the root fixes its endpoint. Thus every such contracted graph has exactly $h!$ labellings. There is no need to divide the auxiliary counts $A_h$ by an automorphism factor. The answer through degree $K$ is

$$
1+\sum_{h=1}^K R_h(z)/h!\pmod{z^{K+1}}.
$$

## Computation

For each $m=0,\ldots,K$ the previous iterations have completed $A_m,R_m$. Add $R_m/m!$ to the answer for $m>0$. For fixed $p=m+1$ start with $V=A_m$. For $s=1,\ldots,K-m$, replace $V$ by $W=Q_p V$ and add the two signed contributions to index $m+s$. Compute the coefficients from low degree upwards, taking negative indices as zero,

$$
W_j=p(u+p)V_{j-1}+up^2 V_{j-2}-p W_{j-1}.
$$

Each step costs $O(K)$ operations. Binomial coefficients and factorials are maintained by exact integer recurrences. The cost is cubic for a single integer evaluation of $u$. Recovering every coefficient in $u$ by repeated evaluations costs extra.

For fixed $u$ each cell uses $O(K\log(K+2))$ bits. To bound absolute coefficients before cancellation, assign at most $K$ original rules to at most $K$ contracted vertices, with at most $2K$ slots taking at most $K+1$ values each. Chain choices, signs, source subsets, weights and factorials keep this bound within $\exp(O(K\log(K+2)))$. The coefficient update computes the same truncated products, with intermediates bounded by polynomial factors times the corresponding absolute majorants. The space in bits is therefore $O(K^3\log(K+2))$. Arithmetic operations on these integers may cost more than one word operation.

## Verification and provenance

```sh
python3 -B -m Transversals.shape_counts
PYTHONPATH=. python3 -B Audit2026/shape_mutants.py
python3 -B Transversals/shape_check.py --extended
```

Source inclusion–exclusion is classical, see [Graph Enumeration, §6.8.1, p. 433](https://web.mat.upc.edu/marc.noy/uploads/2013/05/enhandbook-419-458.pdf#page=31). Ordered acyclic graphs already occur in [relaxed binary tree enumeration, Definition 2.1](https://arxiv.org/pdf/1908.11181#page=4). The specialization here is contraction of the forbidden edges and the rational weight for ordered inputs. An [independent derivation](../Audit2026/sh-priority.md) found the same contraction with a postorder stack in place of source counting. That short route from known machinery limits the case for a standalone novelty claim. The [audit](../Audit2026/counts.md) records independent counts and mutations.
