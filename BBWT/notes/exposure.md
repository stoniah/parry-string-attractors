# Short paths to exposure in Zheng's auxiliary graph

31 December 2026 · [Independent reviews and evidence](../../Audit2026/exposure.md) · [Path replay](../../Audit2026/routes.py) · [Formalized LF step](Exposure.lean)

[Zheng, §7, p. 10](https://doi.org/10.5281/zenodo.25117531) asks whether distance to exposure in his graph admits an absolute constant. He reports one edge sufficed for every nonexposed word in a small sample. Here are bounds independent of length for two families.

**Theorem.** A binary high alphabet needs at most **three** edges. On any ordered high alphabet, if the maximum occurs in a single contiguous run, **four** suffice. Three suffice if that maximum is unique, its sole run is followed immediately by the minimum, or its sole run starts strictly after the second position. These are upper bounds. The [follow-up](slots.md) proves one edge when at most three positions exceed the minimum. A [second route](tail.md) gives four edges for up to three **minimum** letters and a parity refinement. The [block argument](blocks.md) extends the bound through six minima, and gives two edges for any number of isolated minima. The unrestricted questions remain open here.

## The graph

Use [Zheng, §§2–4, equations (1)–(4)](https://doi.org/10.5281/zenodo.25117531). Vertices are linear arrangements of a fixed multiset of $m$ letters with minimum $b$ and maximum $d>b$. Choose a marker $p<b$. Call a vertex exposed if its first or last letter exceeds $b$. There are no free rotations of a vertex.

Let $B$ be the BBWT, with rotations of nonincreasing Lyndon factors sorted by periodic extension, $I=B^{-1}$ and $R$ the right shift by one. Write $I(Rz)=DA$ where $A$ is the last Lyndon factor. Then $J(z)=AD$. On a marked word $W$ containing one extra $p$, split $I(RW)=DpC$ and set $S(W)=CD$. Edges are undirected:

* $z$ to $J(z)$,
* $S(W)$ to $S(I(W))$ for every marked word.

For each cut $z=CD$ including the empty and full cuts, $W=R^{-1}B(DpC)$ gives $S(W)=z$. Both $S(I(W))$ and $S(B(W))$ are neighbors, the latter by traversing the edge for $B(W)$ backwards. Let $\delta$ be distance to exposure.

## Three useful routes

1. **Double minimum.** Zheng's Lemma 6 gives $\delta\le1$ for a word starting with $bb$. Take $C=bb$. The first three entries of $B(Dpbb)$ are $bbp$. Hence $W=bpT$, $I(W)=I(T)pb$, and the marker in $R I(W)$ occupies the last row. Inverse LF from the first row reaches this last row, so $S(I(W))$ starts with $d$. For $z=bVb$ ending in $bb$, take the reverse $J$ edge to $bB(V)b$ by Lemma 3(3). This starts with $bb$ because $B(V)$ starts with the last letter of $V$. Thus $\delta\le2$.
2. **Empty cut.** Here $W=B(z)p$ and $B(W)=pB^2(z)$ by the singleton minimum rule. Lemma 4 gives $S(B(W))=J(B^2(z))$. The proof of Lemma 3 shows $J$ preserves exposure. Consequently if $B(z)$ ends above $b$, this neighbor is exposed because $B^2(z)$ starts above $b$.
3. **Two fixed rows.** Suppose a cut yields $W$ starting with $d$ and ending with $bb$. Its initial $d$ is a singleton maximum factor, so $B(W)$ ends with $d$. The final factor of $W$ starts at $p$ and ends with $bb$. The first two periodic rows begin with $p$ and $bp$, respectively, so both contribute $b$. Hence $R B(W)=dbb\cdots$. In its sorted first column the first three letters are $pbb$. By stable matching, rows 2 and 3 are LF fixed points. Inverse cycles are read in decreasing order of minimum row, so these two singleton factors occur immediately before the factor beginning with $p$. Thus $I(R B(W))=UbbpC'$ and $S(B(W))=C'Ubb$. Stop if it is exposed. Otherwise apply route 1. Total cost at most three.

The [Lean proof](Exposure.lean) checks the fixed-row implication for every last column $d b b U$ with exactly one marker, after ranking $p=0,b=1,d>1$. The cut producing this column and the path bound remain hand proofs.

## Binary high alphabet

Take an unexposed $z=bVb$. If $V$ ends in $b$, route 1 applies. Otherwise it ends in $d$. Use the full cut, so $DpC=pz$ is one Lyndon word. The first row contributes $b$ and the second begins with $bp$ at the final $b$, contributing $d$. The greatest rotation starts at the beginning of a longest run of $d$'s. Starting partway into a run loses at the first discrepancy. Each such run is preceded by $b$ since $z$ starts with $b$ and the alphabet is binary. The last row therefore contributes $b$. Left shifting gives precisely the $W$ of route 3.

## One run of the maximum

Again write $z=bVb$. Dispose of $V$ starting or ending with $b$ by route 1 and $B(z)$ ending above $b$ by route 2. Now $B(z)$ ends with $b$. All Lyndon factors of $z$ start with $b$, so the single run $d^r$ lies inside one factor. The largest periodic row starts at the beginning of the run. Its predecessor is $b$.

* If the run is noninitial in $V$, that preceding $b$ still occurs in $V$. A factor starting at or before this $b$ and containing it must start with $b$. All subsequent factors start with $b$ too. No singleton $d$ can occur there. The maximum row for $V$ again contributes $b$. Therefore $bB(V)b$ ends with $bb$, giving cost at most three by a reverse $J$ edge and route 1.
* If the run is followed by $b$, cut immediately after that $b$. The remaining $D$ contains no $d$. The $pC$ row contributes $b$, its $bp$ row comes second and contributes $d$, and the maximum row contributes $b$ from the start of the run. Route 3 applies.
* Otherwise the remaining case has $V=d^r X$ with $X$ nonempty and containing no $d$. The $r$ leading maximum singletons give $B(V)=B(X)d^r$. In one reverse $J$ edge we arrive at $bB(X)d^r b$, whose run is noninitial in the interior. This costs at most four altogether.
* If $r=1$ in this last case, take $y=J(z)=bI(V)b$ instead. Since $V$ ends strictly below $d$, $I(V)$ cannot start with $d$ by the singleton maximum rule. If $B(y)$ ended with $b$, the same argument for a noninitial run would force $B(I(V))=V$ to end with $b$, already excluded. Route 2 therefore exposes $y$ in one more edge.

The unique-maximum argument fails to extend directly to repeated maxima. On `beeecbdb` the interior `eeecbd` inverts to `debece`, scattering its maximum. Another trap is dropping the maximum condition in route 3. The [binary review](../../Audit2026/zh-binary.md) gives a concrete failing inference.

## Costs and limits

A constant number of transforms and scans suffices to construct each route, including deciding its cases. Explicit suffix-minimum factorization, sorting periodic prefixes of length twice the input size and stable inversion give conservative $O(m^3)$ character operations and $O(m^2)$ space. The tests rebuild rows. These bounds require no dynamic data structure. The binary three-edge route lifts by Zheng's Lemma 5 at cost at most seven two-way transforms before any restoration of the low prefix. Exposure is a local target. Neither a forward-only polynomial diameter nor a bound for unrestricted auxiliary graphs follows.

[Priority check](../../Audit2026/zh-prior.md) · [Single-run review](../../Audit2026/zh-run.md) · [Independent graph reconstruction](../../Audit2026/exposure.py). The case bounds are research drafts. We have no proof of worldwide priority.
