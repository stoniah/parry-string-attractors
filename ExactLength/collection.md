# Reporting by document membership from a joint CDAWG

30 December 2026 · [Implementation](collection.py) · [One target](target.py) · [Checks](collection_check.py) · [General case and priority](masks.md)

The [last paragraph of Inenaga et al., IWOCA 2024](https://arxiv.org/pdf/2402.18090#page=11) asks about symmetric differences of minimal absent word sets. Here is a proposed answer for two texts, and more generally for a fixed number of texts. The same construction gives compressed preprocessing for the [exact-length question](README.md). These are hand proofs with an executable implementation.

**Follow-up.** The [separate graph index](separate.md) gives the all-mask result for fixed document count in space linear in the sum of input graph sizes. Each document may use its own orientation.

**31 December update.** [The refined bounds and proofs](adaptive.md) replace the all-mask scans and balanced split below in the implementation. For $\lambda_X$ distinct real row masks and $\rho_X$ real columns, use expected $O(e+\sum_X \lambda_X\rho_X)$ preprocessing and as many words for all masks. For one MAW mask the implemented bound is $O(e\,3^{\lceil r/4\rceil})$ and the theoretical transfer from Ye is $O(e\,1.2^r)$. Reporting admits constant delay. We retain the original proofs below for comparison.

## Original statements

Take $d\ge1$ documents $T_0,\ldots,T_{d-1}$, possibly empty or equal, over one alphabet. Pad the collection as

$$W=\#_0 T_0 \#_1 T_1\cdots T_{d-1}\#_d.$$

Every delimiter is fresh and distinct. Let $N=|W|$ and $e$ be the edge count of the compact minimal automaton of the nonempty suffixes of $W$. Supply its topology, edge initials and lengths, and the number of documents. The index recovers the document lengths. The observed letters use dense integer codes preceding the delimiter codes. An optional interval of extra real letters absent from every document takes constant input space. We assume a valid graph and marker convention. Supply the Python implementation with vertices numbered in topological order, obtainable in linear time. Extra output codes start after the observed alphabet in a separate namespace from input delimiters. Constructing this graph from another representation is outside the bounds.

A minimal absent word (MAW) is missing but all its proper factors occur. An extended bispecial factor (EBF) is a present $aXb$ where $X$ has at least two distinct real left and two distinct real right extensions in that document. For either problem the **mask** is exactly the set of documents where the word qualifies. A zero MAW bit permits both occurrence and nonminimal absence. Delimiters never count as real letters.

* **All masks.** For fixed $d$, expected $O(e)$ preprocessing and $O(e)$ words suffice. Choose MAW or EBF, any nonzero mask, and either a length or all lengths. Count in $O(1)$ or report the $z$ answers in $O(1+z)$ worst-case time with $O(1)$ query workspace. A general upper bound for this version is $O(3^d e)$ preparation and space when masks and addresses fit the model.
* **One MAW mask.** Specify the nonempty target $P$ at build time. For $r=d-|P|$ negative documents and word-sized masks, expected preparation takes $O(e\,2^{\lceil r/2\rceil})$ time and $O(e\,2^{\lceil r/2\rceil})$ words. Length selection, counting and reporting have the same query bounds. No exponential dependence on the number of positive documents is needed here.

For two documents, concatenate the answers for masks 1 and 2 to obtain the symmetric difference. For more documents one can union any fixed selection of disjoint classes, for example the odd-popcount classes for parity. This costs a lookup per selected mask. The all-zero mask is excluded. We make no uniform linear claim for unbounded $d$.

A non-singleton answer consists of two letters and a reference to a middle substring in the joined text, excluding the two outer markers in the coordinate system. The empty middle uses a zero-length interval. Spelling out the entire answer costs extra. A singleton uses one letter. One can supply the smaller graph for $W$ or its reversal, reversing document order for the latter and reflecting the output coordinates. The measure here is for the **joined graph**. A [product upper bound and binary examples](product.md) give the worst-case quadratic order for the joint graph in terms of the sum of separate sizes. For explicit inputs the [local-table algorithm](explicit.md) handles unbounded positive document counts.

Use a word RAM with positions, codes, masks and addresses fitting in a word and counts fitting in a constant number of words. Hash tables in preprocessing have expected constant operation cost. Use linear-space static perfect hashing for the final query dictionaries and the linear-preparation RMQ of the [single-document proof](README.md). The Python code uses dictionaries throughout, so the worst-case lookup guarantee is for the theoretical implementation.

## Occurrences and colors

Use the [incoming-interval and suffix-link facts](../Transversals/containment.md). Write $S_v,P_v$ for the longest and shortest labels reaching a node $v$, of lengths $D_v,m_v$. Labels are nested suffixes with one per length. An incoming edge of length $t$ from $u$ contributes the entire interval $[m_u+t,D_u+t]$. These intervals partition $[m_v,D_v]$. The incoming edge attaining $D_v$ is the primary one. It gives the parent in the tree of longest labels. The source represents the empty word. At internal nodes $P_v=aS_{\mathrm{link}(v)}$. The cited recovery procedure takes expected linear time using only the supplied fields. Compute longest and shortest lengths, first letters of shortest labels and longest remaining lengths by DAG passes.

Let $C(Y)$ be the set of documents containing the real word $Y$. All labels at an internal node have the same occurrence ends, and none contains a delimiter since they repeat. Record the mask of each real outgoing initial $b$ at $u$ for the extension $S_u b$. This is also the mask for $P_u b$.

* On an edge to an internal node $v$, the rest of the edge is forced and contains no delimiter. Use the mask of $v$.
* For sink edges use the following scan, which removes the previous binary search per edge.

Hash the sink's incoming edges by the upper endpoints $D_u+t$ of their length intervals. Read the blocks from largest to smallest, starting at $N$ and stepping from a block to $m_u+t-1$. This visits suffix starts in text order in groups of $D_u-m_u+1$. The root edges beginning with delimiters are singleton blocks, one per boundary. Every other block lies within one document. Indeed if $u$ is internal then all starts are in the real occurrence of $S_u$ immediately before position $N-t$, and a real edge from the root has just its own starting position. A real sink-edge initial lies in that same document, and a delimiter initial out of an internal node colors the preceding occurrence only. Advance the document counter on each delimiter **root** block and accumulate widths of the intervening blocks to obtain lengths. Consecutive root delimiter blocks account for empty documents. Reverse the index order if needed.

Union the contributions at each internal node in reverse topological order. At the root only the real extensions are needed. This takes expected $O(e)$ time with word-sized masks. Group all edges by initial in one counting-sort pass to make every outgoing list follow the same order. The alphabet represented by the root has size at most $e$.

## The extension table without spelling its rows

The centers are $X=S_x$ for the source and internal nodes. For a MAW $aXb$, an occurrence of $aX$ cannot be followed by $b$ and an occurrence of $Xb$ cannot be preceded by $a$. Boundaries count for this argument. Thus every nonempty middle is a maximal repeat globally. This also follows directly for EBFs. For each row $a$, column $b$ and cell write

$$L=C(aX),\qquad R=C(Xb),\qquad F=C(aXb).$$

The MAW mask is $(L\cap R)\setminus F$. The EBF mask is $F\cap E_x$, where $E_x$ consists of documents appearing in at least two rows and at least two columns. Real letters alone index rows and columns. Missing singleton masks are complements of the root extension masks, with an additional range for extra letters.

**Explicit rows.** If $aX$ branches, including delimiter continuations, it is the shortest label at its node. Otherwise deleting the first letter preserves its occurrence ends, impossible since $X$ also has another left context. For empty $X$ the one-letter path is already shortest. Every internal $v$ thus gives one row at $\mathrm{link}(v)$, with the first letter of $P_v$, mask of $v$, and present cells given by its real outgoing edges. The total is $O(e)$.

**Remaining rows.** Each has one forced next character. If this is a delimiter, the row is empty over the real alphabet. Otherwise the unique present cell has $F=L$. We now produce these rows as paths with constant work per graph edge after initial preprocessing.

A nonbranching $aX$ ends strictly inside some edge from $u$ to $v$ with initial $b$ and length $t>1$. The path into $u$ must use $P_u$, since otherwise deleting its first character would preserve occurrence ends even after extension. Consider the label $P_u$ followed by this entire edge. Put $s=m_u+t$, let $a$ be its first character, and delete $a$ to obtain $Y$ of length $s-1$. Ignore nonreal $a$. Exactly the desired centers for this edge are the prefixes of $Y$ whose lengths are between $m_u$ and $s-2$, inclusive, and which are longest labels. For each such prefix the path for $aX$ is strictly inside the edge. All have the extension mask recorded for $b$ at $u$, since the remainder of the edge is forced and no delimiter has yet been consumed.

Find the deepest proper center prefix $x$ of $Y$ and the next character $c$ as follows.

1. If $s=m_v$, then $Y=S_{\mathrm{link}(v)}$. The sink has minimum length one, so this is an internal $v$. Take the primary parent of $\mathrm{link}(v)$ and the initial of its entering edge.
2. Otherwise length $s-1$ belongs to the preceding incoming interval at $v$ and is its **maximum**. Find the edge ending that interval with a dictionary keyed by maximum. Then $Y$ is the longest label of its source $x$ followed by the edge. Use that edge's initial for $c$.

In both cases all earlier proper center prefixes are precisely the primary ancestors of $x$ because the path up to $x$ is primary. For $u$ other than the source, $Y$ starts with $S_q b$ for $q=\mathrm{link}(u)$. The lower cut excludes $q$ and its ancestors. When $Y$ itself equals $S_q b$, the same cut still applies. With source $u$ include the root. Thus in tree levels starting at zero the lower permitted level is $f=\mathrm{level}(q)+1$, or zero at source. Discard if $\mathrm{level}(x)<f$. At $x$ the continuation is $c$. If it is a delimiter, store this single empty row explicitly and shorten the path by one vertex. Higher up, use the initial toward the next primary child. The construction is reversible by the unique locus of $aX$, so rows at a center have distinct left letters.

## Grouping and counting paths

For each mask $L$, store the real-continuation path bottoms in preorder with left letters as data and floors $f$ as keys. Store each bottom locally too. At $x$ a child $y$ supplies all paths in its subtree with $f\le\mathrm{level}(x)$. All have the same continuation, the initial toward $y$. This is one clipped range report using [the Cartesian-tree traversal](index.py). Its time is linear in one plus the number of returned letters with constant workspace.

To precompute the group sizes, let $s_y$ count paths covering $y$. The number crossing to $x$ is $s_y$ minus paths starting at $y$. Charge each such stop at $(q,b,L)$ from the lower cut above. The first edge below $q$ on a nonempty path begins with $b$. Consequently the crossing counts and $s_x$ follow bottom-up by adding the local bottoms and the crossings from children. With one traversal per mask this takes $O(2^d e)$ time and space. To compute $E_x$, accumulate bits seen twice among the row masks, then intersect with the analogous column result. Cap each group's multiplicity at two for this purpose.

## All masks

For each row mask $L$ in use at $x$, partition the right letters in order by nonempty $B=L\cap R$, retaining ranks. Each explicit row's present entries occur in this same order. For them use the actual cell formulas, and for gaps in each bucket emit an interval with MAW mask $B$. Each bucket contributes at most one more gap than the number of present cells in it. A path group contributes one EBF product with its forced letter $c$ and mask $E_x\cap L$. For MAWs take its product with each bucket excluding $c$. Discard empty products in advance, including a singleton bucket containing only $c$.

A product stores its row query and right interval once. Its cardinality is available by multiplication. Index only productive batches by type, mask and $D_x+2$, with totals also by type and mask. Recover a middle coordinate from $N-D_x$ minus the longest remaining suffix length at $x$, subtracting one for the left delimiter. Empty centers use offset zero. Traversing the stored batches costs $O(1+z)$ because every reported left letter produces output and skipping one right letter adds at most one test per row per product. No ordering of the results is required.

For each $L$, there are at most $2^{|L|}$ buckets per center. The costs of child groups and local bottoms, explicit rows and scanned columns are bounded by $O(e\,2^{|L|})$ for that mask. Summing gives $O(3^d e)$.

## One target with many documents

Only rows and columns containing $P$ can contribute. Test present cells of explicit rows individually. A missing cell qualifies exactly when the two sets of negative bits are disjoint. Partition the negative bits into balanced halves $H,K$. A row is copied to buckets

$$(L\cap H,V),\qquad V\subseteq K\setminus L,$$

and a column to

$$(U,R\cap K),\qquad U\subseteq H\setminus R.$$

They share exactly one bucket if compatible and none otherwise. Each object makes at most $2^{\lceil r/2\rceil}$ copies. Build the sorted right lists only for populated buckets. Explicit rows use the same gap rule, removing compatible present cells before reporting missing ones.

For paths with $L=P$ use the preceding child grouping once, excluding the forced letter from the list of all columns containing $P$. For every other eligible path, its forced continuation contains **all** of $L$, hence shares a negative bit. It cannot appear in a compatible bucket. The forced cell itself has $F=L$ and cannot qualify either. We can now ignore the continuation and report an entire subtree at once, including local bottoms.

For each bucket keep a preorder list of copied bottoms with floor keys. During DFS maintain a running balance for each bucket, adding one per copied bottom and subtracting one at its excluded ancestor $q$ if any. At entry to and exit from $x$, snapshot list size and balance only for buckets having a right list at $x$. The list difference gives the range, and the balance difference counts exactly the paths covering $x$. Indeed a bottom in the subtree fails to cover $x$ precisely when its excluded ancestor is also in the subtree. Report those passing the floor test via RMQ, and multiply by the whole right list. This avoids visiting every bucket at every vertex.

Subset iteration takes constant time per copy with word operations. All snapshots, stops, path copies, row lookups, right lists and gap descriptors together take $O(e\,2^{\lceil r/2\rceil})$ expected work and space. The linear sink scan is included in this bound. This argument uses a single prescribed MAW mask. It does not give the same cost for querying arbitrary masks after construction.

## Checks and limitations

Run `python3 -B ExactLength/collection_check.py --extended`. The literal oracle uses factors of each original document independently, testing absence and extensions. The check compares all nonzero masks, both orientations, exact and unrestricted lengths, counts, duplicates, shuffled rows and the one-target variant. Restricted-growth words cover equality patterns up to renaming. See the [dated entry](../research/log/2026-12-30.md#1729-utc05--document-masks) for the counts.

A separate compressed test puts the same Zimin word of length $2^{60}-1$ in every gap of two base documents 01 and 10. The supplied joint graph has 2,079 edges. Each document has length $3\cdot2^{60}-1$. The implementation reports one distinguishing MAW each way with the padding as middle and counts 77,592 shared MAWs. This is a compressed example with count and witness checks, without a literal enumeration of the input text.

See the [comparison with prior work](masks.md). The data structures and complexity analyses have not been formalized in Lean.
