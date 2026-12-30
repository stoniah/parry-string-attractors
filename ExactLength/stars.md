# Generalized minimal absent words via covers of extension sets

31 December 2026 · [Input and local tables](explicit.md) · [Code](stars.py) · [Index](explicit.py) · [Lean](Stars.lean) · [Audit](../Audit2026/explicit.md)

The objective is to index words that are minimal absent in **exactly** the specified nonempty set of positive documents. A negative document can accept a word by containing it or by missing one of its proper factors. We use explicit input with $N=\sum_i(1+|T_i|)$, $p$ positives, $r$ negatives and shortest positive length $m$. Use a word RAM with polynomial integer labels, enough address bits for the structure, and constant-word operations on polynomial counts and keys. Include the given alphabet representation in the input cost if it is more than the observed symbols and an interval of missing codes.

**Theorem.** Deterministic preprocessing and space in words are

$$O\big(N+(m+1)\,1.2^r\big).$$

This implies linear construction for $r\le\log_{1.2}p+O(1)$, about $3.80\log_2 p$ negatives. The proof uses [Ye's 2026 disjointness partition bound](https://arxiv.org/pdf/2612.05835#page=39). The [implemented version](stars.py) uses a small verified table and gives $O(N+(m+1)3^{r/4})$ independently. Both bounds improve when many negative documents share just one side of their extension tables, or when most of their vetoes can be listed cheaply. We give precise bounds below.

Count at any exact length or across all lengths in constant time. Report distinct descriptors with **constant worst-case delay**, including startup and termination, using constant query workspace. A descriptor is a singleton letter or two letters and a middle interval of a shortest positive. Spelling costs extra. The prescribed vector is fixed during construction. These bounds do not assume that a document vector fits a machine word.

## A local bound that can be linear for arbitrarily many negatives

Use the [local suffix-tree tables and canonical IDs](explicit.md#local-tables-of-total-linear-size). Each eligible middle $X$ has common positive left and right extension sets $I,J$ of sizes $\ell,s$. Skip zero products. Reject every pair observed in a positive document. A relevant negative record consists of duplicate-free lists

$$A\subseteq I,\quad B\subseteq J,\quad F\subseteq A\times B.$$

It vetoes $(A\times B)\setminus F$ and has positive weight $d=|A||B|-|F|$. The original $F$ lists actual occurrences. Omitted negatives have no veto at this center. Write $q$ for the record count, $D$ for total weight locally. The original list lengths sum to $O(N)$ globally, and $\sum_X(\ell+s)=O(m+1)$ by charging to a shortest positive.

**Support graph.** Name each distinct set $A$ on the left and each distinct set $B$ on the right. A record is an edge between its two names. Multiple records may have the same endpoints. For vertex covers only, simplify parallel edges.

Consider the following three families separately.

1. The input records.
2. First merge all records with the same left name into one per name, by the rule below.
3. Instead merge all records with the same right name into one per name.

Skip an unchanged family. In each family sort by decreasing weight, with a fixed tie order. The implementation uses reverse list order on ties. For each prefix of $h$ records let $t_h$ be the minimum vertex cover size of its support graph and let $D_{>h}$ be the total weight of the rest. The empty prefix has $t_0=0$.

**Implemented bound.** With

$$C(t)=\min_{4j+u+v=t}3^j(\ell\,2^v+s\,2^u),$$

for nonnegative integers $j,u,v$, preprocessing time and space are

$$O\left(N+\sum_X \min_{\text{family},\,h}\{D_{>h}+C(t_h)\}\right).$$

**Theoretical bound.** One can replace $C(t)$ by $(\ell+s)\,1.2^t$ using Ye. Either construction retains the direct $O(N+\sum_X D)$ guarantee. The concrete one also subsumes every original asymmetric split by taking the full input prefix and $j=0$ with at most $q$ bits. For the global bounds take $t_q\le q\le r$, with at most three residual split bits in the concrete case, then use $p(m+1)\le N$. More generally a prefix with total tail weight $O(N)$ across all centers and $t_h\le \log_{1.2} p+O(1)$ at each gives linear time in the theoretical version. Even many different names on **both** sides can meet this condition.

The minimum concerns prefixes of the specified orders. Permuting equal weights can change the best budget. The set of reported words is independent of the order. The expression measures an upper bound on work, with no optimality claim over all partitions of the records.

## Combining records exactly

A vertex cover assigns each edge to one selected endpoint, breaking ties arbitrarily. This partitions the records into stars, each sharing a left or a right set. Conversely, picking the common endpoint of each star gives a cover. Thus $t_h$ is exactly the minimum number of such groups for that prefix. All parallel records can use the same endpoint.

Suppose a star has common $A$. Replace it by $A\times B^*$ with $B^*=\bigcup_i B_i$. For each $b$ count $c_b=\#\{i:b\in B_i\}$. For each listed cell count $f_{ab}=\#\{i:(a,b)\in F_i\}$. Its new exception list is

$$F^*=\{(a,b)\in A\times B^*:f_{ab}=c_b\}.$$

Indeed $b\in B^*$ implies $c_b>0$. Exactly those $c_b$ records can veto $(a,b)$, so all must except it. Only a listed cell can meet the test. The opposite orientation exchanges the two coordinates. In either case the new veto set is precisely the union of the old ones. Counts of records matter only inside this one merge. At a later merge the synthetic record votes once, regardless of how many original documents it represents.

Each side list, exception list and veto area of a merged record is bounded by the corresponding sums before the merge. Compute the counts in linear time in the lists by counters for varying letters, grouping exceptions by fixed letter and reusing a touched-entry array. No dense rectangle is visited. This proves that preliminary merges are legal and cost $O(N)$ in total. The [Lean proof](Stars.lean) establishes the per-cell count test and closure of the validity invariant under either orientation, including synthetic exceptions. Equality of two zero counts outside the union creates no cell.

## Choosing the prefix without paying once per prefix

The main issue is to fit **exact** minimum covers of all relevant prefixes into the additive linear budget.

* Intern unordered supports by a sweep through the touched alphabet. Make one list of record IDs for each letter. Start all names at zero. At each letter, assign a fresh name per distinct old name among its incident records and leave all other records unchanged. By induction the names classify membership on the letters processed. Timestamp by letter and allocate at most one new name per incidence. Sort weights in two counting passes with base $\ell+s+1$. Two further stable passes by endpoint names mark the first edge of each type in prefix order. Keep the weight and exception data of every record.
* In the current family with positive total weight $D'$ take $K=4\,\mathrm{bitlength}(D')$. Larger covers cannot improve on the empty prefix. Indeed $1.2^K\ge D'+1$, since $1.2^4>2$. For the concrete objective every choice satisfies
  $$3^j(\ell 2^v+s2^u)-(\ell+s)\ge 2(3^j 2^{(u+v)/2}-1)\ge 2(1.2^t-1).$$
  This compares to $D'+\ell+s$, including the two header lists. The same cutoff applies directly to the theoretical objective.
* Stream first occurrences. Retain an edge only if both current retained degrees are at most $K$. An endpoint already having $K+1$ distinct neighbors is forced in every cover of size at most $K$. Thus the retained and full prefixes have the same covers up to this limit, even after further arrivals. This is the degree rule of [Fafianie and Kratsch, 6 May 2014, Lemma 2, pp. 8–9](https://arxiv.org/pdf/1405.1356#page=9), applied with cover budget $K$.
* Recompute a minimum cover on compact vertex IDs only when a retained edge arrives. Stop on the first size above $K$. Every feasible retained prefix has at most $K(K+1)$ edges by summing degrees on a cover, so at most one more insertion is processed. Use alternating paths from unmatched left vertices to augment a matching. When no free right vertex is reached, take unreached left vertices and reached right vertices. This covers all edges. Every reached right vertex is matched to a reached left vertex, and every unreached left vertex is matched to an unreached right vertex. The cover therefore has exactly the matching size and is minimum. A reached nonroot left vertex already has its matched neighbor marked, so scanning all its edges is safe.
* For each fixed minimum size retain the **last** prefix of that size and its current cover. All earlier prefixes with that size have at least its tail cost. The next size is detected on the first edge that increases it, so the preceding cover still applies. Evaluate $C$ by trying all triples, or compare the theoretical values as integers after multiplication by $5^K$. Store only the best plan. Assign edges and merge the selected prefix in a final scan. Never generate copies or enumerate tail cells in a losing plan.

For a family of $q'$ records, $D'\le q'\ell s$. Hence **any fixed polynomial in** $K$ **is** $O(1+q'+\ell+s)$. This pays even for rebuilding matchings on the small retained graph after every insertion. Full input arrays are allocated only once per family, outside the repeated computation. All trial powers have $O(\log N)$ bits. A family with no records needs just the plain positive product.

## Constructing the answer index

Enumerate the direct suffix of the chosen order. Within each rectangle mark exceptions one row at a time and reject the other pairs. Work is $D_{>h}$ plus the exception list lengths. Treat these vetoes like positive occurrences, with a separate reject flag. In Python the flag is encoded by `-1` under bitwise OR. In fixed-width arithmetic reserve a tag distinct from every legitimate mask.

Only the $t=t_h$ stars of the chosen prefix need bits. Since $t\le K$, a mask uses constantly many words. Give a row the mask of stars whose left set contains it, and similarly for columns. A pair with disjoint masks survives the prefix. For nonempty overlap it survives exactly if the union of the exception bits for that cell equals the overlap. Such a cell has at least one exception incidence, so testing touched cells suffices. Apply the reject flag in both cases.

For disjoint pairs, use the [balanced split identity](explicit.md#split-negative-documents-into-two-parts) on $u+v$ bits and tensor with [the four-bit table](adaptive.md#a-partition-primitive-for-one-target) on the other $4j$ bits. Each compatible pair has one common key and every other pair has none. Rows and columns have at most $3^j2^v$ and $3^j2^u$ keys respectively. Prefix expansion of the four-bit digits costs a geometric sum, and submask iteration costs constant time per remaining copy. Emit a row or column header at each key. Reject a disjoint blocked pair in its unique bucket. Group by center, key, row and column using stable radix passes, then represent surviving gaps by references to the ordered column lists. Restore passing nonempty-overlap cells as individual records.

Two details matter for deterministic **linear** overhead.

1. A selected nonempty plan has $C+D_{>h}<D'+\ell+s$. As $D'\le\ell N$ and $D'\le sN$, both $2^u,2^v$ are at most $N$ and $3^j\le N$. The four-bit code is below $16^j<(N+1)^3$. Three base-$(N+1)$ passes suffice for that field. Sort **globally**, once across centers. The theoretical version also uses polynomial keys.
2. Recomputing a common key one digit at a time for every blocked pair could introduce a logarithmic factor on the $O(N)$ positive occurrences. Use one global lookup table for chunks of $w$ bits, with $w$ the largest multiple of four at most $\frac12\log_2 N$, or four if smaller. For each allowed shorter whole-block length too, tabulate a common code for two chunks by appending one digit to the preceding computation in the required order. Incompatible entries can be arbitrary. The sum of table sizes is $O(1+2^{2w})=O(N)$ with constant work per entry. A key uses constantly many chunks since $t=O(\log N)$. Use the actual residual length, so no additional digit is appended to the last chunk.

For the theoretical transfer use [Ye, Theorem 7.7 and the proof of Corollary 7.9](https://arxiv.org/pdf/2612.05835#page=152). The degree base is strictly below $1.2$, so fix a finite block of $b$ bits with an exact disjointness partition of maximum degree $H<1.2^b$. Such a table can even be sought by finite enumeration at increasing sizes until $5^bH<6^b$. Zero-pad and tensor the lists. There are at most $3^b$ nonempty digits per block, a constant. The same chunk algorithm with multiples of $b$ gives constant-time common keys. The strict slack absorbs polynomial-in-$t$ overhead per **letter** in generating $H^{\lceil t/b\rceil}$ copies. This uses the circuit result directly and avoids a comparison sort. The potentially large tables are theoretical. [Alman and Li, September 2025, Corollary 6.3](https://arxiv.org/pdf/2509.14489#page=37) independently suffice for base $1.26$ by the same reasoning.

Use the [original singleton and length indexing](explicit.md#indexing-the-answers). Lengths index dense arrays in a shortest positive, with an additional list of productive lengths. Each retained interval is nonempty, and at most two singleton groups are checked. Returning an answer or terminating therefore takes constant worst-case delay. All products, counters, indices and query state occupy constantly many words. EBF queries use the simpler original linear construction, without the star algorithm.

## Two separating families

Use $n\ge4$ distinct left letters $a_i$, $n$ distinct right letters $b_i$ disjoint from them and a fresh $X$. The sole positive is the concatenation of triples $a_i X b_i$ in index order. Its only possible centers are the empty word and $X$. Every negative below uses the whole alphabet, hence all root records share both supports. Use cyclic indices.

* **Cheap tail.** Make $2n$ negatives by replacing just one $a_i$ by $a_{i+1}$, or just one $b_i$ by $b_{i+1}$, prepending the omitted letter. Add $n$ words each consisting of two consecutive triples with all their omitted letters prepended once. At $X$ the first $2n$ records each weigh $n(n-2)$ and form two disjoint stars. The last $n$ records have weight two and form a separate matching. The full cover has size $n+2$, while the dense prefix needs only two vertices. Its budget is $4n+2n$. A preliminary left merge reduces this to at most $3n+2n$. Thus the new construction is linear in $N=\Theta(n^2)$ even though the original veto area is $\Theta(n^3)$.
* **Preliminary merge.** For each $(i,j)$ replace both $a_i$ and $b_j$ by their respective cyclic successors and prepend both omitted letters. At $X$ the graph is $K_{n,n}$ and every weight is $(n-1)^2-n+[i=j]$. Any prefix with cover size at most $n/2$ contains at most $n^2/2$ records, leaving $\Omega(n^4)$ weight. Otherwise its copy budget is exponential in $n$. Thus the best raw objective is $\Theta(n^4)$. A preliminary left merge gives all groups the entire right alphabet, so one more star suffices. This gives linear construction in $N=\Theta(n^3)$. This separates the bounds, without claiming a lower bound against algorithms exploiting particular bit patterns.

[Witness checks](../Audit2026/fold_probe.py) · [Cost traces](../Audit2026/star_cost.py) · [Independent literature comparison](../Audit2026/explicit-priority.md)
