# Independent review of the proposed even-alphabet refinement

31 December 2026. Scope is the proposed extension to fixed $q\ge3$, assuming the normal form in [linear.md](../Transversals/linear.md), the graph-to-polynomial bijection in [shapes.md](../Transversals/shapes.md), and the elementary divisor estimate in [counting.md](../Transversals/counting.md). I find the proposed counts, constants and remainder correct on those assumptions. This is a hand proof and finite computation. It gives no novelty or formalization verdict.

Write $N=n+1$, $F=N^{q-1}/(q-1)!$, $H_j=\sum_{i=1}^j 1/i$. The result checked is
$$
T_{2q}(n)=F(q\log N+2\sigma_{1-q}(N)+B_q)+O_q(N^{q-3/2}),
$$
where
$$
B_q=q-1+\frac{q+\binom{q+1}{2}}2+q(2\gamma-3-H_{q-1})+
\sum_{r=2}^{q-1}\left(\frac{\binom{q-r+1}2}{2^r}
 +\left(\binom qr+q-r+1\right)(\zeta(r)-1)\right).
$$

## Classifying the graphs

For $t\le q-1$ fix all but one variable. For $t\ge q+2$ the general shape estimate of counting.md applies with $a\le q-2$. When $t=q$, fixing all except a comparable pair leaves a bilinear divisor equation with positive product coefficient. When $t=q+1$, two disjoint comparable pairs allow $O(N\log N)$ choices for one pair, $O(N^{q-3})$ for all outside the pairs, and the same divisor bound on the second pair. A comparison triangle is a chain, so its product is at most $N$. Choose its triple in $O(N\log^2 N)$ ways and all outside except one in $O(N^{q-3})$, solving uniquely for the last. All of these cases cost $O_{q,\epsilon}(N^{q-2+\epsilon})$ for every $\epsilon>0$. With no disjoint edges or triangle a nonempty comparison graph is a star plus isolates.

For $q$ incomparable multipliers, count the $U$ additions reachable before passing through any multiplier. Their $2U$ input slots must reach $U-1$ other upper additions and all $q$ multipliers, so $U\ge q-1$. With $U=q-1$ this upper part is a full tree with no unused slots. If there are exactly $q-1$ additions in total all multiplier inputs are empty. Indeed a multiplier reaching any upper addition would reach a multiplier, impossible by acyclicity and incomparability. In the case $t=q$, there are $q$ additions in total, so there is exactly one further addition. Its inputs are empty and it is used directly by a nonempty subset of $r$ multipliers. There are $\binom qr$ possibilities because the upper tree is a right comb by the normal form condition.

For $U=q$ there is exactly one extra slot. If empty it gives $1+\sum x_i$ with $q+1$ possible positions. Otherwise it repeats one reference. Below the repeated vertex lies a tree with $r$ multiplier leaves. Contract both occurrences to marked leaves. The resulting outer tree and the repeated tree are each right combs, since every internal addition except the shared root has a unique incoming reference or is the root of the entire graph. Conversely any two marked positions work, since the shared root can be a left child. This gives $\binom{q-r+2}2$ possibilities including a repeated multiplier when $r=1$. Both types with $r$ affected leaves yield $2\sum_{i\le r}x_i+\sum_{i>r}x_i$.

For $t=q+1$ the preceding slot count rules out an empty comparison graph. Delete a star center $z$ and splice its input into all references to it, including at the root if necessary. The $q$ remaining multipliers are incomparable and the $q-1$ additions force the saturated tree just proved. This deletion need not preserve the normal form. If $z$ is above $r$ multipliers its input is nonempty, and saturation forces a single incoming reference unless it is the root. Both the tree below and the outer skeleton were right combs before splicing, with $q-r+1$ positions for the special subtree. If $z$ is below $r$ multipliers it has empty input, with $\binom qr$ choices of parents in a comb. It cannot be both above and below other multipliers by transitivity. For $r=1$ the two descriptions coincide on the same chain, giving just $q$ possibilities. For $r\ge2$ they are disjoint and give $M_r=\binom qr+q-r+1$ copies of $z\sum_{i\le r}x_i+\sum_{i>r}x_i$.

## Counting assignments

For $1\le r<q$ and positive integer $z$, solve for an unweighted variable. After shifting all variables down by three the remaining lattice points lie in a weighted simplex of radius $R=N-3(rz+q-r)$. The union of their nonnegative unit boxes contains the radius-$R$ simplex and lies inside that of radius $R+rz+q-r-1$. Negative radii mean empty. Both volumes differ from $F/z^r$ by $O_q(N^{q-2}/z^{r-1})$ by the mean value theorem applied to the positive part power. This proves the linear count at $z=2$ and the star count summed over $3\le z\le N$ for $2\le r<q$. The tail of the main sum beyond $N$ costs $O_q(N^{q-r})$. The accumulated error is $O_q(N^{q-2}\log N)$. The offset-one linear form contributes $F+O_q(N^{q-2})$ per copy by compositions.

For $r=q$ there are two linear copies and two star copies. Together they sum over every divisor $z\ge2$ of $N$, each twice. Thus the parity terms cancel exactly before taking any asymptotic. For $m=N/z$ the number of positive compositions with parts at least three is $m^{q-1}/(q-1)!+O_q(m^{q-2})$ uniformly from $m=1$. This gives $2F(\sigma_{1-q}(N)-1)+O_q(N^{q-2}\log N)$.

For the single product star let $A(u)$ count ordered pairs $v,z\ge3$ with $vz\le u$. The hyperbola identity with $h=\lfloor\sqrt u\rfloor$ gives $2\sum_{j\le h}\lfloor u/j\rfloor-h^2$ before excluding coordinates one and two. The exclusions cost $3u+O(1)$. Consequently $A(u)=u(\log u+2\gamma-4)+O(\sqrt u)$, also for $0<u<1$. The remaining $q-1$ parts have count $(N-vz)^{q-2}/(q-2)!+O_q((1+N-vz)^{q-3})$ when $vz\le N$. Summed error is $O_q(N^{q-2}\log N)$. Integrate the main weight against $dA$ by parts, using $q\ge3$ at the upper endpoint. The square-root remainder contributes $O_q(N^{q-3/2})$. The smooth density is $\log u+2\gamma-3$. The weighted average of $\log(u/N)$ is $-H_{q-1}$, by expanding $\log(1-y)$ after $y=1-u/N$ and integrating termwise. This yields $F(\log N+2\gamma-3-H_{q-1})$ per copy.

Adding the offset-one forms and subtracting the missing divisor one gives $q+1-2=q-1$. For $2\le r<q$ the difference between the linear multiplicity and $M_r$ is $\binom{q-r+1}2$. This proves the displayed constant, with the smaller errors absorbed in the claimed bound.

## Independent finite enumeration

CPython 3.11.12, deterministic. Run the following in a fresh Python process. It enumerates all possible arcs in topological order, retaining the unique left-to-right completion numbering. No implementation from the project enters the test. For $q=2,3$ it retained 99 and 4,134 graphs with $t=q,q+1$ before filtering by comparison graph. The respective multiplicities for the offset form, weighted linear forms in increasing $r$, and stars in increasing $r$ were $(3;5,2;2,2)$ and $(4;9,6,2;3,5,2)$. This tests graph counts only.

```python
from collections import Counter
from itertools import combinations, product
from math import comb
from sys import version
print(version)
for q in (2,3):
    k=2*q
    observed=Counter()
    total=0
    ids=range(1,k+1)
    for t in (q,q+1):
        for multipliers in combinations(ids,t):
            slots=[(j,h) for j in ids for h in range(1 if j in multipliers else 2)]
            for arcs in product(*(range(j) for j,h in slots)):
                if not all(i in arcs for i in range(1,k)): continue
                g=[[] for i in range(k+1)]
                for (j,h),a in zip(slots,arcs): g[j].append(a)
                if any(len(g[j])==len(g[g[j][0]])==2 and arcs.count(g[j][0])==1 for j in ids): continue
                order=[0]
                def visit(i):
                    if i in order: return
                    for a in g[i]: visit(a)
                    order.append(i)
                visit(k)
                if order[1:]!=list(ids): continue
                total+=1
                P=[[()]]
                for i in ids:
                    a=g[i][0]
                    if i in multipliers: P.append([m+(i,) for m in P[a]])
                    else: P.append(P[a]+P[g[i][1]])
                p=P[-1]
                if t==q and all(len(m)<=1 for m in p):
                    observed['linear',p.count(()),tuple(sorted(p.count((i,)) for i in multipliers))]+=1
                if t==q+1 and max(map(len,p))==2:
                    pairs=[set(m) for m in p if len(m)==2]
                    if set.intersection(*pairs):
                        assert len(p)==len(set(p))==q and () not in p
                        observed['star',len(pairs)]+=1
    expected=Counter({('linear',1,(1,)*q): q+1})
    for r in range(1,q+1):
        expected['linear',0,(1,)*(q-r)+(2,)*r]=comb(q,r)+comb(q-r+2,2)
        expected['star',r]=q if r==1 else comb(q,r)+q-r+1
    print(q,total,observed)
    assert expected==observed
```
