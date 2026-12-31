# A shorter rank proof using maximal block removal

Here is a variation on [§7](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/bbwt/BBWT-FOUR-THIRDS.md#L147-L193) suggested by the independent reconstruction. It removes the split at the end of agreement, the separate aligned-mismatch case and one residual comparison. The asymptotic bounds are unchanged.

Use one nonsingleton progression from §6. The retained keys are $x[p:c]Y_t$, the overlap lengths $c-p=J-jq$ for $0\le j\le k$, and the threshold $Q$ ends with a special low or high letter after its $H$ real letters. Put $P=x[c-q:c]$, $W=Q[J:H]$ with the special letter attached. The two longest matches force period $q$ up to $J$. The variable comparisons on this progression are precisely $Y_t<P^jW$.

Strip **all** initial copies of $P$ on each side, writing $Y_t=P^{a_t}U_t$ and $W=P^b V$. The special letter ensures that $b$ exists. Both moving cores have finite $a_t$ as proved below. Say a residual is low or high according to its first disagreement with $P$ within the first $q$ letters. For $a=a_t$ one obtains

$$
\#\{j:Y_t<P^jW\} =
[U_t\text{ low}]\,\#\{j:b+j>a\}
+[V\text{ high}]\,\#\{j:b+j<a\}
+[b\le a\le b+k]\,[U_t<V].
$$

All sets of indices are restricted to $0\le j\le k$. The two cardinalities are $k+b-a$ and $a-b$ clipped to $[0,k+1]$, respectively. The first two cases compare the first residual block with an unstripped copy. In the last case the common copies cancel. This handles both special letters even when the matched length ends on a block boundary.

* For the suffix core, $P$ is a proper suffix of the final Lyndon factor. The final tail is strictly below $P$ within its first $q$ letters. Every earlier tail is at most that final tail by Lemma 1. Thus $a_t=0$.
* For the prefix core let $u=r_t-c\le B$. A match to $P^\infty$ of length $u+q$ would force the first $q$ letters of $f_t$ to equal its last $q$. Indeed $x[c-q:c]=P$, and the $q$ letters on either side of the wrap in $P Y_t$ start at offsets $u$ and $u+q$. They would be equal by periodicity even for $u<q$. This is a proper border because $q<J\le c-L-1$. Hence $a_t q<u+q$, so $a_t\le 1$ whenever $q\ge B$.
* Because $Y_t$ is nondecreasing, it crosses $P^\infty$ at most once. On the lower side $a_t$ is nondecreasing, on the upper side nonincreasing. Within a fixed exponent on either side $U_t$ is nondecreasing by cancellation. Thus for $q\ge B$ or on the suffix core all changes come from constantly many binary searches in time. Singletons need just one.
* Every prefix progression with $q<B$ uses the same $P$ by the common least-period argument in §7.2. Precompute the side, $a_t$, and the rank $\nu_t$ of $U_t$ among all such segment tails by capped periodic LCE and sorting, giving ties equal rank. The two counts in the formula are clipped affine functions of the **same** $a_t$. The last factor needs only one rank boundary found by binary search. On each side the clips and exponent range convert to a constant number of time boundaries. This works even if a side never occurs.

Always cut time at the side change, even if no clip changes there. A stripped residual is still a constant number of fragments followed by a periodic continuation or the special letter. For a gap, combine both ranks on the common time and residual-rank grid. Within each cell the difference is affine in $a_t$ and the exponent is monotone over the whole time slab. Its positivity therefore costs at most one more time boundary, even if the actual points in the cell have nonconsecutive times. No advance enumeration of queries is needed. The same coordinates work at every depth.
