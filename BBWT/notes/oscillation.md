# Run counts can oscillate at every third append

30 December 2026 · [Binary family](oscillation.py) · [Checks](oscillation_check.py) · [Lean lemmas](Oscillation.lean) · [Research log](../../research/log/2026-12-30.md#2132-utc05--cumulative-variation-of-bwt-runs)

Research draft. The main proofs are by hand. The literature comparison is provisional.

The [suffix follow-up](suffix-paths.md) treats reading one letter at a time from the right. The three conventions have different orders in that direction.

## 1. Proposed bounds

For a list of words $X_0,\ldots,X_b$ and a transform $T$, let $r_i$ count linear runs in $T(X_i)$. Consider the two sums

$$
V=\sum_{i=1}^b |r_i-r_{i-1}|,\qquad
D=\sum_{i=1}^b \Delta(T(X_i),T(X_{i-1})),
$$

where $\Delta$ is insertion/deletion distance. Each insertion or deletion changes the number of runs by at most two, so $V\le 2D$.

Use circular BWT, BWT with one fresh least sentinel, or bijective BWT (BBWT). Take the worst case over inputs on at most $\sigma\ge2$ ordered symbols. Both maxima have the following orders, with $J(w,\sigma)=w/\sqrt{1+\log_\sigma w}$.

| List | Circular or sentinel BWT | BBWT |
| --- | --- | --- |
| All nonempty prefixes of a text of length $n$ | $\Theta(n^{3/2})$ | $\Theta(n^{3/2})$ |
| All length-$w$ windows in order, $b=n-w\ge1$ slides | $\Theta(b\sqrt w)$ | $\Theta(b\sqrt w+J(w,\sigma))$ |

These statements hold uniformly for sufficiently large $n$ in the first row and sufficiently large $w$ in the second. Zero slides give zero. In particular **for $n\ge2w$ all three window bounds are $\Theta(n\sqrt w)$ already on binary words**. The additional BBWT term matters on short paths. We bound changes to the explicit output. This gives no corresponding time lower bound for an index or a counter that stores a compressed description of the changes.

The prefix upper bounds follow by summing the [one-append estimates](edit-window.md). One window slide is a deletion and insertion, so the [ordinary multi-edit bound](bw-distance.md) gives the ordinary window upper bounds. The two harder points are to repeat large changes along one text and to amortize the more expensive left deletions for BBWT.

## 2. A period-three tail

Use $P=011$, $h\ge2$, $z\ge5$, $m\ge h+2$. Form two records per level, in the indicated order,

$$
A_j=0P^j\,0\,000\,1^{3+h-j}001,\qquad
B_j=0P^j\,01\,000\,1^{3+j}001 .
$$

Write

$$
U=0^z1\, A_1B_1\cdots A_hB_h\,0,\qquad X=UP^m.
$$

We have $|U|=4h^2+26h+z+2$. Put $R=7h+16-(h\bmod2)$. The exact linear run counts are

| Transform | $X$ | $X0$ | $X01$ | $X011$ |
| --- | ---: | ---: | ---: | ---: |
| Circular | $R$ | $R$ | $R+2h$ | $R$ |
| Sentinel | $R+1$ | $R+2$ | $R+2h+1$ | $R+1$ |
| Bijective | $R$ | $R+1$ | $R+2h$ | $R$ |

Each three appends have absolute variation $4h$, for as long as we continue the period. For example $h=8$ gives circular counts $72,72,88,72$. The oscillation comes from the order of the zeros in one interval. A shorter motif with only one possible location for a smaller continuation can simply move a label from one periodic copy to the next without changing the output appreciably.

## 3. The changing interval

A circular row starts at a text position, is sorted by the rotation from there and emits the preceding letter, wrapping at the ends. Consider rows starting with $0110$. They start at full copies of $P$ in the records and in the final tail. Indeed the only other occurrence of $011$ is before a unary tag of at least three ones and continues with another 1.

Group these rows by the number $k$ of consecutive full copies they read before the first departure from periodicity. The groups are sorted by increasing $k$. A departure in an $A$ record has continuation $0000\,1\cdots$ after $P^k$, a departure in a $B$ record has $01000\,1\cdots$, and both are smaller than continuing with $011$. For a fixed $k\le h$, the participating records have $j\ge k$. The length of the unary tag orders $A$ records by decreasing $j$, and $B$ records by increasing $j$. Within each family only $j=k$ emits zero, from the leading 0 of its record. Write $p=h-k$. These two lists thus emit $1^p0$ and $01^p$.

The row coming from the tail at this $k$ emits 1. In $X$ it continues with $0^z1$, before the $A$ rows. In $X01$ it continues with $01\,0^z1$, between the two families. Thus for $k=1,\ldots,h$ the change is

$$
1^{p+1}00\,1^p\quad\longrightarrow\quad 1^p010\,1^p.
$$

For $p>0$ this adds two transitions and keeps both boundary letters. At $p=0$, the preceding group ends in 1. Counting that incoming edge, the change from $100$ to $010$ again adds two transitions. Beyond $k=h$ the remaining tail rows emit $1^{m-h-1}0$ in both cases. The last zero is the predecessor of the first copy. Replacing $m$ by $m+1$ just lengthens this nonempty block of ones. Hence the $0110$ interval contributes exactly $2h$ additional transitions on going from $X$ to $X01$, with the same outer letters. [Lean](Oscillation.lean) verifies this count for all depths, with arbitrary positive lengths of the trailing block and arbitrary continuation.

## 4. Checking the entire circular output

Here are details to verify both the baseline $R$ and the absence of other net changes. In the table $a=\lfloor(h-1)/2\rfloor$, $c=h-1-a$, $v=h^2+m-1$. The last column counts transitions **inside** the listed interval for $X$. The names in the first column are prefixes of rotations and partition the whole sort.

| Prefix | Emitted sequence for $X$ | Transitions |
| --- | --- | ---: |
| $000$ | $1\,0^{z-4}1^h00(10)^a(01)^c1$ | $2h$ |
| $001$ | $0\,1^{4h+1}0^{2h}$ | 2 |
| $010$ | $1^h0^{2h+1}$ | 1 |
| $0110$ | Section 3, low case | $2h+1$ |
| $0111$ | $0^{2h}$ | 0 |
| $100$ | $1^{h+1}0^h1^{2h}0^{2h+1}$ | 3 |
| $101$ | $1^v$ | 0 |
| $110$ | $0^{h+1}1^{2h}0^v$ | 2 |
| $111$ | Unary tags as below | $2h+1+2\lfloor(h-2)/2\rfloor$ |

To check continuations that pass through a tag, observe that the record starts are already in lexicographic order $A_1,B_1,\ldots,A_h,B_h$, followed by the terminal $0P^m$ (possibly with the extra $01$). This follows by comparing at the first differing departure from $P$. Equal tag remainders with their common guard $001$ therefore sort in physical order by their next record. In particular the following record after $B_h$ is largest.

* **$000$.** Sort by decreasing remaining zeros. The header has lengths $z$ down to 3, with emission 1 only at length $z$. At length four, the header continuation begins $10$ and comes before the $h$ copies from $A$, which emit one. At length three the header again comes first. The $A$ continuations now emit zero, the $B$ continuations one. The shortest tag belongs to $A_h$ and the longest to $B_h$. For intermediate tag length $3+i$ compare $A_{h-i}$ and $B_i$ by their next records. The $B_i$ row precedes the $A$ row exactly when $i<h-i$, giving the paired terms in the table.
* **$001,010,0111$.** At $001$ the header's last two zeros lead into the first record. Next come the $2h$ guards leading into later records, then the $2h+1$ record starts including the terminal one, then the $2h$ tag entrances. At $010$ the $B$ tips before three zeros precede the header and guard endings before two zeros. At $0111$ all starts are the last zero before a long unary tag.
* **$100,101,110$.** At $100$, the last tail one comes before the $A$ ends, then the $B$ tips, then the tag endings before $001$, finally the header and guard endings before record starts. At $101$ the final one of a copy of $P$ is followed by a full copy or a $B$ tip, so always emits one. There are $\sum_{j=1}^h(2j-1)+m-1=v$ of these. At $110$ the starts one letter earlier than the tail and $A$ ends come first, then the last two ones in each unary tag, then the starts one letter earlier than the $101$ rows.
* **$111$.** Sort by increasing remaining ones $3+i$, for $0\le i\le h$. At each $i$ scan the tag sizes minus three in physical order, namely $h-j,j$ for $j=1,\ldots,h$. Ignore values below $i$, emit 0 for equality and 1 for a larger value. This interval starts in 1 and ends in 0. For $i=0$ there is one isolated zero. For $1\le i<h$ the zeros at $A_{h-i}$ and $B_i$ are separated by a surviving one exactly when $h-i\ge i+2$. Otherwise they are consecutive. Each of these lists ends in 1. Including the incoming edge from the preceding list, each contributes two transitions plus two more for separated zeros. At $i=h$ there is just a final zero. This proves the last count.

Seven of the eight joins change letter. Adding one to the total number of transitions gives $R$. In particular the count is independent of $z$ and $m$ in the given ranges.

In $X01$ the extra tip starts one more $010$ row at the front of its interval, emitting 1. Its final one now supplies the first $100$ row and emits 0 instead of 1. The next $100$ row emits 1 and the preceding $0111$ interval ends in 0, so these two edges still contribute one transition. The final complete copy in the tail now supplies an extra $101$ row and moves its $110$ row from the first zero group to the last. Both zero groups stay nonempty. These are all changes outside Section 3, so the net gain is $2h$.

## 5. The three conventions

$X$, $X01$ and $X011$ are Lyndon. Each starts at the unique longest zero run and ends in 1. Any proper suffix beginning with zero reaches a one earlier, so the full word wins. On these words BBWT equals circular BWT. Suffix order also agrees with rotation order. When one suffix is a proper prefix of another, the continuation on wrapping is the Lyndon word itself, smaller than the remaining suffix in the other comparison. The first two rotation starts are positions zero and one (at a tie with four zeros, the header continuation $10$ comes first). Their labels are 1 and 0, so a least sentinel replaces the initial 1 by $1\$$ and adds one run.

For $X0$, the circular transform equals that of $0X$, which just increases $z$ by one. Its Lyndon factors are $X$ and the singleton 0. The singleton row comes first and adds one BBWT run. In the sentinel convention appending 0 preserves the old order of nonempty suffixes. At a proper-prefix comparison the shorter side now continues with $0\$$ and still wins, since the nonempty remaining part on the other side ends in 1. The suffix $0\$$ precedes every old nonempty suffix. The initial output $1\$$ becomes $01\$$, adding one run. This proves the quartet.

## 6. From a quartet to whole paths

For prefixes choose $h=\lfloor\sqrt n/8\rfloor$, use $z=5$, and repeat $P$ after the stem until the desired length, truncating if necessary. After $h+2$ copies there are still $\Omega(n)$ appends available. The quartet repeats with the next value of $m$. This proves the prefix lower bound. On every drop of $2h$ runs an output alignment must delete at least $h$ old letters, since inserting letters never decreases runs. The length grows by one, so that step alone costs at least $2h+1$ output edits.

For windows choose $h=\lfloor\sqrt w/8\rfloor$. Start at the high phase $UP^{h+2}01$, increasing $z$ until the length is $w$. For sufficiently large $w$ this leaves at least $\lfloor w/2\rfloor$ disposable initial zeros beyond the required five. Slide by deleting a leading zero and extending the periodic tail one letter at a time. The counts do not depend on $z$, so the high-to-low drop repeats every third slide. For $1\le b\le\lfloor w/2\rfloor$ take just the required steps. For more slides concatenate as many full texts of length $w+\lfloor w/2\rfloor$ as fit and fill any remaining positions arbitrarily. Counting only the slides internal to these texts proves $\Omega(b\sqrt w)$.

The extra BBWT term is already forced in one slide. Take the [prepend pair](edit-window.md#6-prepending-and-the-cost-of-the-right-hand-part) $Z,0Z$ with $|Z|=w-1$, and use $0Z1$ as the first $w+1$ symbols. The windows are $0Z$ and $Z1$. Prepending changes $\Omega(J(w,\sigma))$ runs and appending changes $O(\sqrt w)=o(J(w,\sigma))$. Pad to the requested length. The maximum over this and the oscillating family is at least half the sum of the two lower bounds.

## 7. A sampled sweep for the BBWT upper bound

We give details because simply applying the one-prepend upper bound at every slide would be too expensive. We use two earlier hand arguments, the [comparison of row lists](edit-window.md#3-comparing-two-lists-of-rows) and the [sweep on Lyndon factors](bijective-sensitivity.md#1-sweeping-the-lyndon-factors).

**Sampled sweep lemma.** On one word $Y$ of length $w$, consider the states of the sweep, including the initial and final states. Along any monotone sequence of $a+1$ sampled states the sum of consecutive output distances is $O(J(w,\sigma)+a\sqrt w)$.

At cut $k$, positions from $k$ onward use their final periodic keys and cyclic labels. Earlier positions $i$ have key $Y[i:k]G^\infty$, where $G$ is the next factor or the least sentinel at the end. Use physical predecessors for these earlier positions, taking $Y[w-1]$ for position zero. Ties put larger indices first. Process whole blocks of equal Lyndon factors, decreasing $k$. A position can change label only when the block containing it is processed, and then only at its first start.

By symmetry use decreasing cuts and skip repeated states. If $\log_\sigma w<64$, a separate argument below handles large alphabets. Otherwise write $q=\lfloor\sqrt{\log_\sigma w}\rfloor$ and $D_0=\lceil\sqrt w\log_2(2w)\rceil$. For **each sampled interval** delete the positions whose label changes there. Across all intervals there are $O(w/q^2)$ of these since there are that many distinct factors. Also delete the positions marked by the joint modal predictor on the whole cycle and the factor cycles at depth $D_0$. This last set is charged anew at each sampled interval and has size $O(\sqrt w)$ by the [halving bound](optimal.md#2-few-rows-need-exact-ranks).

Within the interval consider all intermediate sweep steps. As in the earlier sweep, a moving start at distance $d$ from the current cut can pass a differently labelled cyclic row only if they agree for $d$ letters and the shifted cyclic endpoint has periodic key strictly between the two consecutive roots. The joint predictor rules out $d\ge D_0$. For a good step (upper factor longer than $q$, roots agreeing for $2q$ symbols) discard moving starts with $d<q$. For a bad step discard starts with $d<D_0$. The total across all sampled intervals is $O(w/q+w^{1/4}D_0)=O(J(w,\sigma))$, since sorted prefixes and short factors give $O(\sigma^{2q})$ bad steps. For the other crossings choose one witness per moving start and step. The [separation lemma](bijective-sensitivity.md#2-why-the-relevant-endpoints-are-separated) applies globally because a step is visited at most once. Its proof only uses the physical label of a moving start and the cyclic label of a processed row. It charges at most $w/q$ further deletions. The remaining labels keep the same relative order whenever they differ. Thus the survivors give equal subsequences at the two sampled states, as required.

For large alphabets, use the same sweep with every step treated directly. Charge each label change once. For every other crossing take one shifted endpoint as above per moving start and step. No endpoint can be charged twice, without any shared-prefix requirement. The open gaps for different steps are disjoint, and within a step two different match lengths at the same endpoint would force agreement of the predecessors of the shorter pair. Thus the total is $O(w)=O(J(w,\sigma))$ in this case.

**Mapping windows to the sweep.** Group consecutive slides into chunks of $u\le\lfloor\sqrt w\rfloor$ slides, taking full chunks except possibly the last. Use local coordinates in a chunk's text $T[0:w+u]$ and put $Y=T[u:w+u]$. For $0\le i\le u$, replace window $T[i:i+w]$ by the suffix $T[i:w+u]$. The [prefix subsequence bound, repaired on 31 December](edit-window.md#1-an-asymmetry-between-the-two-ends) gives distance $O(u+\sqrt w)$ per replacement.

In the factorization of that suffix, let $k$ be the offset in $Y$ of the first factor start at or beyond $u$, or $w$ if absent. The factors from $k$ onward are a final segment of the factorization of $Y$. Indeed removing the leftmost letter can only refactor the first factor's remainder, keeping all subsequent boundaries. Equivalently, building the longer suffix by prepending letters only merges an initial segment. Therefore $k$ is nonincreasing with $i$.

If the factor at $k$ is inside a block of equal factors, round $k$ down to the block start $k'$ for sampling. Otherwise use $k'=k$. For positions at or beyond $k$ the chosen state has exactly the desired cyclic rows. At positions $j<k$ its key agrees with $Y[j:k]$, since the rounded portion consists of copies of the next root. In the actual suffix all these positions, if present, lie in the one factor crossing the left boundary of $Y$. Their keys therefore agree for the entire indicated stretch. Labels match except possibly at zero and the rounded block start. Drop the at most $u$ external positions and use the [one-stretch argument](edit-window.md#3-comparing-two-lists-of-rows) with the actual factor cycles as first side. It costs $O(u+\sqrt w)$ to reach the sampled state. The proof of that argument needs only the indicated key agreements on the second side. Any ties of unequal labels there are eliminated by the matching and modal filtering.

By the triangle inequality and the sampled sweep lemma the chunk costs $O(u\sqrt w+J(w,\sigma))$. Summing gives $O(b\sqrt w+J(w,\sigma))$ since $J(w,\sigma)\le w$. This proves the table.

## 8. Scope and verification

[Giuliani et al.](https://arxiv.org/abs/2404.10426) and [Jeon and Köppl](https://www.mdpi.com/2227-7390/13/7/1070) give large changes on individual edits. [Inenaga, Hexagon v2, Theorem 14](https://hexagonmath.org/pdf/2612.04353v2#page=16) gives an ordinary one-edit upper bound. [Online RLBWT construction](https://arxiv.org/pdf/1704.05233#page=2) uses prepending. [Online BBWT indexing](https://koeppl.github.io/bin/paper/cpm19indexing.pdf#page=3) processes whole factors. The proposed contributions concern cumulative changes on a single text and the short-path bound for sliding BBWT. The [dated search](../../research/log/2026-12-30.md#2132-utc05--cumulative-variation-of-bwt-runs) did not establish priority.

Run `python3 -B BBWT/notes/oscillation_check.py` and `lake env lean -DwarningAsError=true BBWT/notes/Oscillation.lean`. The Python tests check complete baseline outputs, the changing interval and exact profiles, plus the sampled sweep and its projection from suffix factorizations. Lean checks the transition calculation and arithmetic. The word classification and upper bounds are not fully formalized.
