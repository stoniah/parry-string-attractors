# Bounded BBWT paths in Presburger arithmetic

Research draft, 30 December 2026. A hand proof with [finite checks](check_logic.py). See the [literature and priority review](../../research/log/2026-12-30.md). The approach uses known results about Lyndon factorization and unary counting.

## What can be decided?

A finite word family $w_{\mathbf t}$ over a **fixed finite ordered alphabet** is Presburger-definable if its parameter domain, its length and its letter at position $i$ are specified by first-order formulas over the natural numbers with addition and order. The parameter $\mathbf t$ is a fixed-length tuple. Use one predicate per letter and require $0\le i<|w_{\mathbf t}|$. We use zero-based positions.

For instance, $a^m b^n c^m$ is such a family. So is an alternating word truncated to length $m$, since congruences modulo constants are definable. Formula construction is effective throughout.

**Theorem.** Forward BBWT and rotation by a variable cut $0\le c\le |w|$ preserve this class of families. Inverse BBWT does not preserve it, even over two letters.

Three consequences use rotations of cost zero.

1. For two given families, reachability using at most a fixed number $d$ of forward transforms is Presburger-definable in the parameters. So is reachability by up to $d_1$ forward transforms followed by up to $d_2$ inverse transforms, for fixed $d_1,d_2$.
2. Fix a letter $p$ and a constant $q$. On words containing at most $q$ letters other than $p$, arbitrary mixtures of forward and inverse moves of **any fixed cost bound** are decidable uniformly in the length. The set of multiplicities of $p$ at which a fixed diameter bound holds for a fixed multiset of exceptional letters is effectively ultimately periodic. This works for either directed or two-way diameter.
3. For a fixed suffix $z$ with all its letters greater than $a$, and a fixed budget $d$, the values of $m$ admitting lexicographic descent from $a^m z$ within that budget are effectively ultimately periodic, even with both transforms allowed. The [direct argument for two moves](descent.md) gives explicit bounds on the period and threshold that this argument does not provide in such a simple form.

Here $d$ is fixed **before** building a formula. This gives no polynomial bound on unrestricted directed diameter. It also gives no efficiency guarantee for the decision procedure.

## Proof of forward closure

**Factor intervals.** Equality and strict lexicographic comparison of two substrings are first-order tests on their endpoints. Test for a proper prefix, or quantify the first differing offset and require agreement at every earlier offset. All index expressions use only addition and order. Thus an interval is Lyndon if it is nonempty and smaller than each nonempty proper suffix.

The Chen–Fox–Lyndon factors are exactly the Lyndon intervals maximal under containment. This characterization is part of the established logical approach to Lyndon factorization. See [Goč, Saari and Shallit, Sections 2 and 4](https://arxiv.org/abs/1207.5124). Here is a finite-word proof.

If $uv$ and $vw$ are Lyndon with $u,v,w$ nonempty, then $uvw$ is Lyndon. Indeed $uv<v$ is decided by a mismatch before $v$ ends, so $uvw<vw$. All later suffixes are larger by the Lyndon property of $vw$. A suffix starting strictly inside $u$ loses to $uvw$ by the same mismatch argument applied to $uv$. Thus overlapping Lyndon intervals have Lyndon union, with containment immediate. If a Lyndon interval crossed a factor boundary, taking its union with the factors it meets would produce a Lyndon concatenation of at least two consecutive factors. This contradicts uniqueness of the nonincreasing Lyndon factorization. Consequently every Lyndon interval lies in one factor, proving the characterization. Maximality is a first-order quantification over two more endpoints.

**Rows.** Index a rotation by its starting position $i$ in the input. If $[l,r)$ is the unique maximal Lyndon interval containing $i$, its row is the two-piece string

$$
u_i=w[i..r)\,w[l..i).
$$

The row's last letter lies at $i-1$ for $i>l$ and at $r-1$ for $i=l$. Both are definable. Compare two periodic rows $u_i^\omega,u_j^\omega$ by comparing $u_i u_j$ with $u_j u_i$. These are concatenations of four known intervals. Reading a symbol at an offset requires just a finite case split and linear equations, including for empty pieces.

For completeness, encode letters by digits $1,\ldots,|\Sigma|$ in a base $b>|\Sigma|+1$. The numerical value of the repeating fraction for a row $u$ is $[u]_b/(b^{|u|}-1)$. Cross multiplication gives precisely the sign of $[uv]_b-[vu]_b$. This justifies the comparison mathematically. No variable exponent occurs in the formula. Tied periodic rows have equal last letters by looking at the end of a common period. Break ties by $i$.

**Ranks.** For a fixed $i$, the predicate that position $j$ contributes a strictly earlier row in that total order is Presburger-definable. The one variable being counted is **$j$ alone**. All factor endpoints are quantified inside the predicate. By [Schweikardt's unary counting theorem](https://arxiv.org/abs/cs/0211022), the relation saying $k$ equals the number of such $j$ is again Presburger-definable. The count is finite since $j$ ranges over input positions. The output at $k$ is the last letter of the unique row of rank $k$. This proves forward closure, including the empty word with no valid positions.

**Rotations.** For length $n$ and left cut $0\le c\le n$, output position $i$ reads $i+c$ if $i+c<n$, and $i+c-n$ otherwise. Bounding the cut this way represents every rotation, including the empty case, without taking a remainder by a variable modulus.

**Scope clarification, 31 December.** An unrestricted independent offset would make the theorem false. For $n>0$, rotating $ba^{n-1}$ by $c$ puts $b$ first exactly when $n$ divides $c$. Quantifier elimination would give one eventual period $P>0$ in $c$ for all fixed $n$, with a threshold depending on $n$. Choose $n=P+1$ and a sufficiently large multiple of $n$ to contradict it. The bounded cuts used here realize every rotation.

## Applications to paths

For each possible number of forward calls up to $d$, quantify a bounded cut before each call and one after the last. Compose the letter predicates as above and require equal lengths and equal letters at every position. A possible final segment of inverse calls can be treated by building a forward path from the target and requiring a common endpoint. Reversing free rotations is permitted. This works even for families without a bound on the number of exceptional letters.

With a fixed bound $q$ on exceptions, every intermediate word can instead be named by a fixed tuple. Enumerate the finitely many ordered lists of exceptional letters $c_1,\ldots,c_s$, $s\le q$, and use gap variables for

$$
p^{g_0} c_1 p^{g_1} c_2 \cdots c_s p^{g_s}.
$$

Every such family is definable. Transforms and rotations preserve the number and multiset of exceptions. The forward edge relation on these tuples is definable by forward closure, and the inverse relation is obtained by swapping its arguments. Existentially quantify the finitely many intermediate tuples for a fixed path budget. Universal quantification over source and target tuples with the specified content gives the diameter test. Strict descent uses an existential choice of target and a lexicographic comparison. Finally, one-variable Presburger sets are effectively ultimately periodic by quantifier elimination into linear inequalities and congruences.

## Why the inverse needs a restriction

Consider the two-parameter family of last columns $L=b^x a^y$, with $a<b$ and $x,y>0$. Inverse LF is addition of $x$ modulo $x+y$ because stable sorting lists positions $x,\ldots,x+y-1,0,\ldots,x-1$. There are $\gcd(x,y)$ cycles. Each supplies one Lyndon factor of the inverse. The [cycle rule](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Manzini.2) therefore gives

$$
I(b^x a^y)\ \text{is Lyndon}\quad\Longleftrightarrow\quad \gcd(x,y)=1.
$$

This calculation is closely related to the classical binary [Christoffel word and clustering results](https://pages.di.unipi.it/rosone/Papers/MRRS_WORDS2017.pdf). The point here is the logical consequence.

If the inverse family were definable, its Lyndon predicate would define coprimality. After Presburger quantifier elimination there would be a common positive period $P$ in $y$ for all fixed $x$, past a threshold allowed to depend on $x$. Indeed all inequalities eventually stabilize for fixed $x$, and the finitely many congruences have constant moduli. Take $x=P+1$ and a sufficiently large multiple $y$ of $x$. Then $y$ is not coprime to $x$ while $y+P$ is. This contradicts periodicity.

This obstruction concerns a uniform description of all inverse output letters. It leaves open how much information about inverse paths can be recovered without describing those words.

## Reproduction

Run `python3 -B BBWT/notes/check_logic.py` from the repository root. The script constructs all Lyndon intervals, retains maximal ones, and counts earlier rows using the concatenation comparison. It matches the separate periodic-row implementation on all 29,524 ternary words through length 9. On all 4,096 pairs $1\le x,y\le64$ it checks the inverse-LF shift, the number of decoded factors and the coprimality criterion. These checks do not formalize quantifier elimination or the closure theorem.
