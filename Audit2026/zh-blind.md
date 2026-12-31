# Blind review of distance to exposure

Independent verdict from the supplied definitions alone. The following cases admit a one-edge proof. The general upper bound is unresolved here.

## A sufficient condition

Write M for the largest high letter. Suppose a split z=CD gives B(D p C)=x b p T for a high letter x and a high word T. Then W=b p T x satisfies S(W)=z. Put E=I(Tx). For a high word U, B(U p b)=b p B(U). Indeed p b is a Lyndon factor below every high factor of U, and its two rows beginning p and bp precede every high row. Consequently I(W)=E p b and R I(W)=b E p. The last row of this latter column has predecessor p and first letter M by its rank. Hence its p-cycle has length at least two and its Lyndon representative begins pM. It must be the last factor. Thus S(I(W)) starts with M, giving the desired edge.

## Applications

* Any z starting bb works with C=bb. The three rows pbb, bpb, bbp precede all high rows, so B(D p bb)=b b p B(D).
* Suppose z starts b h with h>b, ends in b, has no consecutive b, and every letter following a b in D=z[2:] is at least h. Then C=b h works. The word D ends in exactly one b, giving a singleton b as its final Lyndon factor. Each other b in D is followed within its Lyndon factor by a letter at least h, since nontrivial Lyndon words cannot end in b and no second singleton b is present. Every such periodic row is greater than b h p. The initial rows of B(D p b h) are therefore p b h, the singleton b, and b h p, with predecessors h b p. This includes every binary high word with no consecutive b that starts and ends in b.
* Any unexposed z=b H b ending bb is within two edges. In fact J(b K b)=b I(K) b for every high K, since R(b K b)=b b K and B(I(K)b b)=b b K. Take K=B(H), which starts with b because H ends b. Then b K b starts bb and the first case applies.

## Failed stronger inference

For C=b the correct identity is B(D p b)=b p B(D), hence W=p B(D) b. Dropping the trailing b gives a spurious proof of exposure. In fact I(W)=I(B(D)b) p and S(I(W))=I(I(B(D)b)). For p=a and z=bcb this gives W=abcb, I(W)=bcba, S(I(W))=bcb. This defeats the proposed witness, not the one-edge conjecture. The split C=bc works here. Also the action of J on b H b is on the interior H, leaving both bounding letters untouched.

## Extension to nontrivial trailing runs

Let q count the letters above b in z. More generally, if B(D p C)=x b^r p T with 1 ≤ r ≤ q, the same edge succeeds. We have W=b^r p T x and I(W)=I(Tx) p b^r because the rotations of p b^r all precede the high rows. Hence R I(W)=b I(Tx) p b^(r−1), where p has one of the q final row ranks. Every such rank starts with a letter above b, proving exposure.

For z=b h D ending in a run of r copies of b (h>b), suppose that each b in D outside the terminal run is followed by a letter at least h. Taking C=b h gives B(D p C)=h b^r p T by the singleton argument. This proves one step whenever r ≤ q. If r>q, there are at least two trailing copies, so the two-step argument applies.
