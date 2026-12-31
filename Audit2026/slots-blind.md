# Blind review of distance to exposure

Independent argument from the supplied model only. Use zero-based row indices. Write B for the transform, I its inverse, L=R^{-1}. For Q on the enlarged alphabet write I(Q)=D'pC'. If Q ends in p then C' starts with a largest letter, since the row beginning at that letter has p as predecessor. A second sufficient test is that some LF cycle avoids p and that there are no fixed b rows. Indeed then D' is nonempty and ends above b. Every non-singleton Lyndon factor on the high alphabet ends above its first letter, and a singleton b would be a fixed b row. Applying either test to Q=R(U) exposes S(U).

## Initial verdict

Confirmed distance at most one for h=1,2. A common proof also works for arbitrary h when z starts bb. The following arguments do not settle h=3 for words starting b x with x>b.

For every cut z=CD put W=L(B(DpC)), so S(W)=z. Test U=I(W) or B(W), both valid by the two orientations of a type 2 edge.

* If z starts bb take C=bb. The first three rows of B(Dpbb) belong to pbb and are ordered pbb, bpb, bbp, before all rows contributed by D. Thus W=b p B(D) b. In I(W) the first two rows make the factor pb, the final Lyndon factor. Now R(I(W)) ends in p, proving the claim.
* For h=1 write z=b^i x b^t with i,t positive. Take C empty. Then W=b^t x b^i p, I(W)=b^i p x b^t. Indeed LF goes from 0 through t, then to the last row, then to 0, with all remaining rows fixed. Thus R(I(W))=b^{i+1} p x b^{t-1}. The p cycle is the initial interval of i+2 rows. All remaining rows lie outside it and there is no fixed b.

### Two larger letters

The only remaining closed words are z=b x b^s y b^t with s≥0, t≥1, and x,y>b. Take C=b. The first two rows contributed by pb give
W=p B(x b^s y b^t) b=p b^t y b^q x b^r.
Here (q,r)=(s−1,2) if s>0 and x<y, and (s,1) otherwise. Indeed if s>0, the factors before the terminal b singletons are x and b^s y. The singleton x precedes the y row exactly if x<y. If s=0 the transform of xy is yx regardless of order.

If s=0 and x>y instead take C empty. Then W=b^t y x b p by sorting the rotations of bxy and the t singleton b factors. LF follows 0 through t, then t+2, t+1, t+3 and back to 0. Hence I(W)=p x b y b^t and R(I(W))=b p x b y b^{t−1}. The initial two rows form the p cycle, leaving the other rows outside with no fixed b.

In all other cases W is a single Lyndon factor. Set N=|W| and define a=1 if x≤y and 0 otherwise. Its high rows are ordered x before y precisely when a=1, because in a tie the suffix b^r p... is smaller than b^q x... regardless of q,r. The final row contributes b, even if q=0 since in this case x≤y. The b rows immediately before p come first among b rows, contributing b^{r−1} x after the initial p row contributes b. Thus
Q=R(B(W))=b^{r+1} x M b^k T b^d
with {M,T}={p,y}. To obtain k, merge the t rows b^i y... and the q rows b^i x... by decreasing i, ties x first when a=1. Each list contributes its non-b predecessor at its first row. If q=0, y is instead contributed by the x row after all t rows. This gives
- M=p if t>q or t=q and a=0. Then k=t−q−a, d=2q−1+a.
- M=y otherwise. Then k=q−t−1+a, d=2t−a.

No b is fixed, because a b row at index j has LF value j+1 minus the number of earlier non-b symbols, and x,M are consecutive. The p cycle flows through 0 to x and jumps to N−1−a, since the first x occurrence in Q wins any tie. Writing c=N−1−d for the index of T, the jump lands at c+(d−a). Past c the b rows move down by two. Between M and T they move down by one. In the first case d−a=2q−1, so the path reaches c−1 and then M=p, including when q=0. In the second case d−a=2(t−a)≥0, so it reaches T=p. In both cases the y occurrence in Q is outside the p cycle, proving exposure.

### Type 1 check

Neither orientation can expose a closed word in one step. If z is closed Rz starts bb, so the inverse ends bb and J(z) is closed. Conversely if J(y)=AD=z is closed, DA ends b (when D is nonempty D already ends in b and the final factor A cannot exceed b in nonincreasing order). The case D empty would require a Lyndon word starting and ending in b of length >1. Thus A=b and DA ends bb. Consequently Ry starts bb, so y is closed.

### Reproduction of exploratory checks

Python 3.11.12, deterministic. Run the block with python3 on stdin. The first 1,600 tests check the formulas including the exception. The second loop checks prescribed cuts for h=1,2 and all cuts in both orientations for h=3, with initial b-run length one. Results were 8, 288, 17,496 words respectively, zero failures. Exhaustive only within the listed parameter ranges, and repeated larger alphabets give some order-isomorphic duplicates. The length of any transformed word here is at most 44, so 100 repetitions per rotation suffice by periodicity. The independent small oracle obtains factors by repeatedly removing the lexicographically least suffix and inverts by sorting positions stably. No time bounds for a production implementation are inferred.

```python
def I(x):
 l=sorted(range(len(x)), key=lambda a:x[a])
 out=''
 mark=set()
 for r in range(len(x)):
  if r in mark: continue
  s=''
  while r not in mark:
   mark.add(r)
   s+=x[l[r]];r=l[r]
  out=s+out
 return out
def B(x):
 A=[]
 while x:
  k=min(range(len(x)), key=lambda i:x[i:])
  a=x[k:];x=x[:k]
  for i in range(len(a)):
   A.append((a[i:]+a[:i])*100)
 return ''.join(w[-1] for w in sorted(A))
def R(x): return x[-1]+x[:-1]
def L(x): return x[1:]+x[:1]
def S(x):
 d,c=I(R(x)).split('0')
 return c+d
def E(x): return x[0]!='1' or x[-1]!='1'
def gen(z):
 for i in range(len(z)+1):
  w=L(B(z[i:]+'0'+z[:i]))
  assert S(w)==z
  yield i,w,I(w),B(w), S(I(w)),S(B(w))
from itertools import product
for x,y,s,t in product('23','23',range(20),range(1,21)):
 z='1'+x+'1'*s+y+'1'*t
 g=gen(z);first=next(g)
 if s==0 and x>y:
  assert first[1]=='1'*t+y+x+'10'
  assert first[2]=='0'+x+'1'+y+'1'*t
  assert E(first[4])
  continue
 _,w,_,v,_,out=next(g)
 q,r=(s-1,2) if s and x<y else (s,1)
 a=int(x<=y)
 assert w=='0'+'1'*t+y+'1'*q+x+'1'*r
 if t>q or t==q and a==0:M,T,k,d='0',y,t-q-a,2*q-1+a
 else:M,T,k,d=y,'0',q-t-1+a,2*t-a
 assert R(v)=='1'*(r+1)+x+M+'1'*k+T+'1'*d
 assert E(out)
print('1600 passed')
from itertools import product
for h in range(1,4):
 n=0
 for letters in product('234'[:h],repeat=h):
  for gs in product(range(9),repeat=h):
   if gs[-1]==0:continue
   n+=1
   z='1'+''.join(x+'1'*k for x,k in zip(letters,gs))
   if h==1 or (h==2 and gs[0]==0 and letters[0]>letters[1]):
    assert E(next(gen(z))[4])
   elif h==2:
    g=gen(z);next(g); assert E(next(g)[5])
   elif not any(E(u) or E(v) for i,w,x,y,u,v in gen(z)):print("FAIL",z);break
 print(n)
```
