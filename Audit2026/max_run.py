"""Independent reductions for a single maximum run. Restricted to the test sizes."""
from itertools import product
from collections import Counter
def B(w):
 assert len(w)<=14
 R=[]
 while w:
  v=min(w[i:] for i in range(len(w)))
  w=w[:-len(v)]
  for i in range(len(v)):
   u=v[i:]+v[:i]
   R.append(((u*28)[:28],u[-1]))
 return ''.join(t for _,t in sorted(R))
def I(w):
 P=sorted(range(len(w)),key=w.__getitem__)
 out=''
 seen=set()
 for j in range(len(w)):
  t=''
  while j not in seen:
   seen.add(j)
   j=P[j]
   t+=w[j]
  out=t+out
 return out
def S(w):
 d,c=I(w[-1]+w[:-1]).split('a')
 return c+d
def E(w):return w[0]!='b' or w[-1]!='b'
def empty(z):
 t=B(z)+'a'
 assert S(t)==z
 y=S(B(t))
 assert E(y)==(B(z)[-1]!='b' or B(B(z))[-1]!='b')
 return y
def certify(z):
 d=max(z)
 v=z[1:-1]
 if v.startswith('b') or v.endswith('b'):return 'lemma6'
 if E(empty(z)):return 'direct'
 assert z[z.index(d)-1]=='b'
 if v[0]!=d:
  assert B(v)[-1]=='b'
  return 'noninitial'
 i=z.rindex(d)+2
 if z[i-1]=='b':
  q=B(z[i:]+'a'+z[:i])
  w=q[1:]+q[0]
  assert S(w)==z and w[0]==d and w.endswith('bb')
  t=B(w)
  assert t.startswith('bb') and t[-1]==d and S(t).endswith('bb')
  return 'bracket'
 if v.count(d)==1:
  assert E(empty('b'+I(v)+'b'))
  return 'unique'
 r=v.count(d)
 assert B(v)==B(v[r:])+d*r
 t='b'+B(v)+'b'
 assert E(empty(t)) or B(B(v))[-1]=='b'
 return 'four'
if __name__=='__main__':
 for a,n in [('bcd',13),('bcde',10)]:
  c=Counter()
  for l in range(1,n-1):
   for j in range(1,l+1):
    for x in map(''.join,product(a[:-1],repeat=l-j)):
     for k in range(len(x)+1):
      c[certify('b'+x[:k]+a[-1]*j+x[k:]+'b')]+=1
  print(a,n,sum(c.values()),c)
