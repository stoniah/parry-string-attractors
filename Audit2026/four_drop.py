"""Test all-below routes under uniformly sampled row orders, decoupled between calls."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from random import Random
r=Random(1872)
def out(A,B,C,D,x,perm=None):
 assert 0<=x<=A
 z=A-x
 P=r.sample(range(4),4) if perm is None else perm
 V=sorted(zip([x,B,C,D],P),key=lambda p:(-p[0],p[1]))
 (a,b,c,d),p=zip(*V)
 _,i,j,l=[sum(y>u for y in p[:m]) for m,u in enumerate(p)]
 Y=[a-b-i,2*(b-c)+i-j,3*(c-d)+j-l,4*d+l+z]
 assert min(Y)>=0 and sum(Y)==A+B+C+D
 return Y
def S(y):return sorted(y,reverse=True)
def H(y):return sum(y)-max(y)
def drop(y):return out(*S(y),min(y))
def sub(A,b,c,d):
 a,b,c,d=out(A,b,c,d,7)
 if c>=3:return drop([a,b,c,d])
 return drop(out(d,a,b,c,4))
def reduce(y):
 A,b,c,d=S(y)
 if d:return drop(y)
 if b-c>=2 and c>=4:return drop(out(*S(y),2))
 if c<=3:return sub(A,b,c,d)
 a,b,c,d=out(*S(y),0)
 return sub(d,b,max(a,c),min(a,c))
def forward(y):
 A,B,C,D=S(y)
 A,B,C,D=S(out(A,B,C,D,B))
 P=r.sample(range(4),4)
 def f(x): return out(A,B,C,D,x,P)
 def i(x):v=f(x);return v.index(max(v))
 ls=[0,C,A]
 a,b=next((x,z) for x,z in zip(ls,ls[1:]) if i(x)!=i(z))
 while b>a+1:
  m=(a+b)//2
  if i(m)==i(a):a=m
  else:b=m
 def score(x):v=S(f(x));return v[0]-v[1]
 a,b,c,d=S(f(min([a,b],key=score)))
 assert a-b<=3
 A,B,c,d=S(out(c,b,a,d,d))
 assert c<=3 and d<=2
 # solve IVT by exact piecewise formula
 if A<=3*B:n,e=A-B,12
 elif A<=5*B:n,e=A+4*B,7
 elif A<=23*B:n,e=A+13*B,6
 else:n,e=A-11*B,2
 x=max(c,(n+e//2)//e)
 a,b,c,d=S(out(A,B,c,d,x))
 a,b,c,d=S(out(a,b,c,d,(a+b)//2))
 z=out(a,b,c,d,b)
 assert H(z)<=363
 return z
h=0
for _ in range(5000):
 y=[r.randrange(1<<r.randint(1,80)) for j in range(4)]
 if sum(y)<=40:continue
 y=forward(y);h=max(h,H(y))
 while H(y)>30:
  z=reduce(y)
  assert H(z)<H(y)
  y=z
print('max H',h)
