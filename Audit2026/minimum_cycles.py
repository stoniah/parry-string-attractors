if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import permutations, product
from collections import Counter
import random,time
def inv(w):
  # LF via ordered locations (psi), sorted ties by stable position.
  psi=sorted(range(len(w)),key=w.__getitem__)
  starts=[True]*len(w)
  cycles=[]
  for i in range(len(w)):
    if not starts[i]:continue
    u=[]; j=i
    while starts[j]:
      starts[j]=False
      j=psi[j]
      u.append(w[j])
    assert i==j
    cycles.append(''.join(u))
  return ''.join(reversed(cycles))
def sig(w):
  i=w.index('a')
  v=w[i:]+w[:i]+'a'
  return v[:-1].replace('0',''),tuple(int(v[j+1]=='0') for j,c in enumerate(v[:-1]) if c!='0')
def expand(o,g):return ''.join(c+'0'*x for c,x in zip(o,g))
def choices(o,g):
  w=expand(o,g)
  for j,c in enumerate(o):
    for t in range(min(g[j],3)+1):
      i=w.index(c)+1+t
      yield sig(inv(w[i:]+w[:i]))
def allorders():return ('a'+''.join(c) for c in permutations('bcd'))
if __name__=='__main__':
  start=time.time()
  opts={}; count=0; cntnew=Counter()
  ok=set()
  for o in allorders():
    for g in product(range(10),repeat=4):
      u=sig(expand(o,g))
      if sum(u[1])<=1:
        ok.add(u);continue
      q=list(choices(o,g))
      count+=len(q)
      opts.setdefault(u,set()).add(frozenset(q))
    print(o,len(opts),count,time.time()-start,flush=True)
  print(sum(map(len,opts.values())),len(ok))
  for l in range(3):
    good={u for u,fams in opts.items() if all(not ok.isdisjoint(S) for S in fams)}
    print('layer',l+1,len(good-ok));ok|=good
  assert len(ok)==96
  r=random.Random(310121)
  for i in range(5000):
    o=r.choice(list(allorders()))
    g=[r.randrange(10) for _ in range(4)]
    h=[x+6*r.randrange(1,51) if x>=4 else x for x in g]
    a=list(choices(o,g));b=list(choices(o,h))
    assert a==b,(o,g,h,a,b)
  print('Padding OK',time.time()-start)
  # A lower threshold would confuse a nonempty prefix with an empty one.
  def signature(g):
    return sig(inv(expand('abcd',g)[4:]+expand('abcd',g)[:4]))
  assert signature([3,0,0,1]) != signature([9,0,0,1])
