import collections,itertools,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
for h in range(1,4):
 for q in range(1,5):
  xs=collections.Counter()
  for positions in itertools.product(range(2**h),repeat=q):
   nodes=set(positions);u=len(nodes);s=0
   for i in range(h):
    s+=sum((v^1) not in nodes for v in nodes)
    nodes={v//2 for v in nodes}
   xs[264*u+(228*s+7)//8]+=1
  data=dict((int(n),float(v)) for n,v in (l.split() for l in subprocess.check_output([root/'trie-law',str(h),str(q),'264'],text=True).splitlines()))
  assert set(data)==set(xs) and all(abs(data[v]-w/(2**(h*q)))<1e-14 for v,w in xs.items())
print('12 exhaustive small-tree comparisons passed.')
for i in range(3):
 a=[(int(n),float(v)) for n,v in (l.split() for l in (root/f'costs{i}.txt').read_text().splitlines())];b=[(x,p) for x,p in a if p>1e-10]
 print(i,round(sum(x*p for x,p in a),3),len(b),sum(p for x,p in a if p<=1e-10))
