import sys,bisect,json,itertools,functools
from pathlib import Path
sys.path.insert(0,'.')
import model_check as mc
r=Path(__file__).resolve().parent;z=json.loads((r/'schedule.json').read_text())
a,b,c=mc.laws(z['queries'],z['widths'],[340,256,240])
cap=z['max_payload']
t=[2**64/x for x in z['thresholds']]
y,p=zip(*c)
cdf=list(itertools.accumulate(p))
def last(rem):
 i=bisect.bisect_right(y,rem)
 return t[2]/cdf[i-1] if i else float('inf')
def stop(law,rem,price,rest):
 total=price;prob=0;cut=0;best=float('inf')
 for x,p in law:
  val=rest(rem-x)
  if val>=best:break
  total+=p*val;prob+=p;best=total/prob;cut=x
 return best,cut,prob
@functools.lru_cache(None)
def mid(rem):return stop(b,rem,t[1],last)
cost,cut,p=stop(a,cap,t[0],lambda rem:mid(rem)[0])
table=[mid(cap-i)[1] for i in range(cut+1)]
keys=[]
for j,k in enumerate(table):
 if not keys or keys[-1][1]!=k:keys.append((j,k))
print(cost,cut,p,keys[-4:],len(keys),mid(cap-cut))
print('smallest tail probability',min(t[2]/last(cap-i-table[i])for i in range(cut+1)))
(r/'policy.rs').write_text('const FIRST_LIMIT:usize='+str(cut)+';\nconst MIDDLE_LIMIT:&[(usize,usize)]=&'+str(keys)+';\n')
(r/'policy.json').write_text(json.dumps(dict(expectation=cost,first=cut,firstAcceptance=p,middle=keys),indent=1))
