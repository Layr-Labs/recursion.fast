"""Independent finite cascades from freshly sampled position sets, conditional draws and fallback."""
from pathlib import Path
import bisect,collections,itertools,json,math,random,re,sys
r=Path(__file__).resolve().parent
candidate=json.loads((r/'policy.json').read_text())
parent=json.loads((r/'parent-policy.json').read_text())
cdfs=[]
for i in range(3):
 rows=[(n,p) for j,n,p in (map(int,l.split()) for l in (r/'holdout.hist').read_text().splitlines()) if j==i]
 assert sum(p for n,p in rows)==600000
 cdfs.append(([n for n,p in rows],list(itertools.accumulate(p/600000 for n,p in rows))))
def estimate(d,repetitions=250000):
 rng=random.Random(170139);bins=collections.Counter();over=0;hashes=0;query_cost=[2**64/t for t in (1642942618660,11607141741667,30634053343870)]
 tables=[([a for a,b in d['rows'][str(i)]],[b for a,b in d['rows'][str(i)]]) for i in (1,2)]
 for _ in range(repetitions):
  rem=d['cap']
  for i,(xs,cdf) in enumerate(cdfs):
   if i==0:target=d['first']
   else:
    keys,vals=tables[i-1];j=bisect.bisect_right(keys,rem)-1;target=min(rem,vals[j] or rem) if j>=0 else rem
   ix=bisect.bisect_right(xs,target);a=min(1.,cdf[ix-1]) if ix else 0.
   limit=(256,4096,1000000)[i]
   k=1 if a==1 else int(math.log1p(-rng.random())/math.log1p(-a))+1 if a else limit+1
   hashes+=min(k,limit)*query_cost[i]
   y=rng.random()*a if k<=limit else a+(1-a)*(-math.expm1(math.log1p(-rng.random())/limit))
   rem-=xs[min(len(xs)-1,bisect.bisect_left(cdf,y))]
  if rem<0:over+=1
  else:bins[14767+d['cap']-d['cuts'][bisect.bisect_right(d['cuts'],rem)-1]]+=1
 return dict(samples=repetitions,overflows=over,meanBytes=sum(x*n for x,n in bins.items())/sum(bins.values()),queryMi=hashes/repetitions/2**20,counts=dict(sorted(bins.items())))
print(json.dumps({k:estimate(v) for k,v in [('smaller-field prototype',parent),('candidate',candidate)]},indent=2))
