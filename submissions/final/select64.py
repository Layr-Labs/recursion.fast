import ast,re,json,bisect,functools,itertools
from pathlib import Path
from model_check import laws
s=Path('source/lean/Lvm6Params17BS.lean').read_text()
seq=ast.literal_eval(s.split('def mchgBytesList')[1].split(':=')[1].split('/--')[0].strip())
w=[x[::-1] for x in seq]
qs=[21,17,14]
ts=[1799332952872,23846631314155,41389532773586]
A,B,C=laws(qs,w,[0,0,240])
t=[2**64/x for x in ts]

y,p=zip(*C)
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
def mid(rem):return stop(B,rem,t[1],last)
def estimate(n):
 cap=n-21460
 cost,cut,p=stop(A,cap,t[0],lambda rem:mid(rem)[0])
 keys=[]
 for x,y in A:
  if x>cut:break
  k=mid(cap-x)[1]
  if not keys or keys[-1][1]!=k:keys.append((x,k))
 print('cap',n,'mean hashes',round(cost),'target',cut, round(p,4), 'last',keys[-3:], 'minP L1/L2',round(mid(cap-cut)[2],4),round(min(t[2]/last(cap-i-mid(cap-i)[1]) for i,y in A if i<=cut),4))
if __name__=='__main__':
 print(t)
 for n in [51199,51129,51079,51039,51011,50983,50955,50927,50899,50871,50843,50815,50787]:estimate(n)
