from frontier59 import *
from collections import Counter
from math import fsum
# Post-hoc cuts for the actual l58 stopping strategy. No fitting/search dependence on sample seeds.
lengths,limits=e.policy(F)
states={0:1.}
for i,d in enumerate(e.LEVELS):
    nxt=Counter()
    for used,p in states.items():
        ok=[(b,m) for b,m in d if b<=limits[i](lengths[-1]-used)]
        z=fsum(m for b,m in ok)
        for b,m in ok:nxt[used+b]+=p*m/z
    states=nxt
assert abs(sum(states.values())-1)<1e-9
content=fsum(b*m for b,m in states.items())
# Merge cells of mass <=1e-13 into preceding interval for speed, round up to next supported size.
p=0;sizes=[];masses=[];err=0
for b,m in sorted(states.items()):
    p+=m
    if m>1e-13 or b==max(states):sizes.append(b);masses.append(p);p=0
cdf=[0]
for m in masses:cdf.append(cdf[-1]+m)
err=fsum(b*m for b,m in zip(sizes,masses))-content
print('DP support',len(sizes),'round-up mean correction',err,'deployed padding',size-content-14751)
best=[0]+[float('inf')]*len(sizes)
for j in range(1,65):
    best=[float('inf')]+[min(best[k]+b*(cdf[i+1]-cdf[k]) for k in range(j-1,i+1)) if i+1>=j else float('inf') for i,b in enumerate(sizes)]
    if j in (1,4,8,12,13,14,16,20,32,64):
        print('cuts',j,'padding',best[-1]-content,'gain',(size-best[-1]-14751)*mean)
print('infinite cuts gain, unchanged fits',(size-content-14751)*mean)
