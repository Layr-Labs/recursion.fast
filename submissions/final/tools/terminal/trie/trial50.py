"""Uniform position and gate work, including the finite nonce widths.
Only the mathematical search is modeled, not the SIMD batch granularity."""
from model import *
from itertools import accumulate
import random
def compare(cap,front,cuts,n):
    rng=random.Random(51199)
    pol=Policy(cap-front,[0],1)
    @functools.lru_cache(None)
    def law(i,b):
        t=pol.solve(i,b)[1]
        c,p=zip(*[(x,y) for x,y in pol.law[i] if x<=t])
        a=list(accumulate(p))
        return c,a,math.log1p(-a[-1]*LANES[i]/2**64)
    work=[];freq=defaultdict(int);fail=0
    for _ in range(n):
        rem=pol.cap;w=0;overflow=False
        for i,bits in enumerate([37,35,36]):
            vals,dist,log=law(i,rem)
            trials=1+int(math.log1p(-rng.random())/log)
            gate=1+int(math.log1p(-rng.random())/math.log1p(-2**-23))
            overflow|=trials>2**bits or gate>2**27
            w+=trials+gate
            rem-=vals[bisect.bisect_left(dist,dist[-1]*rng.random())]
        if overflow:fail+=1
        work.append(w)
        freq[cap-cuts[bisect.bisect_right(cuts,rem)-1]]+=1
    work.sort()
    print(cap,'n',n,'finite slot overruns',fail,'mean, p50, p90, p95, p99 in millions:',[round(u/1e6,1) for u in [sum(work)/n]+[work[int(p*n)] for p in [.5,.90,.95,.99]]],flush=True)
    print('  probabilities per size', {k:round(v/n,4) for k,v in sorted(freq.items())})
    print('  exceed 100/150/200/300/500M', [round(1-bisect.bisect(work,j*10**6)/n,4) for j in [100,150,200,300,500]])
compare(51199,13357,[0,72,144,240,384,600],250000)
