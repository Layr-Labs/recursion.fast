"""Evaluate conditional opening stopping thresholds derived from a complete binary trie."""
from pathlib import Path
import bisect, functools, json, math, sys
from collections import defaultdict
root=Path(__file__).resolve().parent
LANES=[1660198132846, 11607141741667, 30634053343870]
LIMIT=[256,4096,1000000]
FRONT=14767

def laws():
    out=[]
    for lev in range(3):
        rows=[(int(a),float(b)) for a,b in (line.split() for line in (root/f'costs{lev}.txt').read_text().splitlines())]
        keep=[(x,p) for x,p in rows if p>1e-13];s=math.fsum(p for x,p in keep)
        assert 0 <= 1-s < 1e-11
        out.append([(x,p/s) for x,p in keep])
    return out

class Policy:
    def __init__(self,cap,cuts,price):
        self.cap=cap;self.cuts=cuts;self.price=price;self.law=laws()
        self.solve=functools.lru_cache(None)(self._solve)
    def _solve(self,stage,remaining):
        if remaining<0:return math.inf,0
        if stage==3:return -self.cuts[bisect.bisect_right(self.cuts,remaining)-1],0
        mass=0.0;total=self.price*2**64/LANES[stage];best=math.inf;threshold=0
        for x,p in self.law[stage]:
            future=self.solve(stage+1,remaining-x)[0]
            if future>=best:break
            total+=p*future;mass+=p
            best=total/mass;threshold=x
        return best,threshold
    def measure(self):
        start={self.cap:1.0};costs=[];fallback=[];over=0.0
        for stage,law in enumerate(self.law):
            n=LIMIT[stage];out=defaultdict(float);work=0.0;missmass=0.0
            for rem,pr in start.items():
                if pr<1e-19:continue
                target=self.solve(stage,rem)[1] or rem
                a=min(1.0,math.fsum(p for x,p in law if x<=target));miss=(1-a)**n;missmass+=pr*miss
                count=-math.expm1(n*math.log1p(-a))/a if 0<a<1 else (1 if a else n)
                work+=pr*count*2**64/LANES[stage]
                left=1.0
                for x,p in law:
                    right=max(0.,left-p)
                    weight=(1-miss)*p/a if x<=target and a else left**n-right**n
                    left=right
                    if weight>1e-20:out[rem-x]+=pr*weight
            start=out;costs.append(work/2**20);fallback.append(missmass)
        assert abs(math.fsum(start.values())-1.)<1e-9
        over=sum(p for rem,p in start.items() if rem<0)
        mean=self.cap+FRONT-sum(self.cuts[bisect.bisect_right(self.cuts,rem)-1]*p for rem,p in start.items() if rem>=0)
        return dict(mean=mean,queryMi=sum(costs),levelsMi=costs,fallback=fallback,overflow=over),start

def main():
    cap=int(sys.argv[1]);price=float(sys.argv[2]);cuts=[0,28,57,85,114,171,228,285,342,428,542,684,855]
    p=Policy(cap,cuts,price);out,slack=p.measure()
    print(json.dumps(dict(cap=cap,price=price,first=p.solve(0,cap)[1],**out)),flush=True)
if __name__=='__main__':main()
