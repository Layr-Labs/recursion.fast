from pathlib import Path
import subprocess, functools, math, bisect, json
H=(26,25,23)
W=(21,16,14)
T=(1415602856041,828140770365,943440272642)
S=([24]*9+[25]*3+[26]+[28]*13,[24]*4+[25]*2+[26]*2+[28]*17,[24]*2+[25]*3+[28]*18)
def laws(w,s,rows):
    for t,seq,r in zip(w,s,rows):
        output=subprocess.check_output(['./price',str(t),str(r),*map(str,seq)])
        a=[(int(x),float(y)) for x,y in (z.split() for z in output.splitlines())]
        assert abs(sum(p for x,p in a)-1)<1e-10
        yield a
def solve(w,s,rows,front,thr):
    a,b,c=laws(w,s,rows)
    expected=front+sum(sum(x*y for x,y in z) for z in [a,b,c])
    x3,p3=zip(*c)
    from itertools import accumulate
    cdf=list(accumulate(p3))
    cost=[2**64/t for t in thr]
    @functools.lru_cache(None)
    def final(rem):
        index=bisect.bisect_right(x3,rem)
        return cost[-1]/cdf[index-1] if index else math.inf
    def stop(law,rem,price,f):
        best=math.inf
        total=price
        mass=0
        cut=None
        for x,y in law:
            val=f(rem-x)
            if val>=best:break
            total+=y*val
            mass+=y
            best=total/mass
            cut=x
        return best,cut
    @functools.lru_cache(None)
    def mid(rem):return stop(b,rem,cost[1],final)[0]
    out=dict(unselectedMean=expected,nonceExpectation={})
    for cap in [51199,52000,53000,54000,54700]:
        best,cut=stop(a,cap-front,cost[0],mid)
        out['nonceExpectation'][str(cap)]=best
    return out
if __name__=='__main__':
    d={'acceptedLayout':solve(W,S,(340,256,240),13300,T),
       'hypothetical192':solve(W,[[24]*h for h in H],(340,256,240),13300,T)}
    print(json.dumps(d,indent=2))
