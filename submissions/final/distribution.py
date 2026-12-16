"""Independent stochastic check of the selection law. Run after generate.py."""
import random,math,statistics
from select64 import A,B,C,t,json,Path,bisect,itertools
policy=json.loads(Path('policy.json').read_text())
keys,limits=zip(*policy['second'])
def distribution(law):
    sizes,ps=zip(*law)
    return sizes,list(itertools.accumulate(ps))
D=list(map(distribution,(A,B,C)))
def draw(i,cap):
    values,cdf=D[i]
    j=bisect.bisect_right(values,cap)
    assert j>0
    mass=cdf[j-1]
    # Each attempted nonce has probability <threshold>/2^64 times mass.
    hit=1+int(math.log1p(-rng.random())/math.log1p(-mass/t[i]))
    x=values[bisect.bisect_left(cdf,rng.random()*mass)]
    assert x<=cap
    return x,hit
rng=random.Random(0x50c0de)
N=200000
sizes=[];work=[];failed=0
for _ in range(N):
    a,n=draw(0,policy['first'])
    b,m=draw(1,limits[bisect.bisect_right(keys,a)-1])
    c,k=draw(2,policy['subtotal']-a-b)
    length=policy['front']+a+b+c
    assert length<51200
    if max(n,m,k)>134086656:failed+=1;continue
    sizes.append(length)
    work.append(sum(((v+65535)//65536)*65536 for v in (n,m,k)))
def report(data):
    q=statistics.quantiles(data,n=100,method='inclusive')
    return dict(mean=statistics.fmean(data),median=q[49],p90=q[89],p99=q[98],max=max(data))
x=dict(simulations=N,unresolved_before_window_cap=failed,completed_model_bytes=report(sizes),completed_model_windowed_trials=report(work))
print(json.dumps(x,indent=2))
