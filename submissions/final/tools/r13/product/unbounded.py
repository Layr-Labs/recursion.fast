"""Uncapped comparison, independent first-hit rules and no recall.
A finite score minimum exposes a linear objective at price cB/T.
Use monotonicity to restrict all possible exposing prices.
This is an analytical comparator only. No unbounded trials in the prover.
"""
from bisect import bisect_right,bisect_left
from bound import Q,UNIT,F,write,up,down
from optimal import Tape
from opening_law import histogram,TREES,FRONT,CAPS,evaluate
from math import prod
import itertools,functools

def solve(tapes,s,c,front):
    assert min(s,c)>0
    @functools.lru_cache(None)
    def stats(js):
        v=[t.first_hit(j) for t,j in zip(tapes,js,strict=True)]
        return front+sum(x for x,_ in v),sum(y for _,y in v)
    def cost(js):
        B,M=stats(js)
        return B*(s+c*M)
    def expose(js):
        B,M=stats(js)
        return c*B/(s+c*M)
    # Bounds in milliseconds. Start from the score of accepting the first
    # pass on each tree. Every optimum has T <= U / Bmin.
    full=tuple(len(t.keys)for t in tapes)
    lower=front+sum(t.keys[0]for t in tapes)
    upper=front+sum(t.keys[-1]for t in tapes)
    lo=F(c*lower*lower,1)/cost(full)
    hi=F(c*upper,s)
    prev=None
    steps=[]
    for r in itertools.count():
        assert 0<lo<=hi
        left=tuple(bisect_left(t.breakpoints,lo)for t in tapes)
        right=tuple(bisect_right(t.breakpoints,hi)for t in tapes)
        assert all(1<=u<=v<=j for u,v,j in zip(left,right,full))
        steps.append((lo,hi,left,right))
        if (left,right)==prev:break
        if prev is not None:
            assert all(x<=a<=b<=y for x,a,b,y in zip(prev[0],left,right,prev[1]))
        prev=left,right
        lo=max(lo,expose(left))
        hi=min(hi,expose(right))
    choices=[range(x,y+1)for x,y in zip(left,right)]
    n=prod(map(len,choices))
    winners=min(itertools.product(*choices),key=cost)
    price=expose(winners)
    assert lo<=price<=hi
    assert all(bisect_left(t.breakpoints,price)<=j<=bisect_right(t.breakpoints,price)for j,t in zip(winners,tapes))
    B,M=stats(winners)
    return B,M,price,winners,steps,n

def check():
    h=[{2:2,5:3,9:1},{1:1,4:1,7:3},{1:1,3:4,8:2}]
    trials=0
    for t in [40,41,45]:
        ts=[Tape(v,2**(t+i),2)for i,v in enumerate(h)]
        for s,c in itertools.product([1,50,100,500,5000,6000,20000],[1,2,5,10,50]):
            B,M,price,j,steps,n=solve(ts,s,c,23)
            for js in itertools.product(*(range(1,len(t.keys)+1)for t in ts)):
                a=[z.first_hit(i)for z,i in zip(ts,js)]
                b=23+sum(v[0]for v in a)
                m=sum(v[1]for v in a)
                assert b*(s+c*m)>=B*(s+c*M)
                assert b+price*m>=B+price*M
                if b*(s+c*m)==B*(s+c*M):
                    assert all(x<=i<=y for x,i,y in zip(steps[-1][2],js,steps[-1][3]))
                trials+=1
    print('PASS',trials,'first-hit policies in small exhaustive examples')
def run():
    check()
    h=[histogram(*r[:3])for r in TREES]
    ts=[Tape(d,t[3],k)for d,t,k in zip(h,TREES,CAPS)]
    lim,L,W,LW=evaluate(h)
    records=[];details=[]
    for s,c in itertools.product([5320,5440,5560],[3,4,5,6,7,8,10,12,15,20]):
        B,M,price,ids,steps,n=solve(ts,s,c,FRONT)
        here=(s*L+c*LW)/1000
        score=(s+c*M)*B/1000
        cuts=[t.keys[i-1]for t,i in zip(ts,ids)]
        match=[t.first_hit(t.index(52))for t in ts]
        same=(FRONT+sum(z[0]for z in match))*(s+c*sum(z[1]for z in match))/1000
        assert score<=same
        delta=here-score
        pct=100*delta/here
        tails=[]
        for a,i in zip(ts,ids):
            fail=1-F(a.first[i-1][1],a.n)
            tails.append(fail**a.k)
        risk=1-prod(1-t for t in tails)
        records.append(dict(base_s=s/1000,ms_per_M=c,iterations=len(steps),survivors=n,
             first_hit_limits='/'.join(map(str,cuts)),exposing_price=float(price),
             mean_B=float(B),mean_M=float(M),expected_sB=float(score),release_sB=float(here),
             saving_sB_upper=up(delta),saving_pct_upper=up(pct,8),no_cap_price52_sB=float(same),
             exceeds_cap_probability=float(risk)))
        for idx,(lo,hi,left,right)in enumerate(steps):
            details.append(dict(base_s=s/1000,ms_per_M=c,iteration=idx,price_lower=down(lo,10),price_upper=up(hi,10),
                    left='/'.join(map(str,left)),right='/'.join(map(str,right))))
        if s==5440:print(c,n,cuts,up(delta,4),up(pct,6),'exceeds',round(float(risk),6))
    write('unbounded',records);write('price-intersections',details)
    print('PASS uncapped comparison',len(records),'scenarios')
if __name__=='__main__':run()
