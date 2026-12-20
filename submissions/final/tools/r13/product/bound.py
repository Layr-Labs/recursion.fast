"""Capped independent openings. Bound the expected benefit from arbitrary history-dependent stopping.

Prices in byte-equivalents per million serial trials. Times in seconds.
The scan over anchors is numerical and selects a witness only. Every selected
witness is checked using Python integers and fractions with outward rounding.
This file has no access to prover measurements and makes no timing claims.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt, sqrt
from bisect import bisect_right
from functools import lru_cache
import itertools,sys,csv,math
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from opening_law import histogram,evaluate,TREES,FRONT,CAPS
Q=2**64
UNIT=10**6
def upper_sqrt(x):
    # An outward bound with at most 10^(-12) absolute padding.
    assert x>=0
    scale=10**12
    j=isqrt((x.numerator*scale**2)//x.denominator)
    hi=F(j+1,scale)
    assert F(j,scale)**2<=x and x<hi**2
    return hi
def sides(mu,var,x,upper):
    # Bound E[(value-x)+] and E[(x-value)+] from the first two moments.
    d=mu-x
    b=upper(d*d+var)
    return ((b+d)/2,(b-d)/2)
def work(k,t):
    # k independent geometric variables including the successful test.
    p=F(t,Q)
    return k/(p*UNIT),k*(1-p)/(p*UNIT)**2
def bounds(h,cap,minimum):
    n=sum(h.values());z=n**cap
    m1=m2=0
    tail=z
    count=n
    for x in sorted(h,reverse=not minimum):
        count-=h[x]
        now=count**cap
        m1+=x*(tail-now)
        m2+=x*x*(tail-now)
        tail=now
    mu=F(m1,z)
    assert tail==0
    return mu,F(m2,z)-mu**2
def aggregate(xs,front=0):
    return tuple(sum(r)+c for r,c in zip(zip(*xs),[F(front),F(0)],strict=True))

def fixed_value(h,t,k):
    # Precompute E[(best-X)+] at every attainable best. Use the
    # independent reference recurrence to check the selected witness.
    n=sum(h.values());capden=n**k;keys=sorted(h)
    mass=[0];weighted=[0];cut=[];suffix=[0]*(1+len(keys))
    mu=float(F(Q,t*UNIT))
    for i,x in enumerate(keys):
        cut.append(float(F((x*mass[i]-weighted[i])*t*UNIT,n*Q)))
        mass.append(mass[i]+h[x])
        weighted.append(weighted[i]+x*h[x])
    for i in range(len(keys)-1,-1,-1):
        suffix[i]=suffix[i+1]+keys[i]*((n-mass[i])**k-(n-mass[i+1])**k)
    assert len(keys)==len(cut)and cut==sorted(cut)
    @lru_cache(None)
    def load(i):
        bad=n-mass[i]
        denom=sum(bad**j*n**(k-1-j)for j in range(k))
        return (weighted[i]*denom+suffix[i])/capden,mu*(n*denom/capden)
    def value(p):
        a,b=load(bisect_right(cut,p))
        return a+p*b
    return value

def moments_all(hists):
    return dict(min_B=aggregate([bounds(h,c,True)for h,c in zip(hists,CAPS)],FRONT),
                max_B=aggregate([bounds(h,c,False)for h,c in zip(hists,CAPS)],FRONT),
                min_M=aggregate([work(1,v[-1])for v in TREES]),
                max_M=aggregate([work(c,v[-1])for c,v in zip(CAPS,TREES)]))

def charge(ext,b,m,root):
    lo=sides(*ext['min_B'],b,root)[1]
    hi=sides(*ext['max_B'],b,root)[0]
    under=sides(*ext['min_M'],m,root)[1]
    over=sides(*ext['max_M'],m,root)[0]
    return lo*over+hi*under

def witness(s,c,num,values):
    # For each anchor, compute a lower bound. Choosing even a suboptimal
    # witness still gives a valid inequality. No global optimality is claimed.
    def bound(b,m):
        alpha=s+c*m
        price=c*b/alpha
        g=FRONT+sum(fn(price)for fn in values)
        return alpha*g-c*b*m-c*charge(num,b,m,sqrt)
    v,b,m=max((bound(b,m),b,m)for b in range(59300,61101,50)for m in range(0,55,2))
    return max((bound(x,y),x,y)for x in range(b-50,b+51,5)for y in range(max(m-2,0),m+3))

def down(x,digits=6):
    s=10**digits
    v=x.numerator*s//x.denominator
    assert F(v,s)<=x<F(v+1,s)
    return f'{v//s}.{v%s:0{digits}d}' if v>=0 else '-'+up(-x,digits)
def up(x,digits=6):
    s=10**digits
    v=-((-x.numerator*s)//x.denominator)
    assert F(v-1,s)<x<=F(v,s)
    return f'{v//s}.{v%s:0{digits}d}' if v>=0 else '-'+down(-x,digits)
def write(key,rows):
    with open(key+'.csv','x')as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader();w.writerows(rows)
def main():
    h=[histogram(*r[:3])for r in TREES]
    lim,B,M,BM=evaluate(h)
    assert lim==[22922,15136,11256]
    ext=moments_all(h)
    numeric={k:tuple(map(float,v))for k,v in ext.items()}
    values=[fixed_value(u,v[3],k)for u,v,k in zip(h,TREES,CAPS)]
    write('extrema',[dict(variable=k,mean=float(x),variance=float(v),sd=sqrt(float(v)))for k,(x,v)in ext.items()])
    result=[]
    for a,t in itertools.product([532,544,556],[3,4,5,6,7,8,10,12,15,20]):
        s,c=F(a,100),F(t,1000)
        v,b,m=witness(float(s),float(c),numeric,values)
        alpha=s+c*m
        price=c*b/alpha
        limits,B1,M1,BM1=evaluate(h,price)
        assert B1+price*M1<=B+price*M
        assert abs(float(B1+price*M1)-FRONT-sum(z(float(price))for z in values))<1e-6
        error=charge(ext,b,m,upper_sqrt)
        linear=alpha*(B1+price*M1)-c*b*m
        floor=linear-c*error
        assert abs(float(floor)-v)<1e-5
        current=s*B+c*BM
        feasible=s*B1+c*BM1
        assert floor<=min(current,feasible) and floor>0
        # Two cross-checks of the exact identity using the full joint moment.
        assert current==alpha*(B+price*M)-c*b*m+c*(BM-b*M-m*B+m*b)
        assert feasible==linear+c*(BM1-b*M1-m*B1+m*b)
        gap=current-floor
        pct=100*gap/current
        row=dict(base_s=float(s),ms_per_M=t,anchor_B=b,anchor_M=m,price_num=price.numerator,
            price_den=price.denominator,additive_cutoffs='/'.join(map(str,limits)),
            baseline_sB=float(current),feasible_sB=float(feasible),lower_bound_sB=down(floor),
            max_improvement_sB=up(gap),max_improvement_pct=up(pct,7),
            max_equiv_ms=up(1000*gap/B),cross_term_padding_sB=up(c*error),
            fixed_price_gap_sB=up(alpha*((B+price*M)-(B1+price*M1))))
        result.append(row)
        if a==544:print(t,limits,b,m,up(gap,3),up(pct,5),'%',up(1000*gap/B,3),'ms')
    write('bounds',result)
    print('PASS',len(result),'scenarios. Lower endpoints rounded down. Savings upper bounds rounded up.')
if __name__=='__main__':main()
