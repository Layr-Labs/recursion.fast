"""Lower envelopes for expected product in the serial ideal-grind model.
For fixed ladder, independent oracle and fixed hit prices, any adaptive stopping
strategy costs at least the sum of the three independent stopping minima
for a positive linear combination of bytes and work. Free padding allows the
levels to separate. For positive b,t, sqrt(bt)=min_s (b/s+t*s)/2 at s=sqrt(b/t).
The envelope of affine functions of s^2 lets us minimize the product globally.
"""
from expect59 import F,rate
import sys
from math import isqrt
sys.path.insert(0,str(F/"prover-src/tools/l8-sim"))
from whir import jl
size=76878.3348; mean=6.764673
from bisect import bisect_right
sys.path.insert(0,str(F/'tools'))
import expect58 as e
from math import sqrt,log10,log1p,log
from functools import lru_cache
from dataclasses import dataclass
@dataclass(frozen=True)
class Price:
    bytes:float
    seconds:float
    q:int
    limit:int
    mass:float

def envelope(lines):
    # order by increasing cost in bytes, discard dominated and unsupported stops
    kept=[];switch=[]
    for l in sorted(lines,key=lambda a:(a.bytes,a.seconds)):
        while kept:
            p=kept[-1]
            if p.seconds<=l.seconds:break
            slope=(l.bytes-p.bytes)/(p.seconds-l.seconds)
            if slope>switch[-1]:break
            kept.pop();switch.pop()
        if kept and kept[-1].seconds<=l.seconds:continue
        switch.append(slope if kept else 0);kept.append(l)
    return switch,kept

def pick(curve,x):
    return curve[1][bisect_right(curve[0],x)-1]
def points(curves,front,base):
    win=None
    # In each weight interval the same point is supported. The best product
    # must be supported at its own ratio of bytes/time.
    for x in sorted(set().union(*(c[0] for c in curves))):
        p=[pick(c,x) for c in curves];b=front+sum(y.bytes for y in p);t=base+sum(y.seconds for y in p)
        if not win or b*t<win[0]:win=b*t,b,t,p
    return win
def price(h,a,w,l=0):
    n=1<<h
    T=min(1<<64,(7<<64)*n**w//(8*((a-1)**w*(1<<128)+(w+2)*l*n**w)))
    if not T:return float('inf')
    return (1<<64)/T
@lru_cache(None)
def opts(h,q,row):
    d=e.geometry(h,q,row)
    m=z=0.
    out=[]
    for b,p in d:
        m+=p;z+=b*p
        if m>1e-16:out.append((z/m,b,m))
    return out
def stops(h,q,row,t):
    if t>rate*50:return []
    return [Price(b,t/(rate*m),q,x,m) for b,x,m in opts(h,q,row) if t/(rate*m)<50]
@lru_cache(None)
def curve(h,k,f,row,end,later):
    allrows=[]
    for q in range(1,80):
        allrows+=stops(h,q,row,price(h,end,q,later))
        if q>=10 and price(h,end,q,0)<=1:
            # Replacing a longer list of positions by this prefix at unit trial
            # cost cannot increase row or sibling bytes (row > h? see note).
            # A new distinct leaf can remove at most one label, never more.
            allrows+=stops(h,q,row,1)
            break
    return envelope(allrows)
end0=(1052893,187436,24640);later0=(991,829,0)
def geom(hs=(23,22,21),fs=(6,4,5),mode='johnson'):
    k=23;ret=[]
    for i,(h,f) in enumerate(zip(hs,fs)):
        k-=f
        row=336 if not i else (16<<f)-16*(i==2)
        a=isqrt((1<<h)*((1<<k)+f))+1+f
        if mode=='12':
            d=(1<<k)-1+f
            while jl(1<<h,a-f,d+1)+2*jl(1<<h,a-f,d)+1>3584:a+=1
        ret.append(curve(h,k,f,row,end0[i] if mode=='native' else a,later0[i] if mode=='native' else 0))
    return ret
def line(label,x):
    s,b,t,p=x
    print(label,'P %.6f bytes %.2f score %.2f gain %.2f'%(t,b,s,520057.32-s),'q',[r.q for r in p],'limits',[r.limit for r in p],'max spent ms',round(1000*(520057.32-s)/b,2),flush=True)
if __name__=='__main__':
 base=mean-16.109317e6/rate
 for mode in ('native','12','johnson'):
    curves=geom(mode=mode)
    line(mode,points(curves,14751,base+(sum(e.EXTRA)/rate if mode=='native' else 0)))
    if mode!='native':
        line(mode+' free 205-byte nonce stream, omit 3 OOD answers',points(curves,14751-205-48,base))
    for i,c in enumerate(curves):
        print('level',i, 'hull q',sorted({r.q for r in c[1]}),'point',pick(c,size/mean))
 # Compare ladders only under relaxed ends. Price an extra commitment using
 # permutations alone, omit all NTT differences. This is a sensitivity screen.
 for fs in [(6,4,5),(6,5,4)]:
    for h1 in range(20,25):
        for h2 in range(19,24):
            if h1-(17-fs[1])>h2-8:continue
            perm=sum((1+((32+(16<<f))//136+1))*(1<<h) for h,f in zip([h1,h2],fs[1:]))-((4<<22)+(6<<21))
            x=points(geom((23,h1,h2),fs,'12'),14751,base+perm/rate)
            line(str((fs,h1,h2,perm)),x)
