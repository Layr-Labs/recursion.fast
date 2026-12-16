"""Calculate per-tree cost distributions, then minimize expected trials for a byte ceiling."""
from math import comb
from pathlib import Path
import numpy as np
def dist(w,q,row):
    # IID positions split binomially. A nonempty leaf costs one distinct row on tree 2.
    a=[np.ones(1)]+[np.eye(1,row+1,row)[0]]*q
    for width in reversed(w):
        b=[a[0]]
        for k in range(1,q+1):
            p=np.zeros(max(len(a[k])+width,max([len(a[j])+len(a[k-j])-1 for j in range(1,k)] or [0])))
            p[width:width+len(a[k])]=2*a[k]
            for j in range(1,k//2+1):
                x,y=a[j],a[k-j]
                nfft=1<<(len(x)+len(y)-2).bit_length()
                z=np.fft.irfft(np.fft.rfft(x,nfft)*np.fft.rfft(y,nfft),nfft)[:len(x)+len(y)-1]
                z[z<1.e-17]=0
                p[:len(z)]+=z*comb(k,j)*(1 if j*2==k else 2)
            p/=2**k
            assert abs(p.sum()-1)<1e-11
            b.append(p)
        a=b
    p=a[q]
    return np.bincount((np.arange(len(p))+7)//8+(0 if row else 256*q),p)
it=iter(Path('focus.in').read_text().split()[3:])
cost=[];pm=[]
for h in (26,25,24):
    q=int(next(it));cost.append(float(next(it)));w=[int(next(it)) for _ in range(h)]
    pm.append(dist(w,q,1920 if h==24 else 0))
    print(h,'mean bytes',np.dot(pm[-1],np.arange(len(pm[-1]))),flush=True)
def step(p,c,r,cont):
    m=np.flatnonzero(p>1e-18)
    m=m[m<=r]
    if not len(m):return 0,1e90
    v=cont[r-m]
    work=(c+np.cumsum(p[m]*v))/np.cumsum(p[m])
    j=np.argmin(work)
    return m[j],work[j]
R=49999-11735
last=cost[2]/np.maximum(np.cumsum(np.pad(pm[2],(0,R+1-len(pm[2])))),1e-90)
def run(p0,p1):
    cut=np.zeros(R+1,int);cont=np.full(R+1,1e90)
    for x in np.flatnonzero(p0>1e-18):
        cut[R-x],cont[R-x]=step(p1,cost[1],R-x,last)
    first,work=step(p0,cost[0],R,cont)
    print('first cutoff',first,'cumulative',first+11735,'expected million trials',work)
    # Fill all reachable first-cost offsets for deployment including rare draws.
    for x in range(1,len(p0)):
        if not cut[R-x]:cut[R-x],_=step(p1,cost[1],R-x,last)
    np.savetxt('fast.txt',np.r_[first,cut],fmt='%d')
run(pm[0],pm[1])
