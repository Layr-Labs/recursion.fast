"""bsim.py CAPS BAR BETA LAM LIM0 LIM1 LIM2 [n]: gen.py's table rule plus per-level nonce limits (M candidates),
with exponential candidate gaps (mean U_i M per passing draw). Prints mean size, T stats."""
import sys, random, bisect, importlib, os
from itertools import accumulate
caps=sys.argv[1]; BAR=int(sys.argv[2]); BETA=float(sys.argv[3]); LAM=float(sys.argv[4])
LIM=[float(x) for x in sys.argv[5:8]]; N=int(sys.argv[8]) if len(sys.argv)>8 else 200000
src=open('dp.py').read().replace('K=[1,32,256]',f'K=[{caps}]')
mod=f'dpb_{caps.replace(",","_")}'; open(mod+'.py','w').write(src)
sys.argv=['x','188',str(BAR),str(BETA)]
dp=importlib.import_module(mod)
import pickle
ck=f'tab_{caps.replace(",","_")}_{BAR}_{BETA}_{LAM}.pkl'
if os.path.exists(ck): V0,T0,T1,T2=pickle.load(open(ck,'rb'))
else:
    V0,T0,T1,T2,_=dp.run(LAM); pickle.dump((V0,T0,T1,T2),open(ck,'wb'))
v2=lambda r: bisect.bisect_right(dp.D[2][0],r)
x0,x1,x2=dp.D[0][0],dp.D[1][0],dp.D[2][0]
B=dp.BAR-dp.FRONT
f=lambda xs,i: xs[i] if i is not None and i>=0 else xs[0]-1
t0=f(x0,T0[1])
L1_BASE=x0[0]; L1=[]
for s in range(x0[0],x0[-1]+1):
    k=x0[max(0,bisect.bisect_right(x0,s)-1)]; L1.append(f(x1,T1[k][1]))
L2_BASE=x2[0]-1; L2=[]
for r in range(L2_BASE,x2[-1]+1): L2.append(f(x2,T2[v2(r)][1]))
l1=lambda used: L1[min(max(used-L1_BASE,0),len(L1)-1)]
l2=lambda used: L2[min(max(B-used-L2_BASE,0),len(L2)-1)]
rng=random.Random(5)
cum=[list(accumulate(p)) for _,p in dp.D]
def draw(i): return dp.D[i][0][min(bisect.bisect_left(cum[i],rng.random()),len(cum[i])-1)]
def level(i,thr):
    best=None;k=0;t=0.0
    while True:
        gap=rng.expovariate(1.0/dp.U[i])
        if k>=1 and t+gap>LIM[i]: return best,LIM[i]
        t+=gap;k+=1;d=draw(i);best=d if best is None or d<best else best
        if d<=thr or k>=dp.K[i]: return best,t
tot=[];T=[]
for _ in range(N):
    s0,c0=level(0,t0); s1,c1=level(1,l1(s0)); s2,c2=level(2,l2(s0+s1))
    tot.append(dp.FRONT+s0+s1+s2); T.append(c0+c1+c2)
tot.sort(); Ts=sorted(T)
q=lambda a,p:a[min(int(p*len(a)),len(a)-1)]
print(f'{caps} bar{BAR} b{BETA} lam{LAM} lim{LIM}: mean {sum(tot)/N:.0f} q50 {q(tot,.5)} q90 {q(tot,.9)} max {tot[-1]} | T mean {sum(T)/N:.1f} q99 {q(Ts,.99):.0f} q999 {q(Ts,.999):.0f} max {Ts[-1]:.0f} P>200 {sum(t>200 for t in T)/N:.4f} P>230 {sum(t>230 for t in T)/N:.4f}')
