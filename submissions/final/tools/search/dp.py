"""dp.py ROW0 BAR [BETA] [LAMBDA...]: optimal stopping with recall on the three terminal trees.
cost = BETA * (M trials) + bytes + LAMBDA * [total > BAR].  Prints, per LAMBDA: mean bytes, mean M trials, P(total <= BAR)."""
import sys, random, bisect
from itertools import accumulate
row0=int(sys.argv[1]); BAR=int(sys.argv[2]); BETA=float(sys.argv[3]) if len(sys.argv)>3 else 55.0
LAMS=[float(x) for x in sys.argv[4:]] or [0.0,1000.0,3000.0,10000.0]
# U: expected M candidates per passing draw, 2^64/queryT at logCap 2^120 (Params17BS.queryT)
# FRONT: fs6::params::PB_WIRE_DIET_FRONT, the front with R7's typed riders (11,313 was the A-layer front, 11,698 RF6's)
# (mean charging, f67d75df: queryT = [1835111359556, 46826330965340, 37212895191455]; the a′ row gave
# [12.20280942, 1.31094931, 0.92812781])
FRONT=10063; U=[10.05211154,0.39393956,0.49570838]; K=[8,32,32]
def load(i):
    xs=[tuple(map(int,l.split())) for l in open(f'dist{i}-{row0}.tsv')]
    n=sum(c for _,c in xs); return [b for b,_ in xs],[c/n for _,c in xs]
D=[load(i) for i in range(3)]
def solve(xs,ps,g,u,Kc):
    """finite-horizon optimal stopping with recall. g[i] = terminal cost at support i (bytes included).
    returns V (cost before the first draw) and thr[k] = largest support index at which one stops after k draws (k=1..Kc)."""
    S=len(xs); tail=[0.0]*(S+1)
    for i in range(S-1,-1,-1): tail[i]=tail[i+1]+ps[i]          # P(X >= xs[i])
    W=g[:]; thr=[None]*(Kc+1); thr[Kc]=S-1
    for k in range(Kc-1,0,-1):
        pre=[0.0]+list(accumulate(p*w for p,w in zip(ps,W)))      # sum_{x<b} p W
        newW=[0.0]*S; t=-1
        for i in range(S):
            cont=BETA*u+W[i]*tail[i]+pre[i]
            if g[i]<=cont: newW[i]=g[i]; t=i if t==i-1 else t
            else: newW[i]=cont
        # stopping set is a prefix when g is increasing below the bar; record the largest prefix index
        thr[k]=t; W=newW
    V=BETA*u+sum(p*w for p,w in zip(ps,W))
    return V,thr
def run(LAM):
    B=BAR-FRONT
    x2,p2=D[2]; x1,p1=D[1]; x0,p0=D[0]
    # level 2: by j = number of support points <= r
    V2=[];T2=[]
    for j in range(len(x2)+1):
        g=[x2[i]+(0.0 if i<j else LAM) for i in range(len(x2))]
        v,t=solve(x2,p2,g,U[2],K[2]); V2.append(v); T2.append(t)
    def v2(r): return bisect.bisect_right(x2,r)
    V1={};T1={}
    for s0 in x0:
        g=[s1+V2[v2(B-s0-s1)] for s1 in x1]
        V1[s0],T1[s0]=solve(x1,p1,g,U[1],K[1])
    g=[s0+V1[s0] for s0 in x0]
    V0,T0=solve(x0,p0,g,U[0],K[0])
    return V0,T0,T1,T2,v2
def sim(T0,T1,T2,v2,n=200000,seed=7):
    rng=random.Random(seed); B=BAR-FRONT
    cum=[list(accumulate(p)) for _,p in D]
    def draw(i): return min(bisect.bisect_left(cum[i],rng.random()),len(cum[i])-1)
    def level(i,thr):
        best=None;k=0
        while True:
            k+=1; d=draw(i); best=d if best is None or d<best else best
            if k>=K[i] or best<=thr[k]: return best,k
    tb=tt=ok=0; tot=[]
    for _ in range(n):
        i0,k0=level(0,T0); s0=D[0][0][i0]
        i1,k1=level(1,T1[s0]); s1=D[1][0][i1]
        i2,k2=level(2,T2[v2(B-s0-s1)]); s2=D[2][0][i2]
        t=FRONT+s0+s1+s2; tot.append(t); tb+=t; tt+=k0*U[0]+k1*U[1]+k2*U[2]; ok+=t<=BAR
    tot.sort()
    return tb/n,tt/n,ok/n,tot[int(.5*n)],tot[int(.9*n)],tot[int(.99*n)],tot[-1]
if __name__=='__main__':
    for LAM in LAMS:
        V0,T0,T1,T2,v2=run(LAM)
        m,t,p,q50,q90,q99,mx=sim(T0,T1,T2,v2)
        print(f'row {row0} bar {BAR} beta {BETA} lam {LAM}: mean {m:.1f} B, trials {t:.2f} M, P(<=bar) {p:.4f}, q50 {q50} q90 {q90} q99 {q99} max {mx}; L0 thr {[D[0][0][i] if i is not None and i>=0 else None for i in T0[1:]]}',flush=True)
