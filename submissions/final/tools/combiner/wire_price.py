"""Fit a wire-aware search for a reduced-field terminal row, with honest costs in bytes and trials."""
import os
import argparse, bisect, functools, importlib.util, json, math, sys
from collections import Counter
from itertools import accumulate
from pathlib import Path
root=Path(__file__).resolve().parent
fit=root/'fit-wire.py'
spec=importlib.util.spec_from_file_location('wirefit',fit)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
histroot=fit.parent
TS=(1245311088612,5000049434744,18424820745223)
def hist(name,width,counts):
    h=[Counter() for _ in range(3)]
    for line in (histroot/f'{name}.hist').read_text().splitlines():
        i,q,u,s,n=map(int,line.split())
        if q==counts[i]:h[i][[width,256,496][i]*u+(228*s+7)//8]+=n
    return [sorted((x,p/sum(a.values())) for x,p in a.items()) for a in h]
class Cascade:
    def __init__(self,samples,cap,price,cuts):
        self.samples,self.cap,self.price,self.cuts=samples,cap,price,cuts
        self.cache={}
    def selected(self,slack):
        i=bisect.bisect_right(self.cuts,slack)
        return self.cuts[i-1] if i else None
    def solve(self,i,rem):
        if i==3:
            cut=self.selected(rem)
            return (self.cap-cut if cut is not None else math.inf),0
        key=(i,rem)
        if key in self.cache:return self.cache[key]
        best=math.inf;target=0;cost=self.price[i];mass=0
        for n,p in self.samples[i]:
            if n>rem:break
            future=self.solve(i+1,rem-n)[0]
            if not math.isfinite(future):break
            cost+=p*future;mass+=p
            if cost/mass<best:
                best=cost/mass;target=n
        self.cache[key]=(best,target)
        return self.cache[key]
    def measure(self,physical):
        tries=[256,4096,1000000]
        mass=Counter({self.cap:1.0});work=[0.0]*3
        for i in range(3):
            new=Counter()
            for rem,pr in mass.items():
                if pr<1e-18:continue
                target=self.solve(i,rem)[1]
                samples=physical[i]
                cum=0;accept=0
                for n,p in samples:
                    if n<=target:accept+=p
                accept=min(1.0, max(0.0, accept))
                work[i]+=pr*((-math.expm1(tries[i]*math.log1p(-accept))/accept) if 0<accept<1 else 1 if accept==1 else tries[i])
                miss=(1-accept)**tries[i]
                for n,p in samples:
                    if n<=target:
                        w=(1-miss)*p/accept
                    else:
                        # If every eligible draw misses, the prover uses its smallest observed opening.
                        left=max(0.,1-cum);right=max(0.,1-cum-p)
                        w=left**tries[i]-right**tries[i]
                    cum+=p
                    if w*pr>1e-18:new[rem-n]+=pr*w
            mass=new
        overflow=sum(p for rem,p in mass.items() if rem<0)
        n=sum(mass.values());assert 1-1e-8<n<1+1e-8
        encoded=self.cap+14708-sum(p*self.selected(rem) for rem,p in mass.items() if rem>=0)
        return encoded,work,overflow,mass

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('cap',type=int)
    ap.add_argument('--row',type=int,default=332)
    ap.add_argument('--bytes-per-trial',type=float,default=.000086245)
    ap.add_argument('--ncut',type=int,default=11)
    args=ap.parse_args()
    train,held=(hist(n,args.row,[35,24,17]) for n in ('train','holdout'))
    price=[args.bytes_per_trial*2**64/t for t in TS]
    # Initialize on the observed 228-bit label/cost lattice, then alternate policy and wire-length selection.
    cuts=[0,29,58,86,115,143,172,200,229,286,343,428,542]
    trials=[]
    for j in range(9):
        cascade=Cascade(train,args.cap,price,cuts)
        value,t0=cascade.solve(0,args.cap)
        enc,w,p,slack=cascade.measure(train)
        trials.append((value,cuts,cascade))
        new=m.fit_cuts(list(slack.items()),args.ncut)
        if new==cuts or any(z[1]==new for z in trials):break
        cuts=new
    value,cuts,model=min(trials,key=lambda x:x[0])
    data={'cap':args.cap,'row':args.row,'ncut':args.ncut,'cuts':cuts,'first':model.solve(0,args.cap)[1],
          'bytePrice':args.bytes_per_trial,'iterations':len(trials),'bound':14708+args.cap}
    for tag,S in [('train',train),('held',held)]:
        enc,w,p,_=model.measure(S);h=sum(n*2**64/t for n,t in zip(w,TS))
        data[tag]={'bytes':enc,'queryMi':h/2**20,'expectedAcceptedDraws':w,'overflow':p,'objective':enc+args.bytes_per_trial*h}
    print(json.dumps(data),flush=True)
    policy=[dict(level=i,remaining=rem,target=t) for (i,rem),(_,t) in sorted(model.cache.items()) if t]
    data['thresholds']=policy
    target=Path(os.environ.get("COMBINER_FIT_DIR", "."))/f'row{args.row}-cap{args.cap}-cuts{args.ncut}.json'
    target.write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':main()
