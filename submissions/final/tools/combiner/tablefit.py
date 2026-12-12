"""Refit the second-level stopping rule without changing its assembly lookup keys."""
import argparse, bisect, math, random, re
import sys
sys.dont_write_bytecode = True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from study import HERE, ENTRY, hist, level, lookup, evaluate, fit, original_table

def refit(D, cap, t0, prices):
    old=original_table()
    a0,_=level(D[0],t0,256)
    groups=[[] for _ in old]
    for size,p in a0:
        rem=cap-size
        j=max(0,bisect.bisect_right(old,(rem-rem%8,10**9))-1)
        if p>1.e-18: groups[j].append((rem,p))
    rows=[]
    for j,(k,t) in enumerate(old):
        sample=groups[j]
        if not sample:
            rows.append((k,t));continue
        norm=sum(p for _,p in sample)
        num=prices[1]; den=0; best=math.inf; bestt=t
        for s1,p1 in zip(*D[1][:2]):
            v=0
            for rem,prob in sample:
                n=bisect.bisect_right(D[2][0],rem-s1)
                if not n: v=math.inf;break
                v+=prob/norm*prices[2]/D[2][2][n-1]
            if math.isinf(v): break
            den+=p1; num+=v*p1
            if num/den<best: best=num/den; bestt=s1
        rows.append((k,bestt))
    return rows

def cascade(D,cap,t0,rows,count,seed):
    rng=random.Random(seed); t1=lookup(rows,8); fails=0
    for _ in range(count):
        rem=cap
        for i in range(3):
            t=t0 if i==0 else min(rem,t1(rem)) if i==1 else rem
            xs,_,cdf=D[i]
            best=10**9
            for _ in range((256,4096,1000000)[i]):
                s=xs[min(bisect.bisect_left(cdf,rng.random()),len(xs)-1)]
                best=min(best,s)
                if best<=t: break
            rem-=best
        fails+=int(rem<0)
    return fails

def main():
    p=argparse.ArgumentParser()
    p.add_argument('cap',type=int)
    p.add_argument('--samples',type=int,default=0)
    args=p.parse_args()
    train,hold=[hist(HERE/f'{k}.hist') for k in ('train','holdout')]
    qs=[35,24,17]; train,hold=([h[i,q] for i,q in enumerate(qs)] for h in (train,hold))
    price=tuple(2**44 / t for t in [1245311088612, 5000049434744, 18424820745223]); cap=args.cap
    _,t0,_=fit(train,cap,price)
    rows=refit(train,cap,t0,price)
    for d,tag in [(train,'train'),(hold,'held-out')]:
        for ca,threshold,l1,name in [(62556,29283,original_table(),'previous policy at current prices'),(cap,t0,rows,'candidate')]:
            e,f,w=evaluate(d,ca,threshold,lookup(l1,8),price)
            print(tag,name,ca,threshold,'expected',round(e,9),'finite-limit failure',f,'counts',*[round(i,7) for i in w])
    print('modified table rows',sum(a!=b for a,b in zip(original_table(),rows)),'of',len(rows))
    if args.samples:
        print('held-out overflow',cascade(hold,cap,t0,rows,args.samples,109431),'/',args.samples)
    if cap == 62272:
        text = (ENTRY / 'prover/crates/r3core/src/open6.rs').read_text()
        table = text.split('const L1_T_Q35:', 1)[1].split('= &[', 1)[1].split('];', 1)[0]
        deployed = [(int(k), int(v)) for k, v in re.findall(r'\((\d+), (\d+)\)', table)]
        assert rows == deployed, 'fit differs from deployed Rust table'
        print('All 65 thresholds match the submitted table.')

if __name__ == '__main__':
    main()
