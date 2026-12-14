"""rf-l71 forecast vs rf-l70, milliseconds for 16 steps. Python stdlib only.
Optionally pass the path of the page audit dump to screen other page sizes.
The assembly cycle model is not a native measurement.
"""
import argparse
import math
from pathlib import Path
from statistics import NormalDist
import sys

root = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(root/'tools'))
import expect61 as occ
from expect69 import fit, dot, x68, offset68, obs


def update(noise):
    # Recover the shared random effect from the 68 observation, as in 70.
    m,V = fit(noise)
    a = x68()
    w = 900/(900+noise**2)
    d = [16*u for u in (.213152,.168952,5.636096,6/32,1,-.12,5.26,13758/28780.12)]+[0]*6
    ms = (1-w)*(dot(a,m)+offset68)+w*obs['093abd86']-dot(d,m)+8
    b = [(1-w)*j-k for j,k in zip(a,d)]
    cov = [dot(b,v) for v in V]
    var = dot(b,cov)+(1-w)*900+22**2
    prices = m[:3]
    for y,gain,extra in [(6446.527222753502,0,0),(6409.083412960172,32.568,(.27*73.136)**2+12**2)]:
        ms -= gain
        var += extra
        mult = (y-ms)/(var+noise**2)
        ms += mult*var
        prices = [j+k*mult for j,k in zip(prices,cov)]
        cov = [j*noise**2/(var+noise**2) for j in cov]
        var *= noise**2/(var+noise**2)
    return ms,math.sqrt(var),prices


def counts(price):
    lower = 0
    for i,(ht,q,row,end,later) in enumerate([(23,35,256,1052893,991),(22,24,256,187436,829),(21,17,496,24640,0)]):
        costs = {}
        for w in range(q-2,q+3):
            n = (1<<ht)**w
            threshold = 7*(1<<64)*n//(8*((end-1)**w*(1<<128)+(w+2)*later*n))
            if w==q:
                assert (1<<64)/threshold == occ.PAIRED[i]
            cost = price*(1<<64)/threshold
            mass = 0
            for size,p in occ.geometry(ht,w,row):
                if mass and size>cost/mass:
                    break
                mass += p
                cost += size*p
            costs[w] = cost/mass
            print(i,w,'equiv B %.2f M trials %.3f'%(cost/mass,(1<<64)/threshold/mass/1e6))
        lower += min(costs.values())
    return lower


def pages(file):
    raw = Path(file).read_bytes()[:15*65536]
    assert len(raw)==15*65536 and set(raw)=={0,1}
    print('words',sum(raw),'budget',1517568-131072)
    for width in (1,2,4,8,16,32,64):
        used = sum(any(raw[i:i+width]) for i in range(0,len(raw),width))*2*width+2432
        print(width,used,used-(1517568-131072))


def forecast(noise,transfer,charge,ghz,audit):
    P,sd,(h,g,ntt) = update(noise)
    print('rf-l70 mean ms, SD, hash, grind, NTT per million',P,sd,h,g,ntt)
    occ.LEVELS[0] = occ.geometry(23,35,256)
    B,work,var,cov = occ.evaluate('rf-l71',occ.policy(root))
    price = B*g/(P*1e6)
    lower = counts(price)
    actual = B-14767+price*(work*1e6-sum(occ.EXTRA))
    print('Unpadded relaxation %.2f, deployed %.2f, room %.2f points'%(lower,actual,(actual-lower)*P/1000))
    if audit:
        pages(audit)
    # MCA path estimates. Count no change for 1% exceptional groups.
    a = (255/256)**40
    def rate(scaled,pivot):
        return a*scaled+(.99-a)*pivot
    old = rate(447.38,455.60)
    full = rate(447.0,456.58)
    tail = rate(434.92,473.36)
    join = 160.44
    tiles = 16*12*2*512//4*5*16
    scale = tiles/(8*ghz*1e6)
    eliminated = old*scale
    scheduling = (8*(old-full)+3*(old-tail))*scale
    extra = join*scale
    gross = eliminated+scheduling-extra
    print('ms from eliminated groups, changed schedule, extra transpose, net',eliminated,scheduling,extra,gross)
    gain = transfer*gross-charge
    for f in sorted({0,.25,.50,transfer,.75,1}):
        change = f*gross-charge
        print('transfer %.3f ms %.3f points %.2f'%(f,change,change*B/1000))
    sigma = math.hypot(.27*gross,12)
    for k,ms in [(70,P),(71,P-gain)]:
        print('rf-l%d E[P] %.6f E[bytes] %.4f E[score] %.2f'%(k,ms/1000,B,(ms*B+cov*g)/1000))
    print('paired SD %.3f ms, transfer for 2k %.3f'%(sigma,(charge+2000000/B)/gross))
    for points in [0,2000,5000]:
        print('scenario probability above',points,round(NormalDist().cdf((gain-points*1000/B)/sigma),3))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit')
    for name,value in dict(noise=85,transfer=.75,charge=10,ghz=3.2).items():
        parser.add_argument('--'+name,type=float,default=value)
    forecast(**vars(parser.parse_args()))
