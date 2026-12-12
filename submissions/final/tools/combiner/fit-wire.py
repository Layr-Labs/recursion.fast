"""Fit discrete proof lengths and compare the complete adaptive query policies."""
import argparse
import bisect
import functools
import json
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
STUDY = HERE
sys.path.insert(0, str(STUDY))
sys.dont_write_bytecode = True
from tablefit import refit
from study import evaluate, fit, hist, level, lookup

def sample(name):
    data = hist(STUDY / f'{name}.hist')
    return [data[i,q] for i,q in enumerate([35,24,17])]

def slack_distribution(data, cap, first, rows):
    second = lookup(rows, 8)
    @functools.lru_cache(None)
    def last(remaining):
        return level(data[2], remaining, 1_000_000)[0]
    out = defaultdict(float)
    for a, pa in level(data[0], first, 256)[0]:
        r = cap - a
        for b, pb in level(data[1], min(r, second(r)), 4096)[0]:
            for c, pc in last(r-b):
                out[r-b-c] += pa*pb*pc
    return sorted((v,p) for v,p in out.items() if p > 1e-15)

def fit_cuts(samples, length):
    # Each cut rounds a slack amount down. The recurrence chooses the first
    # value of each successive bucket, subject to retaining the maximum size.
    weights = dict(samples)
    xs = sorted(set(x for x in weights if x >= 0) | {0})
    n=len(xs)
    mass=[0.0]
    weighted=[0.0]
    for x in xs:
        mass.append(mass[-1]+weights.get(x,0.0))
        weighted.append(weighted[-1]+x*weights.get(x,0.0))
    def loss(i, j):
        return weighted[j]-weighted[i]-xs[i]*(mass[j]-mass[i])
    costs=[loss(0,j) for j in range(n+1)]
    prev=[]
    for b in range(2,length+1):
        new=[float('inf')]*(n+1)
        starts=[0]*(n+1)
        for j in range(b,n+1):
            new[j],starts[j]=min((costs[i]+loss(i,j),i) for i in range(b-1,j))
        costs=new
        prev.append(starts)
    cuts=[0]; j=n
    for last in reversed(prev):
        j=last[j]
        cuts.append(xs[j])
    return sorted(cuts)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('capacity',type=int)
    args=parser.parse_args()
    cap=args.capacity
    prices=tuple(2**44 / t for t in [1245311088612, 5000049434744, 18424820745223])
    train,held=sample('train'),sample('holdout')
    _,first,_=fit(train,cap,prices)
    rows=refit(train,cap,first,prices)
    cuts=fit_cuts(slack_distribution(train,cap,first,rows),13)
    print('capacity',cap,'first target',first,'cuts',cuts,flush=True)
    for prefix,data in [('train',train),('held',held)]:
        slack=slack_distribution(data,cap,first,rows)
        total=sum(p for _,p in slack); assert abs(total-1)<1e-9
        saved=sum(p*cuts[bisect.bisect_right(cuts,s)-1] for s,p in slack if s>=0)
        print(prefix,'expected padding',sum(p*s for s,p in slack)-saved,'transmitted',14708+cap-saved,'worst',14708+cap,'query Mi',evaluate(data,cap,first,lookup(rows,8),prices)[0],flush=True)
    if cap == 62272:
        src = (HERE.parents[1] / 'prover/crates/r3core/src/open6.rs').read_text()
        table = src.split('const L1_T_Q35:', 1)[1].split('= &[',1)[1].split('];',1)[0]
        import re
        assert rows == [(int(k), int(v)) for k,v in re.findall(r'\((\d+), (\d+)\)', table)]
        lean = (HERE.parents[1] / 'lean/CompactBVerify.lean').read_text()
        assert 'def cutsBC : List Nat := ' + str(cuts) in lean
        print('All thresholds and cuts match the deployed sources.')
if __name__=='__main__': main()
