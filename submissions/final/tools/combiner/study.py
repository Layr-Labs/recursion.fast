"""Fit compact-branch stopping policies and test them on independent trie samples."""
import bisect
import functools
import math
import os
import re
import sys
from collections import Counter, defaultdict
from itertools import accumulate, product
from pathlib import Path

HERE=Path(__file__).resolve().parent
ENTRY=HERE.parent.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(ENTRY/'prover/tools/l8-sim'))
import l22, whir
from policy import dp

def hist(path):
    counts=defaultdict(Counter)
    for row in path.read_text().splitlines():
        i,q,u,s,n=map(int,row.split())
        counts[i,q][u*[344,256,496][i]+(228*s+7)//8]+=n
    out={}
    for k,dist in counts.items():
        total=sum(dist.values()); xs=sorted(dist); ps=[dist[x]/total for x in xs]
        out[k]=xs,ps,list(accumulate(ps))
    return out

def fit(D,cap,cost):
    best,t0,V1=dp(D,cap,cost)
    return best,t0,V1

def table(V1,cap,firstdist):
    # Key by the exact remaining bytes. Prune transitions to keep a compact monotone lookup.
    # Represent below-range as 0 (fallback to remaining cap, same as parent).
    rows=[]
    for k in sorted({cap-x for x in firstdist[0]}):
        v,t=V1(k)
        v=t or 0
        if not rows or rows[-1][1]!=v: rows.append((k,v))
    return rows

def level(dist,target,limit):
    xs,probs,cdf=dist
    n=bisect.bisect_right(xs,target)
    p=(cdf[n-1] if n else 0.0)
    fail=(1-p)**limit
    et=(1-fail)/p if p else limit
    out=[(xs[i],probs[i]*et) for i in range(n)]
    if fail>0:
        prev=fail
        for i in range(n,len(xs)):
            prob=max(0.0,1-cdf[i])**limit
            if prev>prob: out.append((xs[i],prev-prob))
            prev=prob
    return out,et

def evaluate(D,cap,t0,t1,prices,tries=(256,4096,1000000)):
    a0,e0=level(D[0],t0,tries[0]); work=[e0,0.0,0.0]; failure=0.0
    for s0,p0 in a0:
        r=cap-s0
        a1,e1=level(D[1],min(r,t1(r)),tries[1])
        work[1]+=p0*e1
        for s1,p1 in a1:
            j=bisect.bisect_right(D[2][0],r-s1)
            p=D[2][2][j-1] if j else 0.
            miss=(1-p)**tries[2]
            failure+=p0*p1*miss
            work[2]+=p0*p1*((1-miss)/p if p else tries[2])
    return sum(x*y for x,y in zip(work,prices)),failure,work

def lookup(rows,grid=1):
    def threshold(r):
        j=bisect.bisect_right(rows,(r-r%grid,10**9))
        return (rows[j-1][1] if j else 0) or r
    return threshold

def original_table():
    import json
    return [tuple(row) for row in json.loads((HERE / 'parent-table.json').read_text())]
