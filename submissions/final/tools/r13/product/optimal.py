"""Certified pruning with integer coefficients for the independent threshold family.
For the mean-product objective a single threshold change is linear in
its three unscaled moments. No enumeration of the full Cartesian product.
"""
from pathlib import Path
import itertools
from bisect import bisect_right
from fractions import Fraction as F
from bound import Q,UNIT,write,up
from opening_law import histogram,evaluate,moments,TREES,FRONT,CAPS
from collections import namedtuple
from math import prod
Row=namedtuple('Row','limit B M BM')

class Tape:
    def __init__(self,h,t,k):
        n=sum(h.values())
        den=t*UNIT
        N=n**k
        self.h=h;self.t=t;self.k=k;self.den=N*den
        keys=sorted(h)
        self.keys=keys
        suffix=[0]*(len(keys)+1)
        mass=n
        self.n=n
        for j in range(len(keys)-1,-1,-1):
            x=keys[j]
            # Probability numerator of a minimum of k draws at x.
            old=n-mass
            mass-=h[x]
            new=n-mass
            suffix[j]=suffix[j+1]+x*(new**k-old**k)
        assert mass==0
        table=[]
        self.breakpoints=[]
        self.first=[]
        weights=[n**e for e in range(k+1)]
        Z=G=0
        for i in range(len(keys)+1):
            if i:
                x=keys[i-1]
                self.breakpoints.append(F((x*G-Z)*den,n*Q))
                G+=h[x];Z+=h[x]*x
                self.first.append((Z,G))
            q=n-G
            sw=sk=0
            for r in range(1,k+1):
                term=q**(r-1)*weights[k-r]
                sw+=term;sk+=r*term
            assert G*sw+q**k==N
            assert G*sk+k*q**k==n*sw
            B=(Z*sw+suffix[i])*den
            M=n*sw*Q
            BM=(Z*sk+k*suffix[i])*Q
            table.append(Row(x if i else keys[0]-1,B,M,BM))
        assert self.breakpoints==sorted(self.breakpoints)
        assert table[-1].BM*self.den==table[-1].M*table[-1].B
        assert table[0].BM*self.den==table[0].M*table[0].B
        assert all(u.B<=v.B and u.M>=v.M for u,v in zip(table,table[1:]))
        self.rows=table
        for a in (0,1,len(table)//2,len(table)-1):
            self.independent(table[a])
    def independent(self,row):
        assert tuple(F(t,self.den)for t in row[1:])==moments(self.h,self.t,row.limit,self.k)
    def index(self,price):
        return bisect_right(self.breakpoints,price)
    def first_hit(self,j):
        # Uncapped memoryless stopping. Accept the first passing size
        # at most keys[j-1], hence independent size and waiting time.
        assert j>0
        z,g=self.first[j-1]
        return F(z,g), F(Q*self.n,self.t*UNIT*g)
    def limits(self):
        q=self.rows;d=self.den
        return (q[0].B//d,-(-q[-1].B//d),q[-1].M//d,-(-q[0].M//d))
    def restrict(self,s,c,others,front):
        # S in milliseconds, C in milliseconds per million serial nonce trials.
        # The omitted constant does not depend on the current row.
        lim=[a.limits()for a in others]
        minB=front+sum(a[0]for a in lim)
        maxB=front+sum(a[1]for a in lim)
        minM=sum(a[2]for a in lim)
        maxM=sum(a[3]for a in lim)
        a0,a1=s+c*minM,s+c*maxM
        b0,b1=c*minB,c*maxB
        # Select one witness with the smallest cost at the centre, then
        # drop a row only if it is strictly worse at ALL FOUR corners.
        ref=min(self.rows,key=lambda t:(a0+a1)*t.B+(b0+b1)*t.M+(2*c)*t.BM)
        keep=[]
        for v in self.rows:
            db=v.B-ref.B
            dm=v.M-ref.M
            floor=(a0 if db>=0 else a1)*db+(b0 if dm>=0 else b1)*dm+c*(v.BM-ref.BM)
            if floor<=0:keep.append(v)
        assert keep and ref in keep
        doc=dict(base_ms=s,ms_per_M=c,min_other_B=minB,max_other_B=maxB,
                 min_other_M=minM,max_other_M=maxM,reference=ref.limit,
                 candidates=len(self.rows),surviving=len(keep),
                 limits=' '.join(str(v.limit)for v in keep))
        return keep,doc

def score_fn(tapes,s,c,front):
    den=[t.den for t in tapes]
    D=prod(den)
    scale=[D//d for d in den]
    cross=[(i,j,scale[i]//den[j])for i in range(len(den))for j in range(len(den))if i!=j]
    def calc(rs):
        used=front*D
        effort=0
        for z,t in zip(scale,rs):
            used+=t.B*z
            effort+=(t.BM+front*t.M)*z
        for i,j,z in cross:effort+=rs[i].B*rs[j].M*z
        return s*used+c*effort
    return calc,D*1000

def cuts(rs):return '/'.join(str(r.limit)for r in rs)
def solve(tapes,s,c,front):
    choices=[];docs=[]
    for i,t in enumerate(tapes):
        v,cert=t.restrict(s,c,tapes[:i]+tapes[i+1:],front)
        cert['tree']=i
        choices.append(v);docs.append(cert)
    calc,D=score_fn(tapes,s,c,front)
    n=prod(len(k)for k in choices)
    best=min(itertools.product(*choices),key=calc)
    return F(calc(best),D),best,n,docs

def finite_test():
    # Exhaustive checks with small, nonuniform frequency tables and various
    # caps. They do not rely on the optimality of the additive policy.
    h=[{2:1,4:2,8:1},{1:2,4:5,9:1},{1:1,5:1,8:2}]
    count=0
    for caps in [(1,1,1),(2,2,2),(2,3,4),(8,7,5)]:
        tapes=[Tape(a,2**(41+i),k)for i,(a,k)in enumerate(zip(h,caps))]
        for s,c in itertools.product([100,5000,10000],[1,5,20]):
            calc,D=score_fn(tapes,s,c,10)
            total=list(itertools.product(*(t.rows for t in tapes)))
            opt,w,_,docs=solve(tapes,s,c,10)
            assert F(min(map(calc,total)),D)==opt
            for rs in total:
                vals=[moments(t.h,t.t,r.limit,t.k)for t,r in zip(tapes,rs)]
                B=10+sum(r[0]for r in vals)
                M=sum(r[1]for r in vals)
                BM=B*M+sum(z-x*y for x,y,z in vals)
                assert F(calc(rs),D)==(s*B+c*BM)/1000
                if F(calc(rs),D)==opt:
                    assert all(str(r.limit)in d['limits'].split()for r,d in zip(rs,docs))
                count+=1
    print('PASS',count,'small combinations, all minimizing ties preserved')

def run():
    finite_test()
    h=[histogram(*x[:3])for x in TREES]
    ll,B,M,BM=evaluate(h)
    tapes=[Tape(d,t[-1],c)for d,t,c in zip(h,TREES,CAPS)]
    sample=[a.rows[a.index(52)]for a in tapes]
    assert [v.limit for v in sample]==ll
    all_triples=prod(len(t.rows)for t in tapes)
    print('Independent thresholds, including the never-early-stop option',all_triples)
    data=[];records=[]
    for s,c in itertools.product([5320,5440,5560],[3,4,5,6,7,8,10,12,15,20]):
        calc,D=score_fn(tapes,s,c,FRONT)
        actual=(s*B+c*BM)/1000
        assert actual==F(calc(sample),D)
        result,winners,n,certs=solve(tapes,s,c,FRONT)
        records.extend(certs)
        for t,r in zip(tapes,winners):t.independent(r)
        assert result<=actual
        improved=actual-result
        data.append(dict(base_s=s/1000,ms_per_M=c,candidates=all_triples,surviving=n,
            best_limits=cuts(winners),released_limits=cuts(sample),released_sB=float(actual),
            minimum_sB=float(result),gain_sB_upper=up(improved),saving_pct_upper=up(100*improved/actual,8),
            equivalent_ms_upper=up(1000*improved/B)))
        if s==5440:print(c,n,cuts(winners),up(improved,3),up(100*improved/actual,6))
    write('optimum',data)
    write('survivors',records)
    print('PASS fixed-threshold optimization, exact mixed moments and independent recomputation')
if __name__=='__main__':run()
