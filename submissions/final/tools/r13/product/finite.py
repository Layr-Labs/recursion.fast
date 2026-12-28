"""Exact dynamic programming on independent, small finite examples.
One raw unit costs one time unit. A pass costs either one or three units.
This artificial example can exhaust all states, including elapsed-work decisions.
"""
from bound import F,bounds,aggregate,charge,upper_sqrt,write
from opening_law import threshold,moments
from functools import lru_cache
import itertools
def solve(h,caps,front,s,mode='product',price=None,rule=None):
    @lru_cache(None)
    def value(i,B,M,k,best):
        if i==len(h):
            return F((s+M)*B)if mode=='product'else B+price*M
        stop=None if not k else value(i+1,B+best,M,0,0)
        if k==caps[i]:return stop
        if rule and k and best<=rule[i]:return stop
        n=2*sum(h[i].values())
        cont=sum(F(count,n)*value(i,B,M+cost,k+1,min(x,best)if k else x)
                 for x,count in h[i].items() for cost in (1,3))
        if not k or rule:return cont
        return min(stop,cont)
    return value(0,front,0,0,0),value.cache_info().misses
def run():
    docs=[]
    for h,caps,front in [
           ([{2:1,5:4,8:3},{1:3,5:1,7:6}],(2,3),9),
           ([{1:2,3:1,6:1},{1:1,4:1,10:3},{3:1,5:2,7:4}],(2,2,2),12)]:
        k=len(h)
        ext=dict(min_B=aggregate([bounds(v,c,True)for v,c in zip(h,caps)],front),
                 max_B=aggregate([bounds(v,c,False)for v,c in zip(h,caps)],front),
                 min_M=(F(2*k),F(k)),max_M=(F(2*sum(caps)),F(sum(caps))))
        for s in [1,5,12,20,25,30,40,60,90,120,240]:
            b=F(front+5*k)
            m=F(2*k)
            p=b/(s+m)
            rule=[threshold(v,1<<63,p*10**6)for v in h]
            add,count=solve(h,caps,front,s,'add',p)
            best,other=solve(h,caps,front,s)
            actual,_=solve(h,caps,front,s,rule=rule)
            fixed,_=solve(h,caps,front,s,'add',p,rule)
            means=[moments(v,1<<63,t,c)for v,t,c in zip(h,rule,caps,strict=True)]
            B=front+sum(r[0]for r in means)
            M=10**6*sum(r[1]for r in means)
            BM=B*M+10**6*sum(w-x*y for x,y,w in means)
            assert actual==s*B+BM and add==fixed==B+p*M
            floor=(s+m)*add-b*m-charge(ext,b,m,upper_sqrt)
            assert floor<=best<=actual
            docs.append(dict(trees=k,base=s,states=other,additive_price=str(p),
                 additive_minimum=str(add),product_minimum=str(best),fixed_score=str(actual),
                 lower_bound=float(floor),gap=float(actual-best)))
    assert any(x['gap']>0 for x in docs)and any(x['gap']==0 for x in docs)
    print('Full finite DP',len(docs),'cases',sum(x['states']for x in docs),'states, strict gaps in',sum(x['gap']>0 for x in docs))
    write('finite',docs)
if __name__=='__main__':run()
