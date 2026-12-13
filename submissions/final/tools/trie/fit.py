from model import *
def fit_cuts(slack,count):
    xs=[0]+sorted(x for x,p in slack.items() if x>0 and p>=1e-12)
    mass=[0.];moment=[0.]
    for x in xs:
        p=slack.get(x,0);mass.append(mass[-1]+p);moment.append(moment[-1]+x*p)
    def loss(i,j):return moment[j]-moment[i]-xs[i]*(mass[j]-mass[i])
    n=len(xs);cost=[loss(0,j) for j in range(n+1)];trace=[]
    for k in range(2,count+1):
        out=[math.inf]*(n+1);prev=[0]*(n+1)
        def fill(a,b,lo,hi):
            if a>b:return
            j=(a+b)//2
            out[j],prev[j]=min((cost[i]+loss(i,j),i) for i in range(lo,min(j-1,hi)+1))
            fill(a,j-1,lo,prev[j]);fill(j+1,b,prev[j],hi)
        fill(k,n,k-1,n-1);cost=out;trace.append(prev)
    cuts=[0];j=n
    for t in reversed(trace):
        j=t[j];cuts.append(xs[j])
    return sorted(cuts)

def fit(cap,price):
    cuts=[0,57,114,171,228,285,342,456,570,769]
    seen=set();choices=[]
    for _ in range(12):
        if tuple(cuts) in seen:break
        seen.add(tuple(cuts));p=Policy(cap,cuts,price)
        out,slack=p.measure();out.update(cap=cap,price=price,cuts=cuts,first=p.solve(0,cap)[1])
        choices.append((out['mean']+price*2**20*out['queryMi'],out))
        cuts=fit_cuts(slack,len(cuts))
        p.solve.cache_clear()
    _,best=min(choices,key=lambda x:x[0]);return best
if __name__=='__main__':
    cap=int(sys.argv[1]);price=float(sys.argv[2]);best=fit(cap,price)
    print(json.dumps(best),flush=True)
    (root/'fits').mkdir(exist_ok=True)
    (root/'fits'/f'{cap}-{price:g}.json').write_text(json.dumps(best,indent=2)+'\n')
