import sys,collections; from fmt import *
K=load_k(); slots,specs,U=layout(K)
dist={0:1.0}
ci=0
for j,(kind,x) in enumerate(slots):
    if kind!='c': continue
    sp=specs[x]; t1,t2,t3=sp
    if j in CONSTW: outs=[(t1,1.0)]
    else:
        k=K[str(j)]
        if k==0: outs=[(t1,1.0)]
        else:
            q=1-2.0**-k; m1=2**t1-1; m2=2**t2-1 if t2 else 0
            p1=q**m1; p2=q**(m1+m2) if t2 else p1
            outs=[(t1,1-p1),(t1+t2,p1-p2),(t1+t2+t3,p2)] if t2 else [(t1,1-p1),(t1+t3,p1)]
    nd=collections.defaultdict(float)
    for b,pr in dist.items():
        for l,pl in outs:
            if pl>0: nd[b+l]+=pr*pl
    dist={b:p for b,p in nd.items() if p>1e-30}
mean=sum(b*p for b,p in dist.items())
def q(eps):
    c=0
    for b in sorted(dist,reverse=True):
        c+=dist[b]
        if c>eps: return b
print('U',U,'S',8*U,'coded',len(specs),'mean B %.1f'%(mean/8), {e:(q(e)+7)//8 for e in (1e-6,1e-8,1e-9,1e-10,1e-12)})
print(collections.Counter(specs))
