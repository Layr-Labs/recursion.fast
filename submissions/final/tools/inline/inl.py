"""inl.py: the inline set codec (tools/inlpack.py), the plan (Lvm6.Inl.plan) and the substitution on a compact circuit."""
import re, collections
def read_hex_modules(paths, var):
    hx=[]
    for p in paths:
        t=open(p).read()
        m=re.search(r'def '+var+r'\d* : String := "(.*)"', t, re.S)
        hx.append(m.group(1).replace("\\\n  ",""))
    return "".join(hx)
def decode_set(b):
    i=0
    def nat():
        nonlocal i
        v=sh=0
        while True:
            c=b[i]; i+=1; v|=(c&127)<<sh
            if c<128: return v
            sh+=7
    def unzz(u): return u//2 if u%2==0 else -(u+1)//2
    n=nat(); items=[]; px=pw=0
    for _ in range(n):
        x=px+unzz(nat()); u=nat(); w=pw+unzz(u//2)
        items.append((x,w,u%2)); px,pw=x,w
    assert i==len(b)
    return items
# GF(2^64) multiplication for K coefficients: need the field polynomial. Coefficients c=(c0,c1) in E2 = K[X]/(...)
# limb k of a coefficient: c0 (k=0) or c1 (k=1); unit of limb k: (1,0) or (0,1).
def gf64_mul(a,b,poly=0x1B):
    # carry-less multiply then reduce modulo x^64 + x^4 + x^3 + x + 1 (to be confirmed against the Rust field)
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
    # reduce
    for i in range(127,63,-1):
        if (r>>i)&1: r^=(1<<i)|(poly<<(i-64))
    return r
def plan(ents, com_lo, com_hi, items, mul=gf64_mul):
    """ents: list of (x,o,y,(c0,c1)). Returns (D: dict word->list of (y, cK)), S: set of deleted slots) or raises."""
    S=set(it[0] for it in items)
    rows=collections.defaultdict(list)
    for e in ents:
        if e[0] in S: rows[e[0]].append(e)
    D={}; lim=collections.defaultdict(lambda:[False,False])
    for (x,w,k) in items:
        row=rows[x]
        hits=[e for e in row if e[2]==w]
        if len(hits)!=1: raise ValueError(('defLimb',x,w,len(hits)))
        c=hits[0][3]
        kk=0 if c==(1,0) else 1 if c==(0,1) else None
        if kk is None or kk!=k: raise ValueError(('unit',x,w,c,k))
        if not all(e[1] in (2,3) for e in row): raise ValueError(('rowOk',x))
        if w in D: raise ValueError(('dup',w))
        if not (com_lo<=w<com_hi): raise ValueError(('com',w))
        form=[]
        for e in row:
            if e[2]==w: continue
            ck=e[3][k]
            if ck==0: continue
            g=D.get(e[2])
            if g is None: form.append((e[2],ck))
            else: form.extend((y,mul(ck,cy)) for (y,cy) in g)
        D[w]=form
        lim[x][k]=True
    for (x,w,k) in items:
        row=rows[x]
        if any(q[0] in D for q in D[w]): raise ValueError(('expanded',w))
        for kk in (0,1):
            if not lim[x][kk] and any(e[3][kk]!=0 for e in row): raise ValueError(('limb',x,kk))
    return D,S
def e2_mul_ofK(c, k, mul=gf64_mul):
    return (mul(c[0],k), mul(c[1],k))
def inline(ents, D, S, mul=gf64_mul):
    """substEnts, then merged by key (x,o,y) with coefficients added, zeros dropped, sorted."""
    acc={}
    for (x,o,y,c) in ents:
        if x in S: continue
        f=D.get(y)
        if f is None:
            k=(x,o,y); a=acc.get(k)
            acc[k]=c if a is None else (a[0]^c[0],a[1]^c[1])
        else:
            for (yy,cy) in f:
                cc=e2_mul_ofK(c,cy,mul); k=(x,o,yy); a=acc.get(k)
                acc[k]=cc if a is None else (a[0]^cc[0],a[1]^cc[1])
    out=[(x,o,y,c) for (x,o,y),c in acc.items() if c!=(0,0)]
    out.sort()
    return out
