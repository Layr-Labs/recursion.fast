"""New compact format for the every-track D3S8 proofs (hunt 5).
old packed: front 48768 B (frontWidths runs) + payload region (CAP_OLD) ; new: static words + nonce bit stream + payload."""
import re,math,collections
SRC='ORIGINAL_SmallCapsDense.lean (the base entry 9db5d456)'
body=open(SRC).read().split('def frontWidths')[1].split(']')[0]
RUNS=[tuple(map(int,m)) for m in re.findall(r'\((\d+),\s*(\d+)\)',body)]
OLD=[];off=0
for c,w in RUNS:
    for i in range(c): OLD.append((off,w)); off+=w
OLD_FRONT=off; assert OLD_FRONT==48768 and len(OLD)==6670
DUP={4890:101,4891:102,4570:4568,4571:4569,5001:4982,5041:5033,5042:5034}
CONSTW={5051:(2,0,60),5052:(1,0,60)}   # full words coded (honest values 1, 0)
# grind classes estimated from 110 proofs (k bits) -> spec chosen by code3 optimiser (lam=3)
SPEC_BY={(0,1):(1,0,8),(1,1):(2,3,8),(2,1):(3,4,8),(3,1):(4,5,8),(2,2):None,(3,2):(4,5,16)}
def spec_for(k,w):
    if w==4: return (23,0,32)
    return spec_for0(k,w)
def spec_for0(k,w):
    import itertools
    t3=8*w; best=None
    for t1 in range(1,min(t3,30)):
        for t2 in range(0,12):
            if t1+t2+t3>64: continue
            if k==0: e,v=t1,0.0
            else:
                q=1-2.0**-k; m1=2**t1-1; m2=2**t2-1 if t2 else 0
                p1=q**m1; p2=q**(m1+m2) if t2 else p1
                vals=[(t1,1-p1),(t1+t2,p1-p2),(t1+t2+t3,p2)]
                e=sum(l*p for l,p in vals); v=max(0.0,sum(l*l*p for l,p in vals)-e*e)
            sc=e+3*(v**0.5)/25
            if best is None or sc<best[0]: best=(sc,(t1,t2,t3))
    return best[1]
def load_k():
    import json,os
    return json.load(open(os.path.join(os.path.dirname(__file__),'kclass.json')))
def layout(K):
    """K: dict logical nonce slot -> grind bits. Returns slots list (per logical j: ('w',u) or ('c',i)), specs, U"""
    slots=[];specs=[];u=0
    for j,(o,w) in enumerate(OLD):
        if j in DUP: slots.append(('w',slots[DUP[j]][1])); assert slots[DUP[j]][0]=='w'
        elif j in CONSTW: slots.append(('c',len(specs))); specs.append(CONSTW[j])
        elif w==8: slots.append(('w',u)); u+=1
        else: slots.append(('c',len(specs))); specs.append(spec_for(K[str(j)],w))
    assert all(t1 < 64 and t2 < 64 and t1 + t2 + t3 <= 64 for t1, t2, t3 in specs)  # one 64-bit window
    return slots,specs,u
def enc_field(v,sp):
    t1,t2,t3=sp; m1=(1<<t1)-1; m2=(1<<t2)-1
    if v<m1: return [(v,t1)]
    v-=m1
    if t2==0 or v>=m2:
        if t2: v-=m2
        assert v < (1<<t3), (v,sp)
        return [(m1,t1)]+([(m2,t2)] if t2 else [])+[(v,t3)]
    return [(m1,t1),(v,t2)]
class Fmt:
    def __init__(s,K,NB,CAP_NEW):
        s.slots,s.specs,s.U=layout(K); s.S=8*s.U; s.NB=NB; s.CAP=CAP_NEW
        s.SF=s.S+NB; s.F=s.SF+CAP_NEW
    def old_to_new(s,pi_old):
        """pi_old: packed old proof with payload region of len >= CAP? payload copied up to CAP_NEW (rest must be 0)."""
        W=lambda j: pi_old[OLD[j][0]:OLD[j][0]+OLD[j][1]]
        out=bytearray(s.F); bits=0; acc=0
        for j,(kind,x) in enumerate(s.slots):
            if kind=='w':
                if j in DUP: assert W(j)==W(DUP[j]), ('dup',j); continue
                out[8*x:8*x+8]=W(j)
            else:
                v=int.from_bytes(W(j),'little')
                for f,t in enc_field(v,s.specs[x]):
                    acc|=f<<bits; bits+=t
        nb=(bits+7)//8; assert nb<=s.NB, ('overflow',nb)
        out[s.S:s.S+nb]=acc.to_bytes(nb,'little')
        pay=pi_old[OLD_FRONT:]
        assert all(b==0 for b in pay[s.CAP:]), 'payload beyond new cap'
        out[s.SF:s.F]=pay[:s.CAP]
        return bytes(out),bits
    def new_to_old(s,pi_new,old_cap):
        """inverse, producing old layout with payload region old_cap"""
        out=bytearray(OLD_FRONT+old_cap)
        st=int.from_bytes(pi_new[s.S:s.S+s.NB],'little'); p=0
        vals=[]
        for sp in s.specs:
            t1,t2,t3=sp
            f1=(st>>p)&((1<<t1)-1); p+=t1; v=f1
            if f1==(1<<t1)-1:
                f2=0
                if t2: f2=(st>>p)&((1<<t2)-1); p+=t2; v+=f2
                if t2==0 or f2==(1<<t2)-1:
                    f3=(st>>p)&((1<<t3)-1); p+=t3; v+=f3
            vals.append(v)
        for j,(kind,x) in enumerate(s.slots):
            o,w=OLD[j]
            if kind=='w': out[o:o+w]=pi_new[8*x:8*x+8]
            else: out[o:o+w]=vals[x].to_bytes(w,'little')
        n=min(old_cap,s.CAP); out[OLD_FRONT:OLD_FRONT+n]=pi_new[s.SF:s.SF+n]
        return bytes(out)
