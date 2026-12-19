# The query and MCHG rows of lean/Lvm6Params17BS.lean in exact integers, under the caps (1,3,5,14) of d16525cd
# and the caps (1,2,4,11) of this entry. evaluate(tree, widths, new_rule) returns the allowance dA, A_eff, the largest
# admissible threshold T, 2^64/T and the expected sibling bytes of the multiproof.
import math, itertools, sys
from fractions import Fraction
LEVELS=[(16,7,6,745553),(12,10,4,133114),(8,13,4,24534)]
QUERIES=[30,21,17]
NEXTL=[1029,869,0]
DRAWC=[5,5,6]; DRAWKQ=[5,4,2]
TAILK=4440
S=2
CAPS_OLD={28:1,26:3,25:5,24:14}
CAPS_NEW={28:1,26:2,25:4,24:11}
DU_NEW={28:0,26:282,25:11,24:431}
# STALE below (kept for the record of d16525cd's design search): QUERIES, the caps tables, tmax (the pre-MC query
# row at the 2046 slack and A_eff = A_end + dA), deltaA, retro_ok, mv_ok and evaluate no longer describe this entry.
# Mean charging (Lvm6Params17BS at f67d75df) has no cap allowance: the query row is `queryMsgOKG 1 1 1 1` at A_end.
# tmax_mc(i) is that row's largest threshold and reproduces `queryT` exactly; `python3 ledger_rows.py mc` checks it.
QUERIES_MC=[30,22,17]
EIBU=2023
QUERYT_MC=[1835111359556,46826330965340,37212895191455]
WIDTHS_MC=[[31]*7+[30]*7+[29]*9,[31]*8+[30]*7+[29]*7,[31]*9+[30]*7+[29]*5]
def tmax_mc(i):
    k,R,_,aend=LEVELS[i]; n=2**(k+R); w=QUERIES_MC[i]
    return (EIBU*2**64*n**w)//(2048*((aend-1)**w*2**128+(w+S)*NEXTL[i]*n**w))
def tbits(t): return 64-(t.bit_length()-1)  # Lean `tBits`: 64 - log2 T
def tmax(i,aeff,w=None):
    k,R,_,_=LEVELS[i]; n=2**(k+R); w=w or QUERIES[i]
    den=2048*((aeff-1)**w*2**128+2*(w+S)*NEXTL[i]*n**w)
    return (2046*2**64*n**w)//den
def deltaA(i,row,caps):
    H=LEVELS[i][0]+LEVELS[i][1]
    return sum((caps[b]-1)*2**(H-(k+1)) for k,b in enumerate(row))
def rmax(row,d,caps): return 1+sum(caps[row[k]]-1 for k in range(d-1))
def lmax(i,d,T):
    pmax=33*2**27*T+TAILK
    num0=33*DRAWC[i]*2**32*T; den=32*2**d
    l0=(num0+den-1)//den+TAILK
    num1=33*DRAWKQ[i]*DRAWC[i]*pmax
    l1=(num1+den-1)//den+TAILK
    return l0+l1
def retro_ok(i,row,T,new):
    H=len(row); caps=CAPS_NEW if new else CAPS_OLD
    for d in range(1,H+1):
        b=row[d-1]
        if new:
            du=DU_NEW[b]; dn=DU_NEW[row[d]] if d<H else 0
            if b==28:
                if not 1025+dn<=2046: return False
            else:
                if not du+dn<=2045: return False
                if not 2**139*rmax(row,d,caps)*lmax(i,d,T)<=(2045-du-dn)*2**(8*b): return False
        else:
            if b!=28 and not 2**139*rmax(row,d,caps)*lmax(i,d,T)<=2045*2**(8*b): return False
    return True
def mv_ok(i,row,caps):
    H=len(row); w=QUERIES[i]
    return (2**H+deltaA(i,row,caps))**w<=2*(2**H)**w
def exp_sibs(H,q):
    # expected siblings needed at depth d (1..H): children at depth d missing = 2*U_{d-1} - U_d, U_d = distinct ancestors at depth d
    U=[2**d*(1-(1-2.0**-d)**q) for d in range(H+1)]
    return [2*U[d-1]-U[d] for d in range(1,H+1)]
def evaluate(i,row,new):
    caps=CAPS_NEW if new else CAPS_OLD
    H=len(row); dA=deltaA(i,row,caps); aeff=LEVELS[i][3]+dA; T=tmax(i,aeff)
    ok=T>0 and retro_ok(i,row,T,new) and mv_ok(i,row,caps) and row[0]==28
    sib=exp_sibs(H,QUERIES[i]); bytes_=sum(s*b for s,b in zip(sib,row))
    return dict(ok=ok and T>0,dA=dA,aeff=aeff,T=T,trials=(2**64/T if T>0 else 1e30),bytes=bytes_)
CUR=[[28]*15+[25,25]+[24]*6,[28]*16+[25,25]+[24]*4,[28]*16+[26,26,25,25,24]]
NEW=[[28]*11+[26]*3+[25]*3+[24]*6,[28]*13+[26]*2+[25]*2+[24]*5,[28]*11+[26]*3+[25]*6+[24]*1]
if __name__=='__main__':
    if sys.argv[1:]==['mc']:
        got=[tmax_mc(i) for i in range(3)]
        assert got==QUERYT_MC,got
        assert [tbits(t) for t in got]==[24,19,19]
        print('queryT (multiplier 1, A_end)',got,'grind bits',[tbits(t) for t in got])
        print('expected sibling bytes',[round(sum(x*b for x,b in zip(exp_sibs(len(r),QUERIES_MC[i]),r)),1) for i,r in enumerate(WIDTHS_MC)])
        sys.exit(0)
    # parent's schedule under its own caps (1,3,5,14), then under the caps (1,2,4,11), then this entry's schedule
    for i in range(3):
        print('tree',i,'parent schedule, parent caps',evaluate(i,CUR[i],False))
        print('tree',i,'parent schedule, new caps   ',evaluate(i,CUR[i],True))
        print('tree',i,'this entry                  ',evaluate(i,NEW[i],True))
