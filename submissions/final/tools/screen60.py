"""Price alternate five-level P17S shapes. These are relaxed screens, not
soundness certificates. Only compare against the deployed schedule. Allow
different cap depths and folds, and account for the next proof's input size.
"""
from functools import lru_cache
from math import comb, isqrt
import expect59 as b

H, Q = b.H1, b.Q1
F, C = (6,4,4,4,4), (7,6,6,6,6)
BASE = 389120  # query, OOD, batch

def shape(hs, fs):
    k = 24
    for i,(h,f) in enumerate(zip(hs,fs)):
        k -= f
        yield h,k,f,16<<f if i else 368

def counts(hs,fs,cs,qs):
    pi = trace = calls = reads = 0
    for (h,k,f,w),c,q in zip(shape(hs,fs),cs,qs):
        path = h-c
        draws = (q-1)//(128//h)+1 + 2*f + k+f
        body = q*(w+32*path)+(32<<c)+88*f
        pi += body
        trace += body + q*(40+72*path)+72*draws
        calls += q*(1+path)+draws
        # LvmQLinkSound.pchunks has a full power-of-two chunk and a
        # second rounded chunk (at least two). Four table reads per position.
        whole = 1<<(q.bit_length()-1)
        rest = q-whole
        reads += 4*(whole+(1<<max(1,(rest-1).bit_length()) if rest else 0))
    # Last high coefficients are sent as part of the final polynomial.
    tail = (16<<k)+40*k
    return pi+tail,trace+tail+72*k,calls+k,reads

def commitment(hs,fs,cs):
    for i,((h,k,f,w),c) in enumerate(zip(shape(hs,fs),cs)):
        yield ((2+(w+32)//136)*(1<<h)-(1<<c),k*(1<<(h-1))*(w//8 if i else 48))

def bits(x):
    return max(1,((8*x+6)//7-1).bit_length())

@lru_cache(None)
def choices(h,k,f,first):
    # Drop the next-list term, fold witnesses, query minimality and buffer
    # constraints. At fixed query work take the largest admissible endpoint
    # to minimize the Johnson list. Check the integer inequality exactly.
    n = 1<<h
    d = (1<<k)-1+f
    lo = isqrt(n*(d+1))+f+1
    opts = []
    for q in range(1,161 if first else 101):
        best = 1<<25
        for g in range(1,25):
            if 1<<g >= best: break
            bound = (7<<(h*q+g)) >> 131
            if (lo-1)**q > bound: continue
            a = min(n,1+int(2**(h+(g-128.1926450779424)/q)))
            while (a-1)**q > bound: a -= 1
            while a<n and a**q <= bound: a += 1
            u = a-f
            L = n*(u-d)//(u*u-n*d)
            if first and L>166: continue
            val = (1<<g)+(1<<bits(comb(L,2)*(k+f)))
            if first: val += 1<<bits(56*L)
            best = min(best,val)
        if best < (opts[-1][1] if opts else 1<<25):
            opts.append((q,best))
    return opts

reference = counts(H,F,C,Q)
assert reference[-1]==1160

def solve(hs,fs,flex=False):
    states = {0:(0,(),())}
    for i,(h,k,f,w) in enumerate(shape(hs,fs)):
        nxt = {}
        for q,v in choices(h,k,f,i==0):
            # All costs in the DP are grind only. Use cheapest encoding.
            cost,c = min((q*(w+32*(h-c))+(32<<c),c)
                         for c in (range(4,9) if flex else (C[i],)))
            for z,(t,qs,cs) in states.items():
                new = z+cost
                if new>248168 or t+v>=nxt.get(new,(1<<25,))[0]: continue
                nxt[new] = t+v,qs+(q,),cs+(c,)
        states = {}
        best = 1<<25
        for z in sorted(nxt):
            if nxt[z][0]<best:
                states[z] = nxt[z]
                best = nxt[z][0]
    rows = []
    for v,qs,cs in states.values():
        d = [x-y for x,y in zip(counts(hs,fs,cs,qs),reference)]
        if d[0]<=0:
            rows.append((v,qs,cs,d))
    if not rows: return None
    v,qs,cs,d = min(rows)
    perm = sum(p for p,_ in commitment(hs,fs,cs))
    delta = sum(p for p,_ in commitment(H,F,C))-perm + BASE-v+(sum(F)-sum(fs))*1024
    return (round(delta*16*76878.3348/b.rate),qs,cs,v,248168+d[0],(548240+d[1])//136+1,4284+d[2],2776+d[3])

if __name__=='__main__':
    print('L0-L4 (commitment permutations, butterfly proxy)',list(commitment(H,F,C)))
    print('H F flex-caps -> gain, queries, caps, variable trials, pi, sponge rows, FS calls, padded read proxy')
    for hs,fs in [(H,F),((20,18,16,14,12),(6,4,4,4,3)),((20,17,17,15,12),F),((20,18,16,15,12),F),
                  ((20,18,17,14,12),F),((20,18,17,15,11),F),
                  (H,(6,3,4,4,4)),(H,(6,5,4,4,3)),(H,(6,4,3,4,5)),(H,(6,4,4,4,3)),
                  ((20,17,16,14,12),(6,5,4,4,3)),((20,17,16,14,11),(6,5,4,4,4))]:
        for flex in (False,True):
            print(hs,fs,flex,solve(hs,fs,flex))

def alternate():
    """A coupled candidate. Test individual WHIR rows with the same integer
    arithmetic as expect59. It requires a new verifier layout and proofs."""
    import sys
    sys.path.insert(0,str(b.F/'prover/tools/l8-sim'))
    from whir import levelRoundsOK, listOf, queryOK, admits
    hs,fs,cs = (20,18,16,14,13),(6,4,4,4,3),(7,6,6,5,5)
    qs,gq,go = (114,58,40,31,26),(16,15,14,14,13),(15,15,14,13,13)
    ends = (529622,67683,9034,1271,380)
    ws = [(28,4631,529616),(14,1662,67679),(6,366,9030),(5,224,1267),(30,1507,377)]
    levels = [(k,h-k,f,a,[v]*f) for (h,k,f,_),a,v in zip(shape(hs,fs),ends,ws)]
    lists = list(map(listOf,levels))+[0]
    assert lists==[49,47,36,38,49,0] and admits(56*lists[0],12)
    for i,lv in enumerate(levels):
        assert levelRoundsOK(lv,10) and queryOK(lv,qs[i],lists[i+1],gq[i])
        assert admits(comb(lists[i],2)*(lv[0]+lv[2]),go[i])
    grind = (1<<12)+sum(1<<x for x in gq+go)
    delta = [x-y for x,y in zip(counts(hs,fs,cs,qs),reference)]
    print('Next circuit, verify separately. Changes to bytes, trace, queries, opening reads:',delta)
    perm = sum(p for p,_ in commitment(H,F,C))-sum(p for p,_ in commitment(hs,fs,cs))
    # The extra tail round has grind 2.
    saved = BASE-grind+1024-4
    print('Coupled alternative savings:',saved,'trials,',perm,'commitment permutations')
    for rate in (196.7e6,244e6,300e6):
        seconds = saved/b.rate+perm/rate
        print('At %.1f M/s, %.1f points. Net overhead per proof to stay above 2500: %.3f ms'%
              (rate/1e6,16*76878.3348*seconds,1000*(seconds-2500/16/76878.3348)))

if __name__=='__main__':
    alternate()
