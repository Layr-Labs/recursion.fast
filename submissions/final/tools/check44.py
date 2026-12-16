#!/usr/bin/env python3
"""Audit the EV544 PR488 transcript with padded leaves and packed nonce chains.
Optional signed-fixture mode checks the wire and trace.
Use only with the challenge's trusted harness. Does not evaluate the verifier,
re-answer the private oracle, evaluate the GKR identities or run Lean's kernel.
"""
import argparse
from ast import literal_eval
from collections import Counter
from hashlib import sha1, sha256
from math import comb, factorial
from pathlib import Path
import re
import sys

HEIGHT = (23, 22, 21)
ROWS = (30, 22, 17)
LEAF = (344, 256, 256)
PREFIX = (0, 104, 104)
SENT = (340, 256, 240)
WIDTH = ([32]+[28]*11+[26]*3+[25]*3+[24]*6,
         [32]+[28]*10+[26]*2+[25]*9+[24],
         [32]+[28]*11+[26]*3+[25]*6+[24])
QUERY = (1482313335263, 17786047535697, 15811251098380)
FOLD = (5771603405950538, 5766185755694640, 6008715251124900)
BATCH = 2440244925211873
CAPS = {28:1, 26:2, 25:4, 24:11}
DRIFT = {28:0, 26:282, 25:11, 24:431}
DELTA = (5558,6148,1284)
FRONT = 12846
LOGICAL = 14368
MAX = 64306
FRAME_LIMIT = 64418
OVERHEAD = 239255
LENGTHS = {7:1,32:148,40:56,69:1531,72:110,88:19,104:15,120:2,128:1,160:1,
           288:1,349:30,365:39,752:1,856:1,1048:1,4192:1}
Q = 1 << 128
U = 1 << 64

def need(ok, why):
    if not ok:
        raise ValueError(why)

def digits(expr):
    return tuple(int(v) for v in expr.split(','))

def one(pat, text):
    matches = re.findall(pat, text, re.M)
    need(len(matches) == 1, pat)
    return matches[0]

def git_hash(kind, data):
    return sha1(kind + b' ' + str(len(data)).encode() + b'\0' + data).digest()

def ceil(n,d):
    return (n+d-1)//d

def u64(x):
    return x.to_bytes(8,'little')

def proof_threshold(k,width,tree):
    if width==30:
        return QUERY[tree]
    if width in (17,18):
        return FOLD[tree]
    # The first nonce of a pure chain is allowed a 6-bit field for a 1-bit grind.
    # The rest of each chain uses 2-bit fields, except the 4-bit closing grind.
    if k in (1584,6544):
        need(width==6,'chain lead')
        return U//2
    return {0:U,2:U//2,5:U//16,6:U//4,7:U//8,19:BATCH}[width]

def le(b):
    return int.from_bytes(b,'little')

def audit_security(proof):
    levels = literal_eval(one(r'^def levels .*:=\n  (\[[\d,\s\[\]()]+\])$', proof))
    widths = literal_eval(one(r'^def mchgBytesList .*:=\n  (\[[\d,\s\[\]]+\])$', proof))
    need(tuple([32]+row for row in widths) == WIDTH, 'Lean depth schedule')
    for name, want in [('queries',ROWS), ('queryT',QUERY), ('foldT',FOLD), ('foldNeed',(3193,3196,3067))]:
        need(digits(one(r'^def '+name+r' .*:= \[([\d, ]+)\]$',proof)) == want,name)
    need(int(one(r'^def batchT .*:= (\d+)$',proof)) == BATCH,'batch threshold')
    need(sum(w < 28 for row in widths for w in row) == 34 <= 64,'depth count')
    need(2 * 32**24 <= 33**24, 'tail margin')
    need(int(one(r'^def stackedClaims .*:= (\d+)$',proof))==7,'stacked claims')
    need(int(one(r'^def oodSamples .*:= (\d+)$',proof))==2,'two OOD samples')
    # Exact rational supporting tangents and rounded drift charges, in units of 2^-139.
    for name,expected in [('mchgCapOfBytes',CAPS),('mchgDeltaU',DRIFT),
                          ('mchgLNum',{2:11,4:2,11:4}),('mchgLDen',{2:10})]:
        table=proof.split('def '+name+' :',1)[1].split('\n\n',1)[0]
        need(dict((int(k),int(v)) for k,v in re.findall(r'\| (\d+) => (\d+)',table))==expected,name)
    for b,c in CAPS.items():
        if b==28:
            need(c==1 and DRIFT[b]==0,'full width cap')
            continue
        ln,ld={2:(11,10),4:(2,1),11:(4,1)}[c]
        den=factorial(c)*2**(c*(8*b+1))
        num=2**(192*c)
        need(c>=2 and ((c,ln,ld)==(2,11,10) or (ld==1 and c<=ln*ln)),'slope')
        need(num*2**30<=den and ceil(ln*num*2**43,ld*(den-num))==DRIFT[b],'supporting tangent')
    js = []
    need(len(levels)==3 and all(r[0]==28 for r in widths),"top width")
    for i,(k,r,f,aend,witness) in enumerate(levels):
        h, q, t = HEIGHT[i], ROWS[i], QUERY[i]
        n, d = 1 << h, (1 << k) - 1 + f
        need(h==k+r and f==len(witness)==(6,4,4)[i] and k==(16,12,8)[i],'level shape')
        jl = lambda a, degree: n*(a-degree)//(a*a-n*degree)
        # Sum the interpolation dimensions directly, independently of sixSum.
        budget = []
        for j,(m,D,b) in enumerate(witness,1):
            a = aend-f+j
            M = min(D,(m*a-D-1)//d)
            need(1<=m and 1<=M and d+1<b<a<=n and n*(d+1)<b*b and
                 n*d<(a-1)**2 and comb(n,2)<=Q, 'fold dimensions')
            need(n*sum((m-t)*(D+1-t) for t in range(min(m-1,M)+1)) <
                 sum((m*a-D-d*t)*(D+1-t) for t in range(M+1)), 'interpolation admission')
            budget.append(jl(b,d+1)+2*jl(a-1,d)+
                          ceil(D*D*(a-b)**2+4*d*d*M*M*D**3*n*n,Q*(a-b)**2))
        need(max(budget)==(3193,3196,3067)[i] and
             2046*U//(2048*max(budget))==FOLD[i], 'fold thresholds')
        need(n*d<(aend-f)**2, 'list dimensions')
        js.append(jl(aend-f,d))
        need(2048*comb(js[-1],2)*(k+f)**2*U<=2046*2**192, 'OOD pair')
        C = 128//h
        K = ceil(q,C)-1
        need((C,K)==((5,5),(5,4),(6,2))[i], 'draw extraction')
        passes = 33*2**27*t + 4440
        delta, reach = 0,1
        for depth,b in enumerate(widths[i],1):
            child=DRIFT[widths[i][depth]] if depth<h else 0
            if b==28:
                need(1025+child<=2046,'top-band drift')
            else:
                load = ceil(33*C*(1<<32)*t,32<<depth) + ceil(33*K*C*passes,32<<depth) + 8880
                residual=2045-DRIFT[b]-child
                need(residual>=0 and (1<<139)*reach*load<=residual*(1<<(8*b)), 'coupled retroactive load')
            delta += (CAPS[b]-1) << (h-depth)
            reach += CAPS[b]-1
        need(delta==DELTA[i] and (n+delta)**q<=2*n**q,'agreement overhead')
    need(js==[944,1029,869] and BATCH==2046*U//(2048*8*js[0]),'list or batch')
    for i,(_,_,_,aend,_) in enumerate(levels):
        n,q,t = 1<<HEIGHT[i],ROWS[i],QUERY[i]
        a = aend+DELTA[i]
        nxt = (js+[0])[i+1]
        def allowed(z,w):
            return 2046*U*n**w//(2048*((z-1)**w*Q+2*(w+2)*nxt*n**w))
        need(allowed(a,q)==t and allowed(a,q-1)<t and allowed(a+1,q)<t,'query margins')

def schedule():
    """Construct all logical bytes, nonces and queries from the shape-B protocol.
    Each element is (query size, PoW threshold or None, opening tree or None).
    A draw absorbs every pending word. Openings do not mutate the transcript.
    """
    frames=[(7,None,None),(856,None,None)]
    slots={}
    offset=consumed=824
    roots=[]
    ends=[]
    def send(n):
        nonlocal offset
        offset+=16*n
    def cap():
        roots.append(offset)
        send(2)
        draw()
    def draw(n=1,threshold=None):
        nonlocal consumed
        for _ in range(n):
            frames.append((32+offset-consumed,threshold,None))
            consumed=offset
    def grind(bits,threshold=None):
        nonlocal offset
        slots[offset]=bits
        offset+=8
        draw(threshold=threshold if threshold is not None else U >> (bits-4))
    def rounds(n,arity=2):
        for _ in range(n):
            send(arity)
            grind(6)
    def ood(n):
        grind(0,U)
        draw(2*n-1)
        send(2)
    # Accumulator, commitment, OOD and the sponge caller.
    send(43)
    cap()
    ood(22)
    for j in range(13):
        grind(6 if not j else 2,U//2)
    grind(5,U//16)
    draw(8)
    # Three spatial layers, followed by the input, link and typed wiring.
    send(1)
    for layer in range(3):
        rounds(16)
        rounds(9,2 if not layer else 3)
        send(4)
        grind(7)
    rounds(8)
    send(63)
    for j in range(18+21):
        grind(6 if not j else 2,U//2)
    rounds(21)
    send(2)
    grind(6)
    rounds(21)
    send(16)
    draw()
    grind(19,BATCH)
    draw(16)
    for i,(h,q,f) in enumerate(zip(HEIGHT,ROWS,(6,4,4))):
        for j in range(f):
            send(4)
            grind(18 if (i,j)==(2,3) else 17,FOLD[i])
            draw()
        if i<2:
            send(f)
            cap()
            ood((16,12)[i])
        else:
            need(offset==10200,'novel basis offset')
            send(260)
            draw()
        grind(30,QUERY[i])
        draw(ceil(q,128//h)-1+(i<2))
        ends.append(offset)
        frames.extend([(PREFIX[i]+LEAF[i]+5,None,i)]*q)
        frames.extend([(69,None,i)]*(h*q))
        if i<2:
            send(1)
    need(roots==[1512,9368,9816] and ends==[9448,9896,14368],'commitment and opening offsets')
    need(offset==consumed==LOGICAL and len(frames)==1958,'query schedule')
    need(sum(t is not None for _,t,_ in frames)==len(slots)==203,'ground groups')
    need(Counter(n for n,_,_ in frames)==LENGTHS,'query classes')
    need(24+32*(133+16)+sum(n+40 for n,_,_ in frames)==OVERHEAD,'signed overhead')
    ground=[t for _,t,_ in frames if t is not None]
    for (k,w),t in zip(slots.items(),ground,strict=True):
        tree=int(k>9440)+int(k>9888)
        need(proof_threshold(k,w,tree)==t,'nonce thresholds and widths')
    return frames,slots

def cost(i, positions):
    nodes=set(positions)
    size=SENT[i]*len(nodes)
    for width in WIDTH[i][:0:-1]:
        parents={n//2 for n in nodes}
        size+=(2*len(parents)-len(nodes))*width
        nodes=parents
    return size

def audit_entry(entry):
    lean=entry/'lean'
    fs=entry/'prover/crates/fs6/src'
    files=sorted(lean.glob('*.lean'))
    tree=b''.join(b'100644 '+p.name.encode()+b'\0'+git_hash(b'blob',p.read_bytes()) for p in files)
    need(len(files)==952==len(list(lean.rglob('*.lean'))) and
         git_hash(b'tree',tree).hex()=='988d581031bef304aadd66718da6c0a2b9a0b857','PR488 Lean tree')
    for f,digest in {
        'claim.json':'8c5ff6789525b0c447e09ba7b3fb927321dd7badca43e5481cfd10196fbdcb21',
        'prover/qblob.s':'5c951470b8c118c4a84f63d770a62e4e936e69d7343734cf2bdd6e3aa2bc39ee',
        fs/'lib.rs':'7679cb676cda2201786a4abe24129c69345c7bd452af07815661f07138982813',
        fs/'fixed.rs':'1faf5857ca603fe4d3a5a19799fde974a1cf5598c6b4750aa8c9b7093c7274f0',
        fs/'oracle.rs':'e337a31e90112929f86718f8fb8f2578e327057fbe3679b4275dea832797b70f',
        fs/'params.rs':'9bc78bc9ff99d75d59f8292f3f0c67292b473ba248f0d341fa2f91228d13cc1c',
        fs/'diet.rs':'e9d22447af57dc9fa83df09609215fb74669c1e38816d671781cd6406a6c67ed',
        fs/'schedule.rs':'e51a45b86aca6f75bc2cf8cadab105c262ab7fa5283ad1be3a575a3e3df2cf41',
        fs/'merkle.rs':'75cbbe243b26e1a5b8ef9971de7b62dfe49c8d4067740fec02ea6001a9c1e47c',
        fs/'transcript.rs':'de6d83a75666fee9218a3b6aa22885795fbd105dfc4b41e1ca1c9fd3e422feb7',
        fs/'sub32_l0.rs':'60fed211045c0d8938dd4d5a92c7d58d75aeb7ed3f8c449f6792490b0e67dfdd',
        fs/'codec.rs':'a98abc2851f41451e375c03ae8c4597853613893d9a2c4831fc8f42015f9b5fc'
    }.items():
        need(sha256((entry/f).read_bytes()).hexdigest()==digest,str(f))
    audit_security((lean/'Lvm6Params17BS.lean').read_text())
    params=(fs/'params.rs').read_text()
    levels=one(r'^const PB_LEVELS: \[Level; 3\] = \[([^\]]+)\];',params)
    rows=[digits(x) for x in re.findall(r'level_f\(([^)]+)\)',levels)]
    need([r[:4] for r in rows]==list(zip(HEIGHT,[0]*3,LEAF,ROWS)),'Rust tree shape')
    for name,expected in [('query',QUERY),('fold',FOLD)]:
        need(digits(one(r'^    '+name+r': \[([\d, ]+)\],$',params))==expected,'Rust PoW')
    need(int(one(r'^    batch: (\d+),$',params))==BATCH,'Rust batch')
    merkle=(fs/'merkle.rs').read_text()
    need('if tree == 0 { 0 } else { keccak256::POSITION_PAD }' in merkle,'Rust prefix')
    need('def mchgLeafPad : ℕ → ℕ\n  | 0 => 0\n  | _ => 104' in
         (lean/'BipartiteMerkle.lean').read_text(),'Lean prefix')
    table=one(r'^const WIDTHS: .*? = \[([^\;]+)\];',merkle)
    need(tuple(list(digits(x)) for x in re.findall(r'&\[([\d, ]+)\]',table))==WIDTH, 'Rust widths')
    spec=(lean/'ShortFrontBDef.lean').read_text()
    layout=literal_eval(one(r'^def frontSpec .*:= #(\[[\d,\s\[\]()]+\])$',spec))
    for key,n in dict(logicalFrontB=LOGICAL,shortFrontBytes=FRONT,denseWordsB=1796,wireDataWordsB=1586,
                      wireDataEndB=12696,wireMainNonceBitsB=1194,wireNonceBitsB=1242,wirePadBitsB=6).items():
        need(int(one(r'^abbrev '+key+r' : Nat := (\d+)$',spec))==n,key)
    basis=one(r'^pub const BASIS32: .*? = \[([^\]]+)\];',(fs/'sub32_l0.rs').read_text())
    basis=tuple(int(x,16) for x in re.findall('0x[0-9a-f]+',basis))
    coords=one(r'^def coordinates .*:= #\[([^\]]+)\]',(lean/'Subfield32Domain.lean').read_text())
    need(len(basis)==32 and tuple(int(x,16) for x in re.findall('0x[0-9a-f]+',coords))[:32]==basis,
         'Lean/Rust subfield coordinates')
    _,slots=unpack(b'\x53'+bytes(6)+b'\x03'+bytes(LOGICAL-8),layout)
    need(slots==schedule()[1] and Counter(slots.values())=={0:3,2:50,5:1,6:128,7:3,17:13,18:1,19:1,30:3} and
         [k for k,v in slots.items() if v==30]==[9440,9888,14360],'nonce layout')
    need([(r[4],r[5],r[6],r[7]) for r in rows]==[(6,16,7,745553),(4,12,10,133114),(4,8,13,24534)],
         'Rust fold geometry and agreements')
    # The size is (leaf - bottom width)*u_H + sum((2*b_{d+1}-b_d)*u_d) + 2*b_1.
    # All coefficients positive. Equally spaced positions attain every maximum.
    maxima=[]
    for i,(h,q) in enumerate(zip(HEIGHT,ROWS)):
        w=WIDTH[i]
        need(SENT[i]>w[h] and all(2*w[d+1]>w[d] for d in range(1,h)), 'monotone size')
        for n in range(1,q+1):
            maximum=SENT[i]*n+sum((2*min(1<<(d-1),n)-min(1<<d,n))*w[d] for d in range(1,h+1))
            need(cost(i,[(j<<h)//n for j in range(n)]+[0]*(q-n))==maximum,'exact maximum')
        maxima.append(maximum)
    need(maxima==[24206,15614,11640] and sum(maxima)+FRONT==MAX<FRAME_LIMIT<73224, 'wire cap')
    codec=(lean/'CompactBVerify.lean').read_text()
    need(int(one(r'^def payloadBytes : Nat := (\d+)$',codec))==FRAME_LIMIT-FRONT,'Lean maximum')
    for key,n in dict(PB_L0_WORDS=43,PB_CLAIMS=7,PB_WIRE_DIET_FRONT=FRONT,
                      PB_COMPACT_PAYLOAD=FRAME_LIMIT-FRONT,PB_J0_BATCH_GRIND=13,TY_X=20,TY_Y=21).items():
        need(int(one(r'^pub const '+key+r': (?:usize|u32) = ([\d_]+);$',params))==n,key)
    need([r[-1] for r in rows]==[24,20,21] and [64-(t.bit_length()-1) for t in QUERY]==[24,20,21],
         'query grind widths')
    for expression in ('const B_XY9: bool = true;', 'const PB_J0: usize = PB_CLAIMS;',
                       'const WIRE21_DELTA: (usize, usize) = (40 + 64 + 16, 3);',
                       'const PB_COMPACT_FRONT: usize = 14488 - WIRE21_DELTA.0;',
                       'const PB_COMPACT_SHORT_FRONT: usize = PB_WIRE_DIET_FRONT;',
                       'const PB_COMPACT_LEN: usize = PB_COMPACT_SHORT_FRONT + PB_COMPACT_PAYLOAD;',
                       'qs: 1_961 - WIRE21_DELTA.1,','pi_len: 83784 - WIRE21_DELTA.0,'):
        need(expression in params,expression)
    need(LOGICAL==14488-(40+64+16) and LOGICAL+32400+21120+15776==83664,'expanded envelope')
    shape=(lean/'Lvm6FormatP17B.lean').read_text()
    for expression in ('spCaller := rep 13 [.G 1] ++ [.G 4, .D 8]', 'spLink := rep 18 [.G 1]',
                       'rep 21 (rnd 2 2) ++ [.E 16]', 'rep 9 (rnd 2 2) ++ [.E 4, .G 3]',
                       'rep 9 (rnd 3 2) ++ [.E 4, .G 3]', 'qS := 1958','J₀ := 7','piLen := 83664'):
        need(expression in shape,expression)
    need('#[(9448, 32400), (42296, 21120), (67888, 15776)]' in codec,'Lean opening regions')
    need('match tree { 1 => (15100, 8), 2 => (11248, 8), _ => (usize::MAX, 1) }' in (fs/'transcript.rs').read_text(),
         'graded stopping policy')
    layout_controls(layout,slots)
    print('PR488 Lean tree, claim, Q, FS, 14 fold witnesses, 34 truncated depths and threshold controls passed.')
    print(f'Encoder maximum {FRONT} + {maxima} = {MAX} bytes. Frame limit {FRAME_LIMIT}, signed overhead {OVERHEAD}.')
    print(f'Query PoW means {[round(U/t) for t in QUERY]}.')
    print('Checked all 1,242 packed nonce bits, six padding bits and the 1,958-query schedule.')
    return layout,basis

def unpack(pi,layout):
    need(LOGICAL <= len(pi) <= MAX,'terminal length')
    need(pi[0]==0x53 and pi[7]==3 and pi[FRONT-1] < 4,'wire tags or pad bits')
    bits=le(pi[12696:FRONT]) | (le(pi[1:7])<<1194)
    data=8
    words=bytearray()
    nonce={}
    consumed=0
    for tag,arg in layout:
        if tag==0:
            words.extend(pi[data:data+8*arg])
            data+=8*arg
        elif tag==1:
            for _ in range(arg):
                # The top L0 coefficient is zero because no stack slot 63 exists.
                if len(words) not in (9352,9360):
                    nonce[len(words)]=0
                words.extend(bytes(8))
        elif tag==2:
            # Typed round 0 sends c2=c1. Copy from the two earlier kept words.
            need((len(words),arg) in ((6872,714),(6880,715)), 'typed round copy')
            words.extend(pi[8+8*arg:16+8*arg])
        elif tag==3:
            nonce[len(words)]=arg
            words.extend(u64(bits%2**arg))
            bits>>=arg
            consumed+=arg
        else:
            need(tag==4,'unknown short front tag')
            words.extend(u64(arg))
    need(data==12696 and consumed==1242 and not bits and len(words)==LOGICAL,'wire reconstruction')
    need(words[:24]==b'Slvm6\0\0\x03'+u64(1)+u64(131072),'terminal magic or block count')
    return bytes(words),nonce

def layout_controls(layout,slots):
    # Exercise every bit, including the main/header boundary, without a signed proof.
    # The expected logical word is located independently by the schedule.
    target=[]
    for off,bits in slots.items():
        target.extend((off,j) for j in range(bits))
    need(len(target)==1242 and 12696+ceil(1194,8)==FRONT,'packed bit count')
    frame=bytearray(LOGICAL)
    frame[0]=0x53
    frame[7]=3
    zero,_=unpack(frame,layout)
    # Inject distinct words at every data position to test the two copies and
    # the omitted highest coefficient independently from the nonce bit checks.
    data=frame.copy()
    data[8:12696]=b''.join(u64(i+1) for i in range(1586))
    dense,_=unpack(data,layout)
    need(dense[6856:6888]==(u64(715)+u64(716))*2,'typed zerocheck')
    need(dense[9352:9368]==bytes(16) and dense[9344:9352]!=bytes(8)
         and dense[9368:9376]!=bytes(8),'top coefficient')
    for i,(off,j) in enumerate(target):
        k=(12696*8+i) if i<1194 else (8+i-1194)
        frame[k//8]=1<<(k%8)
        words,_=unpack(frame,layout)
        frame[k//8]=0
        want=bytearray(zero)
        want[off+j//8]=1<<(j%8)
        need(words==want,'nonce bit mapping')
    for j in range(2,8):
        frame[FRONT-1]=1<<j
        try:
            unpack(frame,layout)
        except ValueError as exc:
            need(str(exc)=='wire tags or pad bits','unexpected pad rejection')
        else:
            raise ValueError('nonzero padding accepted')

def encode(x,basis):
    v=0
    for i in range(32):
        if x>>i & 1:
            v ^= basis[i]
    return v

def kmul(a,b):
    c=0
    while b:
        c ^= a << ((b&-b).bit_length()-1)
        b &= b-1
    while c>=U:
        c ^= (U|27) << (c.bit_length()-65)
    return c

def emul(a,b):
    ar,ai=a%U,a>>64
    br,bi=b%U,b>>64
    r=kmul(ar,br)^kmul(ai,bi)
    s=kmul(ar,bi)^kmul(ai,br)^kmul(2,kmul(ai,bi))
    return r | (s<<64)

def recover_last(row,p,basis,front,rounds):
    # Evaluate the 260 coefficients in the novel polynomial basis.
    x=encode(p,basis)
    cs=[le(front[i:i+16]) for i in range(10200,14360,16)]
    norm=(1,0x5d57376e5f9a7d08,0x5de204c693f45760,0xee05d455856c58a6,
          0x42ce19e1636efc4a,0x11b3831d0c9aed88,0xaf271db45482960b,0x55fcb900a94fe5a9)
    inv=(1,0x07580a2c50a25052,0x5eac2bf32a6ea8e0,0xa9d44ed1d10b7866,0xf7aefc57c539606c,
         0xad765a18545d7390,0xf437d2cbb76142e1,0xaf48f66b9bfcc71a,0xb3180035ec2fd383)
    v=x
    for j,s in enumerate(inv):
        w=kmul(v,s)
        if len(cs)%2:
            cs.append(0)
        cs=[cs[k]^emul(cs[k+1],w) for k in range(0,len(cs),2)]
        if j<8:
            v=kmul(v,v^norm[j])
    vals=[le(row[k:k+16]) for k in range(0,240,16)]+[0]
    for a,b in rounds:
        c=a^emul(b,x)
        vals=[emul(c,vals[k])^vals[k+1] for k in range(0,len(vals),2)]
    need(len(vals)==len(cs)==1,'L2 recovery dimensions')
    return (cs[0]^vals[0]).to_bytes(16,'little')

def check_tree(i,front,basis,trace,start,pi,offset):
    h,q=HEIGHT[i],ROWS[i]
    draws=ceil(q,128//h)
    # The first two levels also draw the challenge for the next linear combination.
    ground=start-draws-(i<2)
    need(len(trace[ground][0])==(72,72,40)[i] and
         all(len(trace[k][0])==32 for k in range(ground+1,start)), 'position draws')
    positions=[(le(a[:16])>>(h*j))%(1<<h) for _,a in trace[ground:ground+draws] for j in range(128//h)][:q]
    rounds=[]
    if i==2:
        for k in range(ground-9,ground-1,2):
            need(len(trace[k][0]) in (104,120) and len(trace[k+1][0])==32,'last fold draws')
            rounds.append((le(trace[k][1][:16]),le(trace[k+1][1][:16])))
    cursor=offset
    idx=start
    def opening(body,depth,p):
        nonlocal idx
        code=(32,28,26,25,24).index(WIDTH[i][depth])
        tag=(0xe0 if depth==h else 0xf0)+code
        query=body+bytes([tag])+((i<<29)+(1<<depth)+p).to_bytes(4,'little')
        need(idx<len(trace) and query==trace[idx][0],f'opening {i} depth {depth}, trace item {idx}')
        idx+=1
        return trace[idx-1][1]
    rows={}
    known={}
    for p in positions:
        if p not in rows:
            row=pi[cursor:cursor+SENT[i]]
            need(len(row)==SENT[i],'truncated row')
            cursor+=SENT[i]
            if i==0:
                row=u64(encode(le(row[:4]),basis))+row[4:]
            elif i==2:
                row+=recover_last(row,p,basis,front,rounds)
            rows[p]=row
        known[p]=opening(bytes(PREFIX[i])+rows[p],h,p)
    for d in range(h,0,-1):
        width=WIDTH[i][d]
        def trim(b):
            return b[:24]+bytes(32-width)+b[24+32-width:]
        nodes={p:trim(a) for p,a in known.items()}
        known={}
        for p0 in positions:
            p=p0>>(h-d)
            if p^1 not in nodes:
                sibling=pi[cursor:cursor+width]
                need(len(sibling)==width,'truncated sibling')
                cursor+=width
                nodes[p^1]=sibling[:24]+bytes(32-width)+sibling[24:]
            known[p>>1]=opening(nodes[p&~1]+nodes[p|1],d-1,p>>1)
    co=(1512,9368,9816)[i]
    need(known=={0:front[co:co+32]},'commitment root')
    need(cursor-offset==cost(i,positions) and idx-start==ROWS[i]*(h+1),'tree dimensions')
    return idx,cursor

def verify_wire(s,layout,basis,vk,c):
    from rfh.digest import leaf_stmt,node_stmt
    pi,trace=s.pi,s.trace
    frames,slots=schedule()
    need(len(trace)==len(frames)==1958 and s.idx < 65536,'transcript shape')
    need(Counter(len(q) for q,_ in trace)==LENGTHS,'query lengths')
    need(all(len(q)==n for (q,_),(n,_,_) in zip(trace,frames,strict=True)),'query order')
    front,nonce=unpack(pi,layout)
    need(front[88:120]==vk and node_stmt(front[56:88],leaf_stmt(front[24:56],131072))==c,'public statement or key')
    need(trace[0][0]==b'lvm6/1\0' and trace[1][0]==trace[0][1]+front[:824],'seed binding')
    need(nonce==slots,'wire nonce offsets')
    answers={}
    for q,a in trace:
        need(answers.setdefault(q,a)==a,'inconsistent repeated query')
    st=trace[1][1]
    current=824
    idx=2
    cursor=FRONT
    sizes=[]
    while idx<len(trace):
        q,a=trace[idx]
        tree=len(sizes)
        if tree<3 and len(q)==PREFIX[tree]+LEAF[tree]+5:
            need(frames[idx][2]==tree and current==(9448,9896,LOGICAL)[tree],'opening frame boundary')
            idx,end=check_tree(tree,front,basis,trace,idx,pi,cursor)
            sizes.append(end-cursor)
            cursor=end
            continue
        need(32<=len(q)<=4192 and len(q)%8==0 and q[:32]==st,'chain linkage')
        end=current+len(q)-32
        need(end<=len(front) and q[32:]==front[current:end],'absorbed message')
        need(frames[idx][2] is None and ((end>current and end-8 in nonce)==(frames[idx][1] is not None)),
             "nonce group or opening order")
        for k in range(current,end,8):
            if k in nonce:
                width=nonce.pop(k)
                need(k+8==end,'nonce placement')
                threshold=proof_threshold(k,width,tree)
                need(threshold==frames[idx][1] and le(a[16:24])<threshold,'proof of work')
        current,st,idx=end,a,idx+1
    need(len(sizes)==3 and not nonce and current==LOGICAL and cursor==len(pi),'exact consumption')
    return sizes

def trace_digest(s):
    from rfh.keccak import keccak256
    return keccak256(b'T'+b''.join(u64(len(q))+q+a for q,a in s.trace))

def signed_root(s,digest):
    # Contract/Signature.lean, base-4 WOTS with 5 checksum digits.
    from rfh.keccak import keccak256
    digits=[(le(digest)>>(2*i))&3 for i in range(128)]
    checksum=sum(3-x for x in digits)
    digits.extend((checksum>>(2*i))&3 for i in range(5))
    ends=bytearray()
    for i,(z,d) in enumerate(zip(s.ots,digits,strict=True)):
        for step in range(d,3):
            z=keccak256(b'W'+u64(s.idx)+bytes([i,step])+z)
        ends.extend(z)
    root=keccak256(b'K'+u64(s.idx)+ends)
    for d,z in enumerate(s.path):
        root=keccak256(b'M'+(z+root if s.idx>>d&1 else root+z))
    return root

def parse_signed(data):
    from rfh import signed
    need(len(data)<=64<<20,'file cap')
    s=signed.parse(data)
    need(s is not None and s.encode()==data,'signed framing')
    need(len(s.pi)<=1<<20 and len(s.trace)<=16384 and s.idx<65536 and
         all(len(q)<=1<<20 for q,_ in s.trace),'signed bounds')
    return s

def check_test_oracle(s):
    from rfh.keccak import keyed
    # Only for the published full6.rs development oracle.
    need(all(keyed(bytes([0x5a])*32,q)==a for q,a in s.trace),'development oracle answers')

def check_children(directory,s,vk,c):
    from rfh.digest import leaf_stmt,node_stmt
    leaves=[]
    for name in ('leaf','leaf2'):
        child=parse_signed((directory/name/'full6.signed').read_bytes())
        need(len(child.pi)==284936 and len(child.trace)==3340 and signed_root(child,trace_digest(child))==vk,'child signature')
        check_test_oracle(child)
        hdr=child.trace[1][0][32:]
        need(child.trace[0][0]==b'lvm6/1\0' and child.trace[1][0][:32]==child.trace[0][1] and
             hdr==child.pi[:824] and hdr[:8]==b'Slvm6\0\0\x01','child seed binding')
        need(hdr[8:24]==bytes(8)+u64(131072) and hdr[88:120]==vk and hdr[56:88]==bytes(32),'child header')
        leaves.append(leaf_stmt(hdr[24:56],131072))
    need(leaves[0]==s.pi[40:72] and leaves[1]==leaf_stmt(s.pi[8:40],131072) and
         node_stmt(*leaves)==c,'recursive statement links')
    print('Both child signatures, development oracle answers and statement links passed.')

def check_fixture(path,layout,basis,vk,c,full6=False,children=False):
    from rfh import signed
    data=path.read_bytes()
    s=parse_signed(data)
    need(len(data)==len(s.pi)+OVERHEAD<=1<<20,'signed length')
    sizes=verify_wire(s,layout,basis,vk,c)
    digest=trace_digest(s)
    need(signed_root(s,digest)==vk,'trace signature')
    if full6:
        check_test_oracle(s)
        print('All terminal development oracle answers passed.')
    if children:
        need(full6 and path.parent.name=='node','children requires full6 fixture directory')
        check_children(path.parent.parent,s,vk,c)
    print(f'{path.name}: {len(data)} B signed, {len(s.pi)} B proof = {FRONT} + {sizes}, {len(s.trace)} queries, idx {s.idx}.')
    print(f'Query nonces {[le(unpack(s.pi,layout)[0][k:k+8]) for k in (9440,9888,14360)]}.')
    def flip(b,k,mask=1):
        return b[:k]+bytes([b[k]^mask])+b[k+1:]
    for invalid in [data[:-1],data+b'\0',u64(1<<30)+data[8:]]:
        need(signed.parse(invalid) is None,'harness accepted malformed frame')
    cases=3
    def reject(s2,k=vk,d=c,reason=None):
        nonlocal cases
        try:
            verify_wire(s2,layout,basis,k,d)
        except ValueError as exc:
            need(reason is None or str(exc)==reason,'unexpected mutation rejection')
            cases+=1
        else:
            raise RuntimeError('unexpectedly accepted mutation '+str(cases))
    reject(s,flip(vk,0))
    reject(s,d=flip(c,0))
    from dataclasses import replace
    for k in [0,7,8,40,72,12696,FRONT,FRONT+340,FRONT+sum(sizes[:2]),len(s.pi)-1]:
        reject(replace(s,pi=flip(s.pi,k)))
    for mutated in [flip(s.pi,FRONT-1,4),s.pi[:-1],s.pi+b'\0',s.pi.ljust(MAX+1,b'\0')]:
        reject(replace(s,pi=mutated))
    for size in (349,365,69):
        j=next(j for j,(q,a) in enumerate(s.trace) if len(q)==size)
        q,a=s.trace[j]
        for qa in [(flip(q,len(q)-5),a),(flip(q,len(q)-1),a),(q,flip(a,0))]:
            tr=s.trace.copy()
            tr[j]=qa
            reject(replace(s,trace=tr))
    for i in (1,2):
        j=next(j for j,(q,_) in enumerate(s.trace) if len(q)==365 and le(q[-4:])>>29==i)
        q,a=s.trace[j]
        for k in (0,103):
            tr=s.trace.copy()
            tr[j]=flip(q,k),a
            reject(replace(s,trace=tr))
    # Mutate the PoW lane exactly to the forbidden threshold, for every distinct
    # positive-grind threshold. Fail here, before downstream chain linkage.
    changed=set()
    frames,_=schedule()
    for j,(_,t,_) in enumerate(frames):
        if t is None or t==U or t in changed:
            continue
        q,a=s.trace[j]
        tr=s.trace.copy()
        tr[j]=(q,a[:16]+u64(t)+a[24:])
        reject(replace(s,trace=tr),reason='proof of work')
        changed.add(t)
    need(changed==set(QUERY+FOLD+(BATCH,U//2,U//4,U//8,U//16)),'threshold controls')
    for k in [len(data)-1,len(data)-4768]:
        need(signed_root(parse_signed(flip(data,k)),digest)!=vk,'signature mutation')
        cases+=1
    print(f'All {cases} malformed envelope, proof, binding and position/width/answer/signature mutations rejected.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('entry',type=Path,nargs='?',default=Path(__file__).resolve().parents[1])
    p.add_argument('--signed',type=Path)
    p.add_argument('--harness',type=Path)
    p.add_argument('--full6',action='store_true',help='Use public diagnostic oracle and adjacent node/meta.txt')
    p.add_argument('--children',action='store_true',help='Also validate both full6 child signatures and statement links')
    p.add_argument('--vk')
    p.add_argument('--statement')
    args=p.parse_args()
    layout,basis=audit_entry(args.entry.resolve())
    need(args.signed or not any([args.children,args.full6,args.vk,args.statement]),'expected --signed')
    if args.signed:
        if args.full6 and not (args.vk and args.statement):
            meta=args.signed.with_name('meta.txt').read_text()
            args.vk=args.vk or one(r'^vk ([0-9a-f]{64})$',meta)
            args.statement=args.statement or one(r'^c ([0-9a-f]{64})$',meta)
        need(args.harness and args.vk and args.statement,'fixture requires trusted --harness, --vk and --statement')
        sys.path.insert(0,str(args.harness.resolve()))
        vk,c=bytes.fromhex(args.vk),bytes.fromhex(args.statement)
        need(len(vk)==len(c)==32,'expected 32-byte vk and statement')
        check_fixture(args.signed,layout,basis,vk,c,args.full6,args.children)

if __name__=='__main__':
    main()
