"""Audit the AVX-512 Keccak assembly using Python 3.11+.

Run python3 -IB tools/keccak_schedule.py --self-test from the entry.
Pass --base original.s --output generated.s to regenerate from the unscheduled source.
Undo the final instruction permutation and optimized column and row formulas, then undo PR 326's permutation.
All reconstructed kernels must match their SHA-256 digests. Independent lane
expressions validate theta and rho. Truth tables validate chi over every row.
"""
import argparse
import hashlib
from pathlib import Path
import re

PIN = "71f75ea03110a752bee764fd889c2811552a340188b1c59b0c70a6c18b8e5d3a"
KERNEL = Path(__file__).resolve().parents[1]/"prover/crates/keccak256/src/keccak_avx512.s"
# Schedule b4mo. Each integer names a source instruction in one round.
# Repeat the same permutation in all 22 straight-line inner rounds.
ORDER = (
    0, 6, 12, 3, 9, 1, 7, 13, 4, 10, 2,
    8, 14, 5, 11, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 50, 24, 59, 25, 62, 26, 68, 27, 28,
    29, 30, 52, 31, 56, 32, 64, 33, 65, 34, 35,
    36, 37, 51, 38, 55, 39, 63, 40, 69, 41, 42,
    43, 44, 53, 45, 57, 46, 60, 47, 66, 48, 49,
    54, 58, 74, 75, 76, 77, 78, 79, 80, 61, 81,
    82, 83, 84, 85, 86, 87, 67, 88, 89, 90, 91,
    92, 93, 94, 70, 95, 71, 96, 97, 72, 98, 99,
    73, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
)


def access(line):
    op = line.split()[0]
    regs = re.findall(rb"%zmm[0-9]+",line)
    if op not in (b"vpxorq",b"vprolq",b"vmovdqa64",b"vpternlogq"):
        raise ValueError("unexpected instruction")
    # The only other input is the read-only iota constant at a fixed
    # RIP-relative address. VPTERNLOGQ also reads its old destination.
    return (regs if op == b"vpternlogq" else regs[:-1]),regs[-1]


def schedule(data, reverse):
    if sorted(ORDER) != list(range(110)):
        raise ValueError("not a permutation of one full round")
    lines = data.splitlines(keepends=True)
    positions = [ORDER.index(i) for i in range(110)]
    undo = positions if reverse else ORDER
    for r in range(1,23):
        start = 147+111*(r-1)
        if lines[start-1] != f"# Round {r}\n".encode():
            raise ValueError("round boundary mismatch")
        chunk = lines[start:start+110]
        changed = [chunk[i] for i in undo]
        original = changed if reverse else chunk
        # Enumerate every hazard in the original instruction order.
        operands = list(map(access,original))
        for j,(reads,dst) in enumerate(operands):
            for i in range(j):
                earlier,old = operands[i]
                if (old in reads or dst in earlier or dst == old) and positions[i] >= positions[j]:
                    raise ValueError(f"round {r} dependency reversed at {i}, {j}")
        lines[start:start+110] = changed
    result = b"".join(lines)
    if hashlib.sha256(result if reverse else data).hexdigest() != PIN:
        raise ValueError("original kernel hash mismatch")
    return result


# Columns in scheduled order, row group width, cyclic start, rotation placement.
SELECTION = (31, 1, 0, 2)
BASE='22d4014438309c422a2407a4334a21123e5616b0f925774fa7f22c5e1320ee56'
REG=r'%zmm(\d+)'
def require(x,msg):
    if not x:raise ValueError(msg)
def split(text,n):
    rounds=[]
    chunks=text.split('# Round ',23)
    chunks[0]+='# Round '+chunks.pop(1)
    require(len(chunks)==23,'round count')
    for i,s in enumerate(chunks[1:],1):
        header,body=s.split('\n',1)
        require(header==str(i),'round number')
        lines=body.splitlines(True)
        require(len(lines)==n if i<22 else len(lines)>n,'round length')
        rounds.append(lines[:n])
    return chunks[0],rounds,''.join(lines[n:])

def join(pre,rounds,post):
    return pre+''.join('# Round '+str(i)+'\n'+''.join(p) for i,p in enumerate(rounds,1))+post

def fuse(program,mask,undo=False):
    out=[]
    group=-1
    pending=None
    todo=0
    for line in program:
        if re.fullmatch(r'\tvprolq\t\$1, %zmm2[5-9], %zmm30\n',line):
            require(todo==0,'unfinished theta column')
            group+=1; pending=None; insertion=len(out)+1
            todo=5 if (mask>>group)&1 else 0
        elif todo:
            if undo:
                m=re.fullmatch(r'\tvpternlogq\t\$0x96, %zmm30, (%zmm2[5-9]), (%zmm\d+)\n',line)
                if m:
                    src,dst=m.groups()
                    if pending is None:
                        out.insert(insertion,f'\tvpxorq\t{src}, %zmm30, %zmm30\n');pending=src
                    require(src==pending,'inconsistent parity')
                    line=f'\tvpxorq\t%zmm30, {dst}, {dst}\n'
                    todo-=1
            else:
                m=re.fullmatch(r'\tvpxorq\t(%zmm2[5-9]), %zmm30, %zmm30\n',line)
                if m:
                    require(pending is None,'duplicate parity')
                    pending=m[1];continue
                m=re.fullmatch(r'\tvpxorq\t%zmm30, (%zmm\d+), \1\n',line)
                if m:
                    require(pending is not None,'absent parity')
                    line=f'\tvpternlogq\t$0x96, %zmm30, {pending}, {m[1]}\n'
                    todo-=1
        out.append(line)
    require(group==4 and not todo,'theta coverage')
    return out
def transform(data,mask,undo=False):
    require(0<=mask<32,'bad selector')
    pre,rounds,post=split(data,110-mask.bit_count() if undo else 110)
    kernel=join(pre,[fuse(r,mask,undo) for r in rounds],post)
    require(hashlib.sha256((kernel if undo else data).encode()).hexdigest()==BASE,'baseline hash')
    return kernel

def symbolic(lines):
    # Canonical expressions over independent input lanes. Rotation distributes
    # through XOR and XOR is symmetric difference. Retain Chi as an uninterpreted
    # ternary constructor. Scratch registers may not be read before a write.
    state={i:frozenset({(i,0)}) for i in range(25)}
    for line in lines:
        op,operands=line.strip().split(None,1)
        regs=[int(x) for x in re.findall(REG,operands)]
        dst=regs[-1]
        require(dst<32,'register out of range')
        if op=='vmovdqa64':
            v=state[regs[0]]
        elif op=='vprolq':
            shift=int(operands.split(',')[0][1:])
            v=frozenset((x,(d+shift)%64) for x,d in state[regs[0]])
        elif op=='vpxorq':
            left=state[regs[0]] if len(regs)==3 else frozenset({(operands.split(',')[0],0)})
            v=left^state[regs[-2]]
        elif op=='vpternlogq':
            c,b,a=(state[r] for r in regs)
            code=int(operands.split(',')[0][1:],16)
            if code==0x96:v=a^b^c
            else:
                require(code==0xd2,'unrecognized operation')
                v=frozenset({((code,a,b,c),0)})
        else:raise ValueError('unexpected instruction '+op)
        state[dst]=v
    return [state[i] for i in range(25)]
def parts(lines):
    start=next(i for i,line in enumerate(lines) if '$0xd2,' in line)
    while start and not lines[start-1].startswith('\tvpxorq\t%zmm30,') and not lines[start-1].startswith('\tvpternlogq\t$0x96, %zmm30,'):
        start-=1
    require(start>0 and '.Lrf_keccak_rc+' in lines[-1],'chi boundary')
    return lines[:start],lines[start:-1],lines[-1]

def groups(original):
    order=[int(re.findall(REG,line)[-1]) for line in original if '$0xd2,' in line]
    require(sorted(order)==list(range(25)),'partition')
    return [order[i:i+5] for i in range(0,25,5)]

def steps(row,tmp):
    a,b,c,d,e=row
    def chi(x,y,z):
        return f'\tvpternlogq\t$0xd2, %zmm{z}, %zmm{y}, %zmm{x}\n'
    return [f'\tvmovdqa64\t%zmm{a}, %zmm{tmp}\n',
            chi(a,b,c),chi(c,d,e),chi(e,a,b),chi(b,c,d),chi(d,e,tmp)]

def rewrite(lines,width,offset,placement):
    if width==0:return lines
    p,t,i=parts(lines)
    rows=groups(t)
    rotations=[l for l in t if l.startswith('\tvprolq')]
    pending={int(re.findall(REG,l)[0]):l for l in rotations}
    block=[]
    for k in range(0,5,width):
        bundle=[]
        for pos,row in enumerate(rows[k:k+width]):
            rotated=row[offset:]+row[:offset]
            bundle.append(steps(rotated,25+pos))
        for instructions in zip(*bundle):
            block.extend(instructions)
    if placement==0:body=rotations+block
    elif placement==1:
        body=[]
        for line in block:
            for r in map(int,re.findall(REG,line)):
                if r in pending:body.append(pending.pop(r))
            body.append(line)
        require(not pending,'missing rho')
    else:
        body=[]
        # Honor first use even if a requested issue slot comes later.
        for j,line in enumerate(block):
            if j%3==0 and pending:body.append(pending.pop(next(iter(pending))))
            for r in map(int,re.findall(REG,line)):
                if r in pending:body.append(pending.pop(r))
            body.append(line)
        require(not pending,'missing rho')
    return p+body+[i]

def normalize(lines):
    # Validate every delayed rotation commutes with the register operations
    # preceding it, then hoist it for symbolic comparison.
    pre,tail,iota=parts(lines)
    active=set()
    rotations=[]
    chi=[]
    for line in tail:
        regs=list(map(int,re.findall(REG,line)))
        if line.startswith('\tvprolq'):
            require(len(regs)==2 and regs[0]==regs[1] and regs[0] not in active,'late rotation')
            rotations.append(line)
        else:
            active.update(regs)
            chi.append(line)
    return symbolic(pre+rotations),chi,iota

def truth(ops,rows):
    # Track the originating 5-lane row independently for every operand.
    # Values are all 32 possible one-bit row assignments in parallel.
    values=[sum(((j>>i)&1)<<j for j in range(32)) for i in range(5)]
    st={reg:(row_id,values[i]) for row_id,row in enumerate(rows) for i,reg in enumerate(row)}
    for line in ops:
        regs=list(map(int,re.findall(REG,line)))
        if re.fullmatch(r'\tvmovdqa64\t%zmm\d+, %zmm\d+\n',line):
            src,dst=regs
            require(25<=dst<32 and src in st,'copy')
            st[dst]=st[src]
        else:
            require(re.fullmatch(r'\tvpternlogq\t\$0xd2, %zmm\d+, %zmm\d+, %zmm\d+\n',line),'bad chi')
            c,b,a=regs
            require(a<25 and all(k in st for k in regs),'chi input')
            require(st[a][0]==st[b][0]==st[c][0],'row mixing')
            st[a]=(st[a][0],st[a][1]^((~st[b][1])&st[c][1]))
    expected={reg:(j,values[i]^((~values[(i+1)%5])&values[(i+2)%5])) for j,row in enumerate(rows) for i,reg in enumerate(row)}
    require(all(st[i]==expected[i] for i in range(25)),'chi truth table')

def verify(base,result,mask,width):
    a,x,b=split(base,110)
    c,y,d=split(result,110-mask.bit_count()-(5 if width else 0))
    require((a,b)==(c,d),'boundary code')
    for old,new in zip(x,y):
        p1,o,rc1=normalize(old)
        p2,n,rc2=normalize(new)
        require(p1==p2 and rc1==rc2,'theta, rho or round constant')
        rows=groups(o)
        truth(o,rows); truth(n,rows)
    return '.text\n'+''.join(''.join(r) for r in y)

def candidate(base,mask,width,offset,placement):
    p,rr,b=split(transform(base,mask),110-mask.bit_count())
    output=join(p,[rewrite(r,width,offset,placement) for r in rr],b)
    return output, verify(base,output,mask,width)

def row_maps():
    # Apply pi once for round zero and once for each common round.
    # Output (x,y) takes the register at old ((x+3*y)%5,x).
    p=list(range(25))
    for rnd in range(23):
        p=[p[(x+3*y)%5+5*x] for y in range(5) for x in range(5)]
        if rnd:
            yield [p[5*y:5*y+5] for y in (2,4,3,1,0)]

def restore_tail(lines,rows):
    pre,t,i=parts(lines)
    tail=[]
    for a,b,c,d,e in rows:
        tail.extend([f'\tvmovdqa64\t%zmm{a}, %zmm25\n', f'\tvmovdqa64\t%zmm{b}, %zmm26\n'])
        seq=[a,b,c,d,e,25,26]
        for j in range(5):
            tail.append(f'\tvpternlogq\t$0xd2, %zmm{seq[j+2]}, %zmm{seq[j+1]}, %zmm{seq[j]}\n')
    rho={int(re.search(r'\$(\d+)',l)[1]):l for l in t if l.startswith('\tvprolq')}
    for pos,n in [(0,18),(1,41),(9,36),(17,3),(25,44),(27,43),(30,21),(33,14)]:
        tail.insert(pos,rho[n])
    return pre+tail+[i]

def reconstruct(candidate,mask,width):
    a,r,b=split(candidate,110-mask.bit_count()-(5 if width else 0))
    base=join(a,[restore_tail(chunk,rows) for chunk,rows in zip(r,row_maps(),strict=True)],b)
    return transform(base,mask,True)

def check_exits(kernel):
    # The common rounds may use zmm25..31 only as scratch. For each last
    # round variant every high register must be initialized before a read.
    for tail in ['full_round','digest_row','pow_result']:
        body=kernel.split('.Lrf_keccak_'+tail+':\n')[1].split('\n.Lrf_',1)[0]
        defined=set(range(25))
        for line in body.splitlines():
            regs=list(map(int,re.findall(REG,line)))
            if not regs:continue
            dst=re.search(r', %zmm(\d+)$',line)
            reads=regs if not dst or 'vpternlogq' in line else regs[:-1]
            require(all(i in defined for i in reads),'uninitialized '+tail+' scratch input')
            if dst:defined.add(int(dst[1]))


# The same pure instruction permutation is used in each 100-operation round.
# Check the exact lane functions before and after this rearrangement. The XOR
# model treats each chi as an uninterpreted constructor with ordered inputs.
PERM = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 20, 22, 18,
    19, 24, 17, 21, 26, 27, 25, 28, 30, 23,
    77, 29, 31, 32, 35, 33, 34, 39, 40, 36,
    37, 41, 38, 49, 47, 85, 43, 45, 42, 50,
    51, 44, 60, 59, 46, 55, 57, 48, 53, 81,
    62, 63, 52, 61, 64, 66, 54, 67, 68, 56,
    70, 71, 58, 65, 72, 74, 89, 75, 76, 69,
    78, 79, 73, 80, 82, 83, 84, 86, 87, 88,
    90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
)
def rearrange(text, inverse=False):
    require(sorted(PERM) == list(range(100)), 'round permutation')
    head, rounds, tail = split(text, 100)
    indices = [PERM.index(i) for i in range(100)] if inverse else PERM
    output = []
    for before in rounds:
        after = [before[i] for i in indices]
        require(symbolic(before) == symbolic(after), 'changed lane expression')
        output.append(after)
    baseline = join(head, output, tail) if inverse else text
    require(hashlib.sha256(baseline.encode()).hexdigest() ==
            '3b846a5dbd28fc5dd0be79f16d5c900f7df48f558ce6235a6318b80e2c385ea8',
            'common round reference digest')
    return join(head, output, tail)


# Extend the one-copy row to the entry and exits following PR 368.
# The projected exits also have dead words. Form each column parity in
# one of those words instead of making a fresh copy first.
def edges(text, inverse=False):
    line = text.splitlines(keepends=True)
    def begin(label):
        return line.index(label + (':\n' if label.startswith('.') else '\n')) + 1

    i = begin('# Round 0')
    j = begin('.Lrf_keccak_r0_chi') - 1
    before = line[i:j]
    def swap(data):
        return [re.sub(r'\$0x96, (%zmm2[5-9]), %zmm30,',r'$0x96, %zmm30, \1,',l) if inverse
                else re.sub(r'\$0x96, %zmm30, (%zmm2[5-9]),',r'$0x96, \1, %zmm30,',l) for l in data]
    after = fuse(swap(before),31,True) if inverse else swap(fuse(before,31))
    require(symbolic(before)==symbolic(after),'initial parity differs')
    line[i:j]=after
    for section,rows in (
        ('.Lrf_keccak_r0_chi',[[1,7,13,19,20],[2,8,14,15,21],[4,5,11,17,23],[3,9,10,16,22],[0,6,12,18,24]]),
        ('.Lrf_keccak_full_round',[list(range(k,k+5)) for k in range(0,25,5)]),
        ('.Lrf_keccak_digest_row',[list(range(5))]),
        ('.Lrf_pow_chi',[[0,6,12,18,24],[3,9,10,16,22],[1,7,13,19,20],[4,5,11,17,23],[2,8,14,15,21]])):
        i=begin(section)
        while not line[i].startswith('\tvmovdqa64\t') or '$0xd2,' not in line[i+1+int(not inverse)]:
            i+=1
        old=[]; new=[]
        for row in rows:
            seq=row+[25,26]
            for k in range(2):
                old.append(f'\tvmovdqa64\t%zmm{row[k]}, %zmm{25+k}\n')
            for k in range(5):
                old.append(f'\tvpternlogq\t$0xd2, %zmm{seq[k+2]}, %zmm{seq[k+1]}, %zmm{seq[k]}\n')
            new.extend(steps(row,25))
        # Complete the partial row with independent test rows to reuse truth().
        extra=[list(range(k,k+5)) for k in range(5*len(rows),25,5)]
        for shape in old,new:
            truth(shape+sum((steps(row,25) for row in extra),[]),rows+extra)
        if inverse: old,new=new,old
        require(line[i:i+len(old)]==old,'invalid row in '+section)
        line[i:i+len(old)]=new
    for section,count,live,base in [('digest_row',5,range(5),[7,10,20,5,15]),
                                    ('pow_result',3,[2],[0,10,20,5,15])]:
        i=begin('.Lrf_keccak_'+section)
        j=next(k for k in range(i+15,len(line)) if line[k].startswith(('\tvmovdqa64','\tvpbroadcastq')))
        require(len(set(base))==5 and not set(base).intersection(range(5) if count==5 else [2,3,4]),'aliased input')
        copy=[0,10,20,5,15]
        src=line[i:j]
        mapping={25+k:v for k,v in enumerate(base)}
        if inverse: mapping={v:k for k,v in mapping.items()}
        def rename(s):
            return re.sub(REG,lambda m:'%zmm'+str(mapping.get(int(m[1]),int(m[1]))),s)
        out=[]
        for k in range(5):
            if inverse:
                out.append(f'\tvmovdqa64\t%zmm{copy[k]}, %zmm{25+k}\n')
                x,y=map(rename,src[2*k:2*k+2])
                if copy[k]!=base[k]:x=x.replace('%zmm0,','%zmm7,')
            else:
                x,y=src[3*k+1:3*k+3]
                if copy[k]!=base[k]:x=x.replace('%zmm7,','%zmm0,')
                x,y=rename(x),rename(y)
            out.extend([x,y])
        out.extend(map(rename,src[10 if inverse else 15:]))
        a,b=symbolic(src),symbolic(out)
        require(all(a[k]==b[k] for k in live),'changed projected output')
        line[i:j]=out
    result=''.join(line)
    require(hashlib.sha256((result if inverse else text).encode()).hexdigest() ==
            'b93b79d7a8570340d9ef92777f9033841fe8fd5c43ffc4f74382b48d7ff6cfb0','PR 366 kernel')
    return result


# LLVM 20 Zen 4 schedule trials. Indices are relative to the preceding
# verified program. The same common-round order works for all entry paths.
ISSUE = (
    0, 2, 4, 5, 3, 1, 8, 9, 6, 7,
    10, 13, 11, 12, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 31, 26, 27, 28,
    29, 30, 32, 33, 34, 38, 35, 36, 37, 39,
    40, 41, 42, 43, 44, 45, 47, 46, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63, 64, 65, 66, 67, 68, 70,
    69, 71, 72, 73, 74, 75, 77, 78, 79, 80,
    81, 82, 83, 84, 85, 86, 87, 76, 88, 89,
    90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
)
DIGEST = (
    0, 2, 3, 4, 5, 8, 6, 1, 7, 10, 9, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 21, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30,
)

def issue(data, inverse=False):
    def reorder(lines, order):
        require(sorted(order)==list(range(len(lines))), 'incomplete instruction order')
        pos=[order.index(i) for i in range(len(lines))]
        after=[lines[i] for i in (pos if inverse else order)]
        original=after if inverse else lines
        operands=[access(line.encode()) for line in original]
        for j,(reads,dst) in enumerate(operands):
            for i,(earlier,old) in enumerate(operands[:j]):
                if old in reads or dst in earlier or old==dst:
                    require(pos[i]<pos[j],'edge schedule violates dependency')
        require(symbolic(lines)==symbolic(after),'different scheduled lane')
        return after
    a,rounds,b=split(data,100)
    lines=b.splitlines(True)
    k=lines.index('.Lrf_keccak_digest_row:\n')+1
    lines[k:k+31]=reorder(lines[k:k+31],DIGEST)
    return join(a,[reorder(r,ISSUE) for r in rounds],''.join(lines))

def audit(current):
    mask,width,offset,placement=SELECTION
    prior=reconstruct(rearrange(edges(issue(current,True),True), True),mask,width)
    original=schedule(prior.encode(),True)
    require(schedule(original,False)==prior.encode(),'PR 326 inverse')
    check_exits(current)
    proposed,_=candidate(prior,mask,width,offset,placement)
    require(issue(edges(rearrange(proposed)))==current,'candidate reproduction')
    return original

def mutations(current):
    # Change a column, a Boolean operation, an input register, a rotation
    # and a byte outside the common routine. None may pass verification.
    head,common=current.split('# Round 1\n',1)
    cases=[('vpternlogq\t$0x96, %zmm30','vpternlogq\t$0x96, %zmm31'),
           ('vpternlogq\t$0xd2','vpternlogq\t$0x96'),
           ('vprolq\t$18,','vprolq\t$17,'),
           ('vpxorq\t.Lrf_keccak_rc+8','vpxorq\t.Lrf_keccak_rc+0'),
           ('vptestnmq\t%zmm30, %zmm2','vptestnmq\t%zmm30, %zmm1')]
    for old,new in cases:
        require(old in common,'absent mutation target')
        try:audit(head+'# Round 1\n'+common.replace(old,new,1))
        except (ValueError,IndexError,KeyError):continue
        raise ValueError('accepted a mutation of '+old)
    for tag,old,new in [
        ('# Round 0\n', '0x96, %zmm25, %zmm30', '0x96, %zmm26, %zmm30'),
        ('.Lrf_keccak_digest_row:\n','%zmm0, %zmm16, %zmm7', '%zmm0, %zmm16, %zmm8'),
        ('.Lrf_keccak_pow_result:\n','%zmm7, %zmm16, %zmm0', '%zmm7, %zmm15, %zmm0'),
        ('.Lrf_pow_chi:\n','%zmm12, %zmm6, %zmm0', '%zmm12, %zmm7, %zmm0'),
    ]:
        prefix,region=current.split(tag,1)
        require(old in region,'edge mutation not found')
        try:audit(prefix+tag+region.replace(old,new,1))
        except (ValueError,IndexError,KeyError):continue
        raise ValueError('accepted a mutation at '+tag)
    print('Rejected all nine altered kernels.')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('kernel',type=Path,nargs='?',default=KERNEL)
    ap.add_argument('--base',type=Path)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--self-test',action='store_true')
    args=ap.parse_args()
    if args.output:
        if not args.base:ap.error('--output needs --base')
        original=args.base.read_bytes()
        prior=schedule(original,False).decode('ascii')
        current,_=candidate(prior,*SELECTION)
        current = issue(edges(rearrange(current)))
        require(audit(current)==original,'full inverse')
        args.output.write_bytes(current.encode('ascii'))
    else:
        current=args.kernel.read_bytes().decode('ascii')
        original=audit(current)
        if args.base:require(original==args.base.read_bytes(),'reference mismatch')
    if args.self_test:mutations(current)
    print('Matched all 25 live lanes in 22 rounds including all 32 possible single-bit inputs per chi row.')
    print('Verified PR 326 schedule, three exit paths and original SHA-256',PIN)
    print('Current SHA-256',hashlib.sha256(current.encode('ascii')).hexdigest())

if __name__=='__main__':main()
