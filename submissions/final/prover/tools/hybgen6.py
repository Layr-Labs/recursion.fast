"""hybgen5.py K.S OUT.s: like hybgen4 (same ABI rn_keccak9) but the LAST permutation runs 5 loop iterations, 3 full
rounds and a digest-row-only round 24 (vector and scalar), like the original kernel's mode-1 exit."""
import sys, os, re
ns = {}; sys_argv = sys.argv; sys.argv = ['x', '/dev/null', 'hyb']
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hybgen.py')).read().replace('\nmain()\n', '\n'), ns)
sys.argv = sys_argv
ksrc, out = sys.argv[1], sys.argv[2]
PAD = int(os.environ.get('PAD', '0'), 0)
name = 'rn_keccak9'
idx, RC, ROT = ns['idx'], ns['RC'], ns['ROT']
GD, GB, GT = ns['GD'], ns['GB'], ns['GT']
lines = open(ksrc).read().split('\n')
a = lines.index('# Round 1'); b = lines.index('# Round 5')
rounds = []; cur = []
for l in lines[a:b]:
    if l.startswith('# Round'):
        if cur: rounds.append(cur)
        cur = []; continue
    s = l.strip()
    m = re.match(r'vpxorq\s+\.Lrf_keccak_rc\+(\d+)\(%rip\)\{1to8\}, (%zmm\d+), (%zmm\d+)', s)
    if m: s = f"vpxorq {8*len(rounds)}(%r15){{1to8}}, {m.group(2)}, {m.group(3)}"
    cur.append(s)
rounds.append(cur)
assert len(rounds) == 4

def step(reg):
    new = [None] * 25
    for x in range(5):
        for y in range(5):
            new[idx(y, (2 * x + 3 * y) % 5)] = reg[idx(x, y)]
    return new

def moves(cur, tgt):
    dest = {cur[l]: tgt[l] for l in range(25)}
    ops = []; seen = set()
    for r0 in list(dest):
        if r0 in seen or dest[r0] == r0: seen.add(r0); continue
        cyc = [r0]; r = dest[r0]
        while r != r0: cyc.append(r); r = dest[r]
        seen.update(cyc)
        ops.append(f"vmovdqa64 %zmm{cyc[-1]}, %zmm25")
        for k in range(len(cyc) - 1, 0, -1):
            ops.append(f"vmovdqa64 %zmm{cyc[k-1]}, %zmm{cyc[k]}")
        ops.append(f"vmovdqa64 %zmm25, %zmm{cyc[0]}")
    return ops

def scal_r(r, src, dst):
    s = ns['scalar_round'](0, src, dst)
    i = next(k for k, o in enumerate(s) if o.startswith('movabs')); s[i:i+2] = [f"xor {8*r}(%r15), %r13"]
    return s

def src_x(X):  # the x whose lane (x, X) lands in output row 0 at column X
    return next(x for x in range(5) if (2 * x + 3 * X) % 5 == 0)

def vec_last(reg):
    """digest row only; results in zmm25..29 (lanes 0..4)."""
    ops = []
    C = [25, 26, 27, 28, 29]
    for x in range(5):
        ops.append(f"vmovdqa64 %zmm{reg[idx(x,0)]}, %zmm{C[x]}")
        ops.append(f"vpternlogq $0x96, %zmm{reg[idx(x,2)]}, %zmm{reg[idx(x,1)]}, %zmm{C[x]}")
        ops.append(f"vpternlogq $0x96, %zmm{reg[idx(x,4)]}, %zmm{reg[idx(x,3)]}, %zmm{C[x]}")
    # b[X] = rol(A[x, X] ^ C[x-1] ^ rol(C[x+1], 1), ROT[x][X]) into zmm30 temp then the state register itself
    bl = []
    for X in range(5):
        x = src_x(X)
        r_ = reg[idx(x, X)]
        ops.append(f"vprolq $1, %zmm{C[(x+1)%5]}, %zmm30")
        ops.append(f"vpternlogq $0x96, %zmm30, %zmm{C[(x-1)%5]}, %zmm{r_}")
        if ROT[x][X]:
            ops.append(f"vprolq ${ROT[x][X]}, %zmm{r_}, %zmm{r_}")
        bl.append(r_)
    outs = []
    for X in range(5):
        ops.append(f"vmovdqa64 %zmm{bl[X]}, %zmm{25+X}") if False else None
    # chi into fresh registers zmm25.. (C no longer needed)
    for X in range(5):
        ops.append(f"vmovdqa64 %zmm{bl[X]}, %zmm{25+X}")
        ops.append(f"vpternlogq $0xd2, %zmm{bl[(X+2)%5]}, %zmm{bl[(X+1)%5]}, %zmm{25+X}")
    ops.append(f"vpxorq 24(%r15){{1to8}}, %zmm25, %zmm25")
    return [o for o in ops if o]

def scal_last(src):
    """digest row only, written to (%rcx)[0..4] (rcx loaded by caller... uses %rsi as out ptr)."""
    ops = []
    m = lambda i: f"{src + 8*i}(%rsp)"
    for x in range(5):
        ops.append(f"mov {m(idx(x,0))}, {GB[x]}")
        for y in range(1, 5): ops.append(f"xor {m(idx(x,y))}, {GB[x]}")
    for x in range(5):
        ops.append(f"rorx $63, {GB[(x+1)%5]}, {GD[x]}")
        ops.append(f"xor {GB[(x-1)%5]}, {GD[x]}")
    b = []
    for X in range(5):
        x = src_x(X)
        reg = GB[X]
        ops.append(f"mov {m(idx(x, X))}, {reg}")
        ops.append(f"xor {GD[x]}, {reg}")
        if ROT[x][X]: ops.append(f"rorx ${64 - ROT[x][X]}, {reg}, {reg}")
        b.append(reg)
    for X in range(4):
        ops.append(f"andn {b[(X+2)%5]}, {b[(X+1)%5]}, {GT}")
        ops.append(f"xor {b[X]}, {GT}")
        if X == 0: ops.append(f"xor 24(%r15), {GT}")
        ops.append(f"mov {GT}, {8*X}(%rsi)")
    return ops

I = list(range(25)); M1 = step(I); M5 = M1
for _ in range(4): M5 = step(M5)
M4 = M1
for _ in range(3): M4 = step(M4)
SAVE = ['%rbx', '%rbp', '%r12', '%r13', '%r14', '%r15']
L = ["\t.text", "\t.p2align 6", f"\t.globl {name}", f"\t.hidden {name}", f"\t.type {name}, @function", f"{name}:"]
for r_ in SAVE: L.append(f"\tpush {r_}")
L.append("\tsub $456, %rsp")
L += ["\tmov %rsi, 416(%rsp)", "\tmov %rdx, 424(%rsp)", "\tmov %rcx, 440(%rsp)", "\tlea 200(%rcx), %rax", "\tmov %rax, 432(%rsp)",
      "\tmov %rdi, 448(%rsp)"]
for i in range(25): L += [f"\tmov {8*i}(%rcx), %rax", f"\tmov %rax, {8*i}(%rsp)"]
for i in range(17): L.append(f"\tvmovdqu64 {64*i}(%rdi), %zmm{i}")
L += ["\ttestl %r8d, %r8d", "\tjz .Ln9_full"]
for i in range(17, 25): L.append(f"\tvpxorq %zmm{i}, %zmm{i}, %zmm{i}")
L += ["\tjmp .Ln9_go", ".Ln9_full:"]
for i in range(17, 25): L.append(f"\tvmovdqu64 {64*i}(%rdi), %zmm{i}")
L.append(".Ln9_go:")
L += ["\t" + o for o in moves(I, M1)]
# r14d: loop count = 6 if more blocks follow, else 5 (then the tail)
L += ["\tmovq $0, 448-0+0(%rsp)" if False else "\tmov %rdi, 448(%rsp)", "\tmovq $0, 408(%rsp)", "\tmov $5, %r14d", "\tcmpq $0, 424(%rsp)", "\tjne .Ln9_block", "\tmovq $1, 408(%rsp)", "\tjmp .Ln9_first", "\t.p2align 5", ".Ln9_block:", "\tmov $6, %r14d", ".Ln9_first:", "\tlea .Ln9_rc(%rip), %r15",
      "\t.p2align 6", ".Ln9_loop:"]
for r in range(4):
    L += ["\t" + o for o in ns['interleave'](rounds[r], scal_r(r, 0 if r % 2 == 0 else 208, 208 if r % 2 == 0 else 0))]
L += ["\t" + o for o in moves(M5, M1)]
L += ["\tadd $32, %r15", "\tdec %r14d", "\tjnz .Ln9_loop"]
L += ["\tcmpq $0, 408(%rsp)", "\tjne .Ln9_tail", "\tmov 424(%rsp), %rax", "\ttest %rax, %rax", "\tjz .Ln9_out", "\tdec %rax", "\tmov %rax, 424(%rsp)",
      "\tmov 416(%rsp), %rsi", "\tmov 432(%rsp), %rdi"]
for i in range(17):
    L.append(f"\tvpxorq {64*i}(%rsi), %zmm{M1[i]}, %zmm{M1[i]}")
    L += [f"\tmov {8*i}(%rdi), %rax", f"\txor %rax, {8*i}(%rsp)"]
L += ["\tadd $1088, %rsi", "\tmov %rsi, 416(%rsp)", "\tadd $136, %rdi", "\tmov %rdi, 432(%rsp)", "\tjmp .Ln9_block"]
L.append(".Ln9_out:")
L += ["\tmov 448(%rsp), %rdi", "\tmov 440(%rsp), %rcx"]
for i in range(5): L.append(f"\tvmovdqu64 %zmm{M1[i]}, {64*i}(%rdi)")
for i in range(4): L += [f"\tmov {8*i}(%rsp), %rax", f"\tmov %rax, {8*i}(%rcx)"]
L.append("\tadd $456, %rsp")
for r_ in reversed(SAVE): L.append(f"\tpop {r_}")
L += ["\tvzeroupper", "\tret"]
L.append("\t.p2align 6")
L.append(".Ln9_tail:")
for r in range(3):
    L += ["\t" + o for o in ns['interleave'](rounds[r], scal_r(r, 0 if r % 2 == 0 else 208, 208 if r % 2 == 0 else 0))]
L += ["\tmov 440(%rsp), %rsi"]
L += ["\t" + o for o in ns['interleave'](vec_last(M4), scal_last(208))]
L += ["\tmov 448(%rsp), %rdi"]
for i in range(5): L.append(f"\tvmovdqu64 %zmm{25+i}, {64*i}(%rdi)")
L.append("\tadd $456, %rsp")
for r_ in reversed(SAVE): L.append(f"\tpop {r_}")
L += ["\tvzeroupper", "\tret", f"\t.size {name}, .-{name}", "\t.section .rodata", "\t.p2align 6", ".Ln9_rc:"] + [f"\t.quad {c}" for c in RC]
L.append("\t.text")
if PAD: L.append(f"\t.skip {PAD:#x}, 0xcc")
open(out, "w").write("\n".join(L) + "\n")
