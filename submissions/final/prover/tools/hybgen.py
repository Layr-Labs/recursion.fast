"""hybgen.py OUT.s [MODE]: emit rn_keccak_hybrid(u64 *vec8 /*25x8 lane-major*/, u64 *scal /*25*/)
MODE: 'hyb' (8-way AVX-512 + 1 scalar, interleaved), 'vec' (8-way only), 'sca' (scalar only)."""
import sys

RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
      0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
      0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
      0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]  # ROT[x][y]


def idx(x, y):
    return x + 5 * y


def vector_round(reg, r):
    """reg: lane index -> zmm number (0..24 used by state). temps zmm25..31. Returns (ops, new reg map)."""
    ops = []
    C = [25, 26, 27, 28, 29]
    for x in range(5):
        ops.append(f"vmovdqa64 %zmm{reg[idx(x,0)]}, %zmm{C[x]}")
        ops.append(f"vpternlogq $0x96, %zmm{reg[idx(x,2)]}, %zmm{reg[idx(x,1)]}, %zmm{C[x]}")
        ops.append(f"vpternlogq $0x96, %zmm{reg[idx(x,4)]}, %zmm{reg[idx(x,3)]}, %zmm{C[x]}")
    # theta apply: A[x,y] ^= C[x-1] ^ rol(C[x+1],1); use zmm30/31 alternately for rol(C[x+1])
    for x in range(5):
        t = 30 + (x & 1)
        ops.append(f"vprolq $1, %zmm{C[(x+1)%5]}, %zmm{t}")
        for y in range(5):
            ops.append(f"vpternlogq $0x96, %zmm{t}, %zmm{C[(x-1)%5]}, %zmm{reg[idx(x,y)]}")
    # rho in place, pi by renaming: B[y, 2x+3y] = rot(A[x,y])
    newreg = [None] * 25
    for x in range(5):
        for y in range(5):
            if ROT[x][y]:
                ops.append(f"vprolq ${ROT[x][y]}, %zmm{reg[idx(x,y)]}, %zmm{reg[idx(x,y)]}")
            newreg[idx(y, (2 * x + 3 * y) % 5)] = reg[idx(x, y)]
    reg = newreg
    # chi per row, in place with two saved copies
    for y in range(5):
        b = [reg[idx(x, y)] for x in range(5)]
        ops.append(f"vmovdqa64 %zmm{b[0]}, %zmm25")
        ops.append(f"vmovdqa64 %zmm{b[1]}, %zmm26")
        # out[x] = b[x] ^ (~b[x+1] & b[x+2]) : vpternlogq $0xd2, c, b1, a  -> a ^ (~b1 & c)
        ops.append(f"vpternlogq $0xd2, %zmm{b[2]}, %zmm{b[1]}, %zmm{b[0]}")
        ops.append(f"vpternlogq $0xd2, %zmm{b[3]}, %zmm{b[2]}, %zmm{b[1]}")
        ops.append(f"vpternlogq $0xd2, %zmm{b[4]}, %zmm{b[3]}, %zmm{b[2]}")
        ops.append(f"vpternlogq $0xd2, %zmm25, %zmm{b[4]}, %zmm{b[3]}")
        ops.append(f"vpternlogq $0xd2, %zmm26, %zmm25, %zmm{b[4]}")
    ops.append(f"vpxorq .Lrn_rc+{8*r}(%rip){{1to8}}, %zmm{reg[0]}, %zmm{reg[0]}")
    return ops, reg


GD = ['%rax', '%rbx', '%rcx', '%rdx', '%rbp']      # C then D
GB = ['%r8', '%r9', '%r10', '%r11', '%r12']        # row b
GT, GT2 = '%r13', '%r14'


def scalar_round(r, src, dst):
    """src/dst: stack offsets of the 25-lane buffers. 187 ops."""
    ops = []
    m = lambda off, i: f"{off + 8*i}(%rsp)"
    # C[x] in GD (we compute into GB first then D into GD to keep C alive)
    for x in range(5):
        ops.append(f"mov {m(src, idx(x,0))}, {GB[x]}")
        for y in range(1, 5):
            ops.append(f"xor {m(src, idx(x,y))}, {GB[x]}")
    for x in range(5):
        ops.append(f"rorx $63, {GB[(x+1)%5]}, {GD[x]}")
        ops.append(f"xor {GB[(x-1)%5]}, {GD[x]}")
    # rows
    for yb in range(5):
        b = []
        for xb in range(5):
            ys = xb                       # source y
            xs = ((yb - 3 * ys) * 3) % 5  # source x
            reg = GB[xb]
            ops.append(f"mov {m(src, idx(xs, ys))}, {reg}")
            ops.append(f"xor {GD[xs]}, {reg}")
            if ROT[xs][ys]:
                ops.append(f"rorx ${64 - ROT[xs][ys]}, {reg}, {reg}")
            b.append(reg)
        for xb in range(5):
            # t = ~b[x+1] & b[x+2] ; t ^= b[x] ; store
            ops.append(f"andn {b[(xb+2)%5]}, {b[(xb+1)%5]}, {GT}")
            ops.append(f"xor {b[xb]}, {GT}")
            if yb == 0 and xb == 0:
                ops.append(f"movabs ${RC[r]}, {GT2}")
                ops.append(f"xor {GT2}, {GT}")
            ops.append(f"mov {GT}, {m(dst, idx(xb, yb))}")
    return ops


import os
CH = int(os.environ.get("CH", "1"))
def interleave(a, b):
    if CH > 1:
        out = []; ia = ib = 0; kb = max(1, round(CH * len(b) / max(1, len(a))))
        while ia < len(a) or ib < len(b):
            out += a[ia:ia+CH]; ia += CH
            out += b[ib:ib+kb]; ib += kb
        return out
    out = []; ia = ib = 0
    while ia < len(a) or ib < len(b):
        if ib >= len(b) or (ia < len(a) and ia * len(b) <= ib * len(a)):
            out.append(a[ia]); ia += 1
        else:
            out.append(b[ib]); ib += 1
    return out


def main():
    out, mode = sys.argv[1], (sys.argv[2] if len(sys.argv) > 2 else 'hyb')
    L = ["\t.text", "\t.p2align 6", "\t.globl rn_keccak_hybrid", "\t.type rn_keccak_hybrid, @function", "rn_keccak_hybrid:"]
    for r_ in ['%rbx', '%rbp', '%r12', '%r13', '%r14', '%r15']:
        L.append(f"\tpush {r_}")
    L.append("\tsub $416, %rsp")   # two 200-byte buffers at 0 and 208
    A0, A1 = 0, 208
    if mode != 'vec':
        for i in range(25):
            L.append(f"\tmov {8*i}(%rsi), %rax")
            L.append(f"\tmov %rax, {A0 + 8*i}(%rsp)")
    L.append("\tmov %rsi, %r15")
    reg = list(range(25))
    if mode != 'sca':
        for i in range(25):
            L.append(f"\tvmovdqu64 {64*i}(%rdi), %zmm{i}")
    for r in range(24):
        v, reg2 = vector_round(reg, r) if mode != 'sca' else ([], reg)
        s = scalar_round(r, A0 if r % 2 == 0 else A1, A1 if r % 2 == 0 else A0) if mode != 'vec' else []
        reg = reg2
        L += ["\t" + o for o in interleave(v, s)]
    if mode != 'sca':
        for i in range(25):
            L.append(f"\tvmovdqu64 %zmm{reg[i]}, {64*i}(%rdi)")
    if mode != 'vec':
        for i in range(25):
            L.append(f"\tmov {A0 + 8*i}(%rsp), %rax")
            L.append(f"\tmov %rax, {8*i}(%r15)")
    L.append("\tadd $416, %rsp")
    for r_ in reversed(['%rbx', '%rbp', '%r12', '%r13', '%r14', '%r15']):
        L.append(f"\tpop {r_}")
    L += ["\tvzeroupper", "\tret", "\t.size rn_keccak_hybrid, .-rn_keccak_hybrid",
          "\t.section .rodata", "\t.p2align 6", ".Lrn_rc:"] + [f"\t.quad {c}" for c in RC]
    L.append('\t.section .note.GNU-stack,"",@progbits')
    open(out, "w").write("\n".join(L) + "\n")


main()
