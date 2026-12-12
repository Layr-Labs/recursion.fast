"""Generate radix-8 NTT body for the lazy v4 prover. Only reads the input file."""

import re
import hashlib


def loop(mask=False):
    lines = []

    def emit(mn, *args):
        def fmt(x):
            return f"%zmm{x}" if isinstance(x, int) else x

        lines.append("\t" + mn + "\t" + ", ".join(map(fmt, args)))

    def addr(i, src):
        off = ["", ",%rsi", ",%rsi,2", ",%rcx", ",%rsi,4", ",%r8", ",%rcx,2", ",%rdx"][i]
        return "(" + ("%r9" if src else "%rdi") + off + ")"

    def load(i):
        emit("vmovdqu64", addr(i, True), f"%zmm{8 + i}" + (" {%k1} {z}" if mask else ""))

    def mul(v, t, x, y):
        emit("vpclmulqdq", "$0", t, v, x)
        emit("vpclmulqdq", "$17", t, v, y)

    def xor(x, y, d):
        emit("vpxorq", x, y, d)

    def xor3(x, y, d):
        emit("vpternlogq", "$150", x, y, d)

    def red(x, y, h, tmp, b):
        emit("vpunpckhqdq", y, x, h)
        emit("vpunpcklqdq", y, x, x)
        emit("vgf2p8affineqb", "$0", 7, h, y)
        emit("vpaddq", h, h, tmp)
        xor(h, tmp, h)
        emit("vpsrlq", "$56", y, y)
        xor3(b, h, x)
        emit("vpsllq", "$3", h, h)
        xor3(y, h, x)

    def store(i, x, y):
        xor(x, y, y)
        for j, z in [(i, x), (i + 1, y)]:
            emit("vmovdqu64", z, addr(j, False) + (" {%k1}" if mask else ""))

    # h -> d -> b -> a is the longest chain. Issue h's product first.
    for i in [7, 6, 5, 4, 3, 2, 1, 0]:
        load(i)
    mul(15, 6, 16, 17)
    mul(14, 6, 18, 19)
    mul(13, 6, 20, 21)
    mul(12, 6, 22, 23)
    red(16, 17, 24, 25, 11)
    xor(15, 16, 15)
    mul(16, 5, 24, 25)
    mul(15, 4, 26, 27)
    red(18, 19, 28, 29, 10)
    xor(14, 18, 14)
    xor(9, 13, 13)
    xor(8, 12, 12)
    xor(20, 24, 24)
    xor(21, 25, 25)
    xor(20, 26, 26)
    xor(21, 27, 27)
    red(24, 25, 10, 11, 9)
    xor(16, 24, 16)
    mul(18, 5, 28, 29)
    mul(14, 4, 30, 31)
    red(26, 27, 10, 11, 13)
    xor(15, 26, 15)
    # Share p=(e*t) between four independent final products. Each triple
    # XOR replaces the two explicit wide additions in the lazy Rust code.
    xor(8, 18, 18)
    xor(12, 14, 14)
    outputs = [
        (0, 24, 3, 10, 11, 28, 8),
        (2, 16, 2, 17, 19, 28, 18),
        (4, 26, 1, 20, 21, 30, 12),
        (6, 15, 0, 25, 27, 30, 14),
    ]
    for i, v, t, x, y, m, b in outputs:
        mul(v, t, x, y)
    for i, v, t, x, y, m, b in outputs:
        xor3(22, m, x)
        xor3(23, m + 1, y)
        red(x, y, 9, 13, b)
        store(i, x, v)
    return "\n".join(lines) + "\n"


def body():
    # RSI = total word count = bytes in a slab of an eight-way butterfly.
    start = """\ttestb\t$7, %sil
\tjne\t.Lntt8_bad
\tmovq\t%rdi, %r9
\ttestq\t%rdx, %rdx
\tje\t.Lntt8_args
\tcmpq\t%rsi, %rcx
\tjne\t.Lntt8_bad
\tmovq\t%rdx, %r9
.Lntt8_args:
"""
    for i in range(7):
        start += f"\tvpbroadcastq\t{i * 8}(%r8), %zmm{6 - i}\n"
    # G(spill) as GF(2)-linear map on the most significant byte of hi.
    matrix = 0
    for bit in range(4):
        n = 1 << bit
        s = n ^ (n >> 1) ^ (n >> 3)
        g = s ^ (s << 1) ^ (s << 3) ^ (s << 4)
        for j in range(8):
            if g >> j & 1:
                matrix |= 1 << (8 * (7 - j) + 4 + bit)
    start += f"\tmovabsq\t${matrix}, %rax\n\tvpbroadcastq\t%rax, %zmm7\n"
    start += """\tleaq\t(%rsi,%rsi,2), %rcx
\tleaq\t(%rsi,%rsi,4), %r8
\tleaq\t(%rsi,%rcx,2), %rdx
\tmovq\t%rsi, %rax
\tsubq\t$64, %rax
\tjb\t.Lntt8_tail
\t.p2align\t6
.Lntt8_loop:
"""
    return (
        start
        + loop(False)
        + """\taddq\t$64, %r9
\taddq\t$64, %rdi
\tsubq\t$64, %rax
\tjae\t.Lntt8_loop
.Lntt8_tail:
\taddq\t$64, %rax
\tjz\t.Lntt8_done
\tshrl\t$3, %eax
\tmovl\t$-1, %r10d
\tbzhil\t%eax, %r10d, %r10d
\tkmovw\t%r10d, %k1
"""
        + loop(True)
        + """.Lntt8_done:
\tvzeroupper
\tretq
.Lntt8_bad:
"""
    )


def original(text):
    m = re.search(
        r"^_\w*16experimental_pcs3ntt7kernels34butterfly_interleaved_fused_3layer(?:_lvm_v4)?:\n\.Lfunc_begin(\d+):\n\t\.cfi_startproc\n(.*?)^\.Lfunc_end\1:",
        text,
        re.M | re.S,
    )
    if not m:
        raise ValueError("Missing radix-8 assembly with known function ABI")
    return m


def patched(text):
    m = original(text)
    n = m[1]
    old = m[2]
    bb = f".LBB{n}_"
    tbl = f".LCPI{n}_1"
    digest = hashlib.sha256(
        old.split(bb + "11:\n")[0].replace(bb, ".LBB_").replace(tbl, ".LCPI_1").encode()
    ).hexdigest()
    if digest != "187243f2c49075ca610f20607392b604f5208ab0db429dfad7c44e4cb541bc5a":
        raise ValueError("Unrecognized ABI or kernel. Review regenerated assembly before use.")
    if ".Lntt8_" in text:
        raise ValueError("Generated label already in use")
    # Keep compiler-generated unwind directives, panic contexts and argument
    # setup for invalid slices, and bypass this entire frame on valid calls.
    bad = old[: old.index("\tmovq\t%rdi, %r9")]
    bad += old[old.index("\tmovq\t%rcx, 40(%rsp)") : old.index("\tcmpq\t%rsi, %rcx")]
    bad += f"\tjmp\t{bb}12\n" + old[old.index(bb + "11:\n") :]
    return text[: m.start(2)] + body() + bad + text[m.end(2) :]
