"""Simulate one independent 128-bit lane (two 64-bit entries) in both rewrites."""

import random
import chi as patch

M = (1 << 64) - 1
rng = random.Random(38491)


def cl(a, b):
    v = 0
    while b:
        v ^= a * (b & 1)
        a <<= 1
        b >>= 1
    return v


def red(x):
    while x.bit_length() > 128:
        x ^= ((1 << 128) | 135) << (x.bit_length() - 129)
    return x


def pair(a, b):
    return a | (b << 64)


def pack(a, b):
    return pair(a & M, b & M), pair(a >> 64, b >> 64)


def gf(mat, x):
    return sum(
        (((mat >> (8 * (7 - i % 8))) & (x >> (8 * (i // 8))) & 255).bit_count() & 1) << i for i in range(128)
    )


def parse(code):
    for line in code.splitlines():
        if line.strip().startswith("#"):
            continue
        op, fields = line.split(None, 1)
        args = [
            int(f[1:]) if f.startswith("$") else int(f[4:]) if f[1:4] in ["zmm", "xmm"] else f
            for f in fields.split(", ")
        ]
        yield op, args


def run(code, r, mem):
    for op, args in code:
        *src, d = args
        if op == "vmovdqu64":
            if type(d) == str:
                mem[d] = r[src[0]]
            else:
                r[d] = mem[src[0]]
            continue
        a, b = [r[k] if type(k) == int else mem[k] for k in src[-2:]]
        if op in ("vpxord", "vpxorq"):
            v = a ^ b
        elif op == "vpternlogq":
            assert src[0] == 150
            v = a ^ b ^ r[d]
        elif op == "vpclmulqdq":
            v = cl((a >> ((src[0] >> 4 & 1) * 64)) & M, (b >> ((src[0] & 1) * 64)) & M)
        elif op == "vpunpcklqdq":
            v = pair(b & M, a & M)
        elif op == "vpunpckhqdq":
            v = pair(b >> 64, a >> 64)
        elif op == "vgf2p8affineqb":
            assert src[0] == 0 and a & M == a >> 64
            v = gf(a & M, b)
        else:
            raise ValueError(op)
        r[d] = v


def exercise():
    quad = list(parse(patch.QUAD))
    fold = list(parse(patch.FOLD_SETUP + patch.FOLD))
    for case in range(512):

        def word():
            if case < 2:
                return ((1 << 128) - 1) * case
            if case < 130:
                return 1 << (case - 2)
            return rng.getrandbits(128)

        a, b = word(), word()
        r = {17: pair(patch.matrix(0), patch.matrix(0)), 18: pair(patch.matrix(8), patch.matrix(8))}
        mem = {}
        for i, k in enumerate((*pack(a, b), *pack(red(a << 64), red(b << 64)))):
            mem[(str(i * 12800) if i else "") + "(%rdi,%r11)"] = k
        expected = []
        for ptr in ["rdx", "r8", "rcx", "rax"]:
            c, d = word(), word()
            mem[f"(%{ptr},%r11)"], mem[f"12800(%{ptr},%r11)"] = pack(c, d)
            expected += pack(red(cl(a, c)), red(cl(b, d)))
        for op, src in quad:
            if op in ("vpsllq", "vpsrlq"):
                n, x, d = src
                k = r[x]
                r[d] = pair(*[((v << n) & M if op == "vpsllq" else v >> n) for v in (k & M, k >> 64)])
            else:
                run([(op, src)], r, mem)
        assert [r[j] for j in range(8)] == expected
        r = {0: pair(135, 135), 31: 1}
        mem = {}
        rows = [(word(), word()) for _ in range(4)]
        weights = [word() for _ in range(3)]
        for j, k in enumerate(weights):
            r[1 + 4 * j] = pair(k >> 64, k >> 64)
            r[2 + 4 * j] = pair(k & M, k & M)
        for ptr, row in zip(["r12", "rbp", "r13", "rax"], rows):
            mem[f"(%{ptr},%rcx)"], mem[f"12800(%{ptr},%rcx)"] = pack(*row)
        out = list(rows[0])
        for j, k in enumerate(weights):
            for h in range(2):
                out[h] ^= red(cl(rows[0][h] ^ rows[j + 1][h], k))
        run(fold, r, mem)
        assert (mem["(%r14,%rcx)"], mem["12800(%r14,%rcx)"]) == pack(*out)
    print("4096 quad products and 1024 four-row fold outputs matched long division.")


if __name__ == "__main__":
    exercise()
