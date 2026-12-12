"""Small interpreter for the generated instructions. Compare with a scalar NTT."""

from ntt import body
import re
from random import Random
from functools import lru_cache

U = 2**64 - 1


def product(x, y):
    # Independent reference, multiply one bit at a time in the field.
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1 & U) ^ (27 if x >> 63 else 0)
        y >>= 1
    return z


def reference(words, t):
    v = words[:]
    for layer in (1, 2, 4):
        half = len(words) // (2 * layer)
        for group in range(layer):
            for i in range(2 * group * half, (2 * group + 1) * half):
                v[i] ^= product(v[i + half], t[layer - 1 + group])
                v[i + half] ^= v[i]
    return v


def clmul(x, y):
    p = 0
    while y:
        p ^= x << ((y & -y).bit_length() - 1)
        y &= y - 1
    return p & U, p >> 64


@lru_cache(None)
def affine(byte, matrix):
    return sum((((matrix >> (8 * (7 - j))) & byte).bit_count() & 1) << j for j in range(8))


def parse(source):
    ops = []
    labels = {}
    for line in source.strip().splitlines():
        if line.endswith(":"):
            labels[line[:-1]] = len(ops)
        elif not line.strip().startswith("."):
            op, *rest = line.strip().split("\t")
            ops.append((op, rest[0].split(", ") if rest else []))
    return ops, labels


def interpret(code, words, t, inplace):
    ops, labels = code
    dst = 0x100008
    src = dst if inplace else 0x200018
    tw = 0x300000
    mem = {src + i * 8: v for i, v in enumerate(words)}
    mem.update({tw + i * 8: v for i, v in enumerate(t)})
    r = {
        "%rdi": dst,
        "%rdx": 0 if inplace else src,
        "%rcx": len(words),
        "%rsi": len(words),
        "%r8": tw,
    }

    def val(a):
        if a.startswith("$"):
            return int(a[1:])
        if a == "%sil":
            return r["%rsi"] & 255
        return r[a]

    def address(a):
        off, rest = a[:-1].split("(")
        base, *idx = rest.split(",")
        return int(off or 0) + val(base) + (val(idx[0]) * (int(idx[1]) if len(idx) > 1 else 1) if idx else 0)

    writes = set()
    carry = zero = False
    pc = 0
    while True:
        op, args = ops[pc]
        pc += 1
        if op == "retq":
            break
        if op == "vzeroupper":
            continue
        if op.startswith("j"):
            if {"jb": carry, "jae": not carry, "jz": zero, "je": zero, "jne": not zero}[op]:
                pc = labels[args[0]]
            continue
        a = args[0]
        d = args[-1]
        if op in ("testb", "testq", "cmpq"):
            carry = val(d) < val(a)
            zero = (val(a) & val(d) == 0) if op != "cmpq" else val(a) == val(d)
        elif op in ("movabsq", "movq", "movl", "kmovw"):
            r[d] = val(a)
        elif op == "leaq":
            r[d] = address(a)
        elif op in ("subq", "addq"):
            carry = val(d) < val(a)
            r[d] = (val(d) + (-1 if op == "subq" else 1) * val(a)) & U
            zero = r[d] == 0
        elif op == "shrl":
            assert d == "%eax"
            r[d] = (r["%rax"] & 0xFFFFFFFF) >> val(a)
        elif op == "bzhil":
            r[d] = val(args[1]) & ((1 << val(a)) - 1)
        elif op == "vpbroadcastq":
            r[d] = [mem[address(a)] if "(" in a else val(a)] * 8
        elif op == "vmovdqu64":
            mask = r["%k1"] if "{%k1}" in d else 255
            if "(" in a:
                assert mask == 255 or "{z}" in d
                r[d.split()[0]] = [mem[address(a) + 8 * j] if mask >> j & 1 else 0 for j in range(8)]
            else:
                for j, v in enumerate(val(a)):
                    if mask >> j & 1:
                        pos = address(d.split()[0]) + 8 * j
                        assert pos not in writes
                        mem[pos] = v
                        writes.add(pos)
        elif op == "vpclmulqdq":
            k = val(a)
            x, y = map(val, args[1:3])
            r[d] = [w for j in range(0, 8, 2) for w in clmul(y[j + (k & 1)], x[j + ((k >> 4) & 1)])]
        elif op == "vgf2p8affineqb":
            assert val(a) == 0
            matrix, x = map(val, args[1:3])
            r[d] = [
                sum(affine(v >> (8 * i) & 255, m) << (8 * i) for i in range(8)) for v, m in zip(x, matrix)
            ]
        elif op in ("vpunpcklqdq", "vpunpckhqdq"):
            r[d] = [val(k)[i] for i in range(int(op == "vpunpckhqdq"), 8, 2) for k in (args[1], a)]
        elif op == "vpternlogq":
            assert val(a) == 150
            r[d] = [x ^ y ^ z for x, y, z in zip(*map(val, args[1:]))]
        elif op in ("vpsrlq", "vpsllq"):
            r[d] = [x >> val(a) if op == "vpsrlq" else (x << val(a)) & U for x in val(args[1])]
        elif op in ("vpaddq", "vpxorq"):
            r[d] = [(x + y) & U if op == "vpaddq" else x ^ y for x, y in zip(val(a), val(args[1]))]
        else:
            raise ValueError(op)
    assert writes == set(range(dst, dst + len(words) * 8, 8))
    return [mem[dst + 8 * i] for i in range(len(words))]


def main():
    rng = Random(32)
    code = parse(body())
    matrix = int(re.search(r"movabsq\s+\$(\d+)", body())[1])
    for top_byte in range(256):
        hi = top_byte << 56
        spill = (hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4)) >> 64
        assert affine(top_byte, matrix) == product(spill, 27)
    print("All 256 top bytes passed the GFNI spill check")
    count = 0
    for stride in [*range(33), 48, 64, 127, 128, 208, 512]:
        words = [rng.getrandbits(64) for _ in range(8 * stride)]
        for t in (
            [0] * 7,
            [U] * 7,
            [1 << i for i in range(7)],
            [0, 2, U, 0, 1, U, 2**63],
            [rng.getrandbits(64) for _ in range(7)],
        ):
            expected = reference(words, t)
            for inplace in [True, False]:
                assert interpret(code, words, t, inplace) == expected, (
                    stride,
                    t,
                    inplace,
                )
                count += 1
    print(count, "assembly interpreter cases passed")


if __name__ == "__main__":
    main()
