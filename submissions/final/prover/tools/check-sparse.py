"""Check the AVX-512 weight products in the quad kernel against polynomial long division.

Emulates the register operations in the changed part of the assembly. Exercises every
pair of polynomial basis vectors as well as mixed inputs. Requires Python 3.11+.
"""
from pathlib import Path
import random

MASK = (1 << 64) - 1
MODULUS = (1 << 128) | 0x87


def product(a, b):
    p = 0
    while b:
        bit = b & -b
        p ^= a << (bit.bit_length() - 1)
        b -= bit
    return p


def remainder(p):
    while p.bit_length() > 128:
        p ^= MODULUS << (p.bit_length() - 129)
    return p


def split(x):
    return x & MASK, x >> 64


def pair(lo, hi):
    return lo | (hi << 64)


def lanes(words):
    return [pair(words[i], words[i + 1]) for i in range(0, 8, 2)]


def operands():
    asm = Path(__file__).resolve().parents[1] / 'crates/keccak_gkr/src/chi_quad_x86.s'
    body = asm.read_text().split('.Lrf_quad_inner:\n', 1)[1]
    body = body.split('vmovdqu64\t(%r9,%r11),', 1)[0]
    for line in body.splitlines():
        if line.strip():
            op, args = line.strip().split(None, 1)
            yield op, args.split(', ')


OPS = list(operands())


def check(weights, rows):
    mem = {}

    def load(base, vectors):
        for n, words in enumerate(vectors):
            addr = (str(n * 12800) if n else '') + '(%' + base + ',%r11)'
            mem[addr] = lanes(words)

    load('rdi', zip(*(split(w) + split(remainder(w << 64)) for w in weights)))
    for base, row in zip(['rdx', 'r8', 'rcx', 'rax'], rows, strict=True):
        load(base, zip(*(split(x) for x in row)))
    regs = {'%zmm17': [pair(0x87, 0x87)] * 4}
    for op, args in OPS:
        *src, dst = args
        if op == 'vmovdqu64':
            value = mem[src[0]]
        elif op == 'vpsrldq':
            assert src[0] == '$8'
            value = [x >> 64 for x in regs[src[1]]]
        else:
            pairs = zip(regs[src[-1]], regs[src[-2]], strict=True)
            if op == 'vpxorq':
                value = [x ^ y for x, y in pairs]
            elif op == 'vpunpcklqdq':
                value = [pair(x & MASK, y & MASK) for x, y in pairs]
            elif op == 'vpclmulqdq':
                k = int(src[0][1:])
                value = [product(split(x)[k & 1], split(y)[(k >> 4) & 1]) for x, y in pairs]
            else:
                raise AssertionError(op)
        regs[dst] = value

    def words(reg):
        return [w for lane in regs['%zmm' + str(reg)] for w in split(lane)]

    for r, row in enumerate(rows):
        got = [pair(x, y) for x, y in zip(words(2*r), words(2*r + 1))]
        want = [remainder(product(w, x)) for w, x in zip(weights, row)]
        assert got == want, (r, got, want)


def main():
    for i in range(128):
        for j in range(0, 128, 32):
            check([1 << i] * 8, [[1 << (j + k * 8 + m) for m in range(8)] for k in range(4)])
    rng = random.Random(931)
    for _ in range(128):
        def vector():
            return [rng.getrandbits(128) for _ in range(8)]
        check(vector(), [vector() for _ in range(4)])
    print("All 16,384 basis pairs and 4,096 mixed field products passed.")


if __name__ == '__main__':
    main()
