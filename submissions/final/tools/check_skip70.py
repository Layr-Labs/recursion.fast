"""Check the emitted four- and six-factor skip extension kernels over formal
variables in characteristic two. Also check the cycle scaling over GF(256).
Run with python3 -I tools/check_skip70.py from the submission root.
"""
from pathlib import Path
from collections import Counter
from itertools import product
from random import Random
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1] / "prover"
source = (root / "crates/keccak_gkr/src/skip_ext.rs").read_bytes()
assert source == subprocess.check_output([sys.executable, "-I", root / "tools/skip-ext-asm.py"])


def basis(j):
    return frozenset([(j,)])


def multiply(x, y):
    terms = set()
    for a, b in product(x, y):
        terms ^= {tuple(sorted(a + b))}
    return frozenset(terms)


def check(body, factors):
    reg, accum = {}, [basis(-i-1) for i in range(65)]
    inputs = [basis(i) for i in range(factors * 16)]
    pointers, stores = {}, []
    counts = Counter()

    def mem(arg, kind):
        offset, ptr = re.fullmatch(r"(\d*)\((%\w+)\)", arg).groups()
        assert int(offset or 0) % 64 == 0
        assert pointers.setdefault(ptr, kind) == kind
        return int(offset or 0) // 64

    def read(arg):
        if arg.startswith("%zmm"):
            return reg[arg]
        return inputs[mem(arg, "v")]

    for line in body.strip().splitlines():
        op, args = line.split(None, 1)
        counts[op] += 1
        args = [s.strip() for s in args.split(",")]
        dst = args.pop()
        if op == "vmovdqa64" and "(" in dst:
            assert args == [previous] and dst == address
            stores.append(index)
            accum[index] = read(args[0])
            continue
        assert dst.startswith("%zmm")
        if op == "vmovdqa64":
            reg[dst] = read(args[0])
        elif op == "vpxorq" and "(" in args[0] and factors == 6 and args[1] == "%zmm24":
            # zmm24 is a temporary in the six-factor kernel.
            address, previous = args[0], dst
            index = mem(address, "hi" if len(stores) == 64 else "lo")
            if len(stores) == 64:
                assert index == 0
                index = 64
            reg[dst] = accum[index] ^ read(args[1])
        elif op == "vpxorq":
            reg[dst] = read(args[0]) ^ read(args[1])
        elif op == "vgf2p8mulb":
            reg[dst] = multiply(read(args[0]), read(args[1]))
        elif op == "vpternlogq":
            assert args[0] == "$150"
            if "(" in args[1]:
                address, previous = args[1], dst
                index = mem(address, "hi" if len(stores) == 64 else "lo")
                if len(stores) == 64:
                    assert index == 0
                    index = 64
                a = accum[index]
            else:
                a = read(args[1])
            reg[dst] ^= a ^ read(args[2])
        else:
            raise AssertionError(op)
    assert sorted(stores) == list(range(65))
    assert len(pointers) == 3
    groups = [[0], [1], [2], [3], [0, 1], [2, 3], [0, 2], [1, 3], [0, 1, 2, 3]]
    for k, l in product(range(9), repeat=2):
        if k < 4 and l < 4:
            continue
        slot = 4*(k-4)+l if l < 4 else (20+4*k+l-4 if l < 8 else 56+k)
        value = basis(-slot-1)
        for f in range(0, factors, 2):
            a, b = frozenset(), frozenset()
            for i, j in product(groups[k], groups[l]):
                a ^= inputs[16*f+4*i+j]
                b ^= inputs[16*(f+1)+4*i+j]
            value ^= multiply(a, b)
        assert value == accum[slot], (k, l, slot)
    assert counts["vpxorq"] == {4: 276, 6: 479}[factors]
    return tuple(sorted(counts.items()))


def mul(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = a*2 ^ (0x11b if a >= 128 else 0)
        b >>= 1
    return v


def sqrt(a):
    return sum(((a & (0xa90e384a820a2aaa >> (8*(7-i)) & 255)).bit_count() % 2) << i for i in range(8))


def cycles():
    for x in range(256):
        assert mul(sqrt(x), sqrt(x)) == x
    inv = [0] + [next(b for b in range(1, 256) if mul(a, b) == 1) for a in range(1, 256)]
    rng = Random(70)
    for _ in range(10000):
        w = [rng.randrange(1, 256) for _ in range(5)]
        a = [sqrt(mul(mul(w[4], w[1]), mul(w[3], mul(inv[w[0]], inv[w[2]]))))] + [0]*4
        for j in [2, 4, 1, 3]:
            a[j] = mul(a[j-2], mul(w[j-2], inv[w[j-3]]))
        for i in range(5):
            assert mul(a[i], a[(i+1)%5]) == w[i-1]
        x = [rng.randrange(256) for _ in range(5)]
        u, v, t, z, h = [mul(q, r) for q, r in zip(a, x)]
        value = mul(v ^ z, u ^ t) ^ mul(z ^ u, u ^ h) ^ mul(u, u)
        for i in range(5):
            value ^= mul(w[i-1], mul(x[i], x[(i+1)%5]))
        assert not value
    print("All square roots and 10,000 scaled cycles passed")


def check_preparation(text):
    """Propagate each input/map pair through the emitted scaled loop."""
    region = text.split(".LBB604_73:\n")[1].split("jne\t.LBB604_75")[0]
    header, loop = region.split(".LBB604_75:\n")
    loads = re.findall(r"vmovdqa64\s+(\d*)\(%rax\), (%zmm\d+)", header)
    maps = {reg: int(off or 0) for off, reg in loads}
    assert sorted(maps.values()) == list(range(0,640,64))
    assert "movq\t$-64, %rax" in header
    assert loop.endswith("addq\t$256, %rcx\n\taddq\t$16, %rax\n\t")

    def word(addr):
        off, base = addr.split("(")
        assert base == "%rcx,%r14)"
        return int(off or 0) // 64

    for k in range(4):
        regs, out = {}, {}
        for line in loop.strip().splitlines():
            op, operands = line.split(None,1)
            args = operands.split(", ")
            dst = args.pop()
            if op == "vpbroadcastq":
                off = int(re.fullmatch(r"(\d+)\(%rsp,%rax\)",args[0])[1])
                regs[dst] = off - 384 + 16*k
            elif op == "vgf2p8affineqb":
                assert args[0] == "$0"
                regs[dst] = {(maps[args[1]], regs[args[2]])}
            elif op == "vpxorq":
                a = regs[args[0]] if args[0].startswith("%") else {("square",word(args[0]))}
                regs[dst] = a ^ regs[args[1]]
            elif op == "vpternlogq":
                assert args[0] == "$150"
                regs[dst] = regs[dst] ^ regs[args[1]] ^ regs[args[2]]
            elif op == "vmovdqa64":
                if "%r14" in dst:
                    key = (4,word(dst))
                else:
                    offset = int(re.fullmatch(r"(\d+)\(%rcx\)",dst)[1])-3072
                    key = divmod(offset//64,16)
                assert key not in out
                out[key] = regs[args[0]]
            else:
                assert op == "addq"
            assert dst not in maps
        assert len(out) == 20
        for j in range(4):
            def y(i):
                return {(128*i+64*h,256*i+64*j+16*k+8*h) for h in (0,1)}
            for f,(a,b) in enumerate([(1,3),(0,2),(3,0),(0,4)]):
                assert out[f,j] == y(a) ^ y(b)
            assert out[4,j] == y(0) ^ {("square",j)}
    print("Scaled preparation passed all 16 packs, four factors and deferred square")


if __name__ == "__main__":
    cycles()
    asm = (root / "prover-v4.s").read_text()
    check_preparation(asm)
    hits = Counter()
    for body in re.findall(r"#APP\n(.*?)#NO_APP", asm, re.S):
        n = body.count("vgf2p8mulb")
        if n in (130, 195) and body.count("vmovdqa64") >= 65:
            f = n // 65 * 2
            hits[f, check(body, f)] += 1
    assert {k[0] for k in hits} == {4, 6}
    for (f, counts), n in sorted(hits.items()):
        print(n, "emitted bodies with", f, "factors pass all 65 slots", dict(counts))
