#!/usr/bin/env python3
"""Symbolically run both versions of the actual hot assembly (no AVX-512 needed).
XOR is symmetric difference. Each distinct input load and each distinct
non-XOR vector operation with its ordered inputs gets its own fresh symbol.
Scalar registers and address arithmetic run concretely. No GF identities
beyond equal arguments giving equal results are assumed.
"""

from collections import Counter
import re
from pathlib import Path
import sys


def parse(src):
    code, labels = [], {}
    for s in src.splitlines():
        s = s.strip()
        if s.endswith(":"):
            labels[s[:-1]] = len(code)
        elif s and s[0] not in ".#":
            op, _, a = s.partition("\t")
            code.append((op, a.split(", ")))
    return code, labels


def symbol(pool, *terms):
    return frozenset([pool.setdefault(terms, len(pool))])


def run(src, r, mem, pool, limit=2000000):
    code, labels = parse(src)
    counts = Counter()

    def sym(*terms):
        return symbol(pool, *terms)

    def reg(k):
        return {
            "%eax": "%rax",
            "%cl": "%rcx",
            "%r13b": "%r13",
            "%edi": "%rdi",
            "%esi": "%rsi",
            "%ecx": "%rcx",
            "%edx": "%rdx",
            "%r8d": "%r8",
            "%r9d": "%r9",
            "%r11d": "%r11",
            "%r13d": "%r13",
            "%r14d": "%r14",
        }.get(k, k)

    def addr(a):
        base, idx = a.rstrip(")").split("(")
        parts = idx.split(",")
        value = int(base or 0) + (r[parts[0]] if parts[0] else 0)
        if len(parts) > 1:
            value += r[parts[1]] * (int(parts[2]) if len(parts) == 3 else 1)
        return value

    def val(a):
        if a.startswith("$"):
            return int(a[1:])
        if a.startswith("%"):
            return r[reg(a)]
        if a.endswith("{1to8}"):
            return sym("broadcast", addr(a[:-6]))
        return mem[addr(a)]

    def store(a, x):
        if a.startswith("%"):
            r[reg(a)] = x
        else:
            mem[addr(a)] = x

    pc = 0
    z = c = None
    for _ in range(limit):
        if pc >= len(code):
            break
        op, a = code[pc]
        pc += 1
        counts[op] += 1
        d = a[-1]
        if op in ("movq", "movl", "movb", "vmovdqa64", "vmovdqu64"):
            store(d, val(a[0]))
        elif op == "leaq":
            store(d, addr(a[0]))
        elif op in [
            "shrq",
            "shlq",
            "shll",
            "andl",
            "andq",
            "orq",
            "addq",
            "subq",
            "imulq",
            "xorl",
            "cmpq",
            "testb",
        ]:
            x, y = val(d), val(a[0])
            if op.startswith("shr"):
                v = x >> y
            elif op.startswith("shl"):
                v = x << y
            elif op.startswith("and") or op == "testb":
                v = x & y
            elif op == "orq":
                v = x | y
            elif op == "addq":
                v = x + y
            elif op in ("subq", "cmpq"):
                v = x - y
            elif op == "imulq":
                v = x * y
            else:
                v = x ^ y
            z, c = v == 0, x < y
            if op not in ("cmpq", "testb"):
                store(d, v)
        elif op in ("decq", "incq"):
            r[d] += 1 if op == "incq" else -1
            z = r[d] == 0
        elif op in ("je", "jne", "jb", "jmp"):
            if {"je": z, "jne": not z, "jb": c, "jmp": True}[op]:
                if d not in labels:
                    assert d.endswith(("_61", "_94")), d
                    break
                pc = labels[d]
        elif op == "vpxor":
            assert len(set(a)) == 1
            r[d.replace("xmm", "zmm")] = frozenset()
        elif op == "vpxorq":
            r[d] = val(a[0]) ^ val(a[1])
        elif op == "vpternlogq":
            assert a[0] == "$150"
            r[d] = val(a[1]) ^ val(a[2]) ^ r[d]
        elif op == "vpbroadcastq":
            r[d] = sym("broadcast", addr(a[0]))
        elif op in (
            "vgf2p8affineqb",
            "vgf2p8mulb",
            "vpclmulqdq",
            "vpshufd",
        ) or op.startswith("vpunpck"):
            r[d] = sym(op, *map(val, a[:-1]))
        elif op == "callq":
            assert "memset" in d and r["%rsi"] == 0 and r["%rdx"] == 1024
            for i in range(0, 1024, 64):
                mem[r["%rdi"] + i] = frozenset()
        elif op == "vzeroupper":
            pass
        else:
            raise ValueError((op, a))
    else:
        raise ValueError("loop did not terminate")
    return counts


def section(s, name):
    matches = [
        m
        for m in re.finditer(
            r"^_R\w+keccak_gkr\d+" + name + r"\w*:\n(.*?)^\s*\.size", s, re.M | re.S
        )
        if m[1].count("vgf2p8") > 80
    ]
    assert len(matches) == 1
    return re.sub(r"\.LBB\d+_", ".LBB_", matches[0][1])


def between(s, start, end):
    return s[s.index(start) : s.index(end, s.index(start))]


def check_skip(both):
    for bb, end in [(56, 49), (60, 52)]:
        for half in range(2):
            pool = {}
            outputs = []
            for src in both:
                s = between(src, f".LBB_{bb}:", f".LBB_{end}:")
                r = {f"%zmm{i}": symbol(pool, "reg", i) for i in range(32)}
                r.update(
                    {
                        "%r8": 4 * half,
                        "%r10": 4 * half + 1,
                        "%r12": 0x100000,
                        "%rdx": 3072 * half,
                        "%rdi": 0,
                        "%r13": 0,
                    }
                )
                for k, reg in enumerate(
                    ("rax", "r9", "rbx", "rsi", "r15", "r13")[: 5 if bb == 56 else 6]
                ):
                    r["%" + reg] = 0x10000 + 512 * k
                mem = {
                    0x100000 + r["%rdx"] + 64 * i: symbol(pool, "sq", i)
                    for i in range(16)
                }
                counts = run(s, r, mem, pool)
                assert len(mem) == 80
                outputs.append(mem)
                print(sum(counts.values()), end=" ")
            assert outputs[0] == outputs[1], (half, bb)
            print(f"prep {bb} half={half}: equal")


def check_extensions(files):
    # Independent operand assignments in the pinned export, in assembly order.
    layouts = [
        (4, "%rsi", "%rax", "%rcx"),
        (6, "%rsi", "%rax", "%rcx"),
        (4, "%rdx", "%rcx", "%rax"),
        (4, "%rdi", "%rcx", "%rax"),
        (6, "%rax", "%rdx", "%rcx"),
    ]
    groups = [
        [
            s
            for s in re.findall(r"\t#APP\n(.*?)\t#NO_APP\n", asm, re.S)
            if len(s.splitlines()) >= 350
        ]
        for asm in files
    ]
    assert all(len(group) == len(layouts) for group in groups)
    # Match the independent layouts by the original load registers and the
    # number of factors, since LTO can reorder the containing functions.
    for no, original in enumerate(groups[0]):
        factors = {600: 4, 954: 6}[len(original.splitlines())]
        reg = re.search(r"vmovdqa64\s+\((%\w+)\), %zmm0", original)[1]
        (entry,) = [layout for layout in layouts if layout[:2] == (factors, reg)]
        layouts.remove(entry)
        nf, src, dest, tail = entry
        pool = {}
        outputs = []
        xors = []
        for blocks in groups:
            regs = {src: 0x100000, dest: 0x200000, tail: 0x300000}
            mem = {regs[src] + 64 * i: symbol(pool, "v", i) for i in range(16 * nf)}
            mem.update({regs[dest] + 64 * i: symbol(pool, "a", i) for i in range(64)})
            mem[regs[tail]] = symbol(pool, "tail")
            counts = run(blocks[no], regs, mem, pool)
            outputs.append(mem)
            xors.append(counts["vpxorq"])
        assert outputs[0] == outputs[1], (no, nf)
        assert xors[0] - xors[1] == 12 * nf
        print(f"extension {no + 1} ({nf} factors), XORs {xors}, equal outputs")


if __name__ == "__main__":
    if len(sys.argv) != 3 or not __debug__:
        raise SystemExit("use python3 without -O and pass parent.s candidate.s")
    files = [Path(p).read_text() for p in sys.argv[1:]]
    check_skip([section(asm, "skip_gfni9SkipBlock") for asm in files])
    check_extensions(files)
