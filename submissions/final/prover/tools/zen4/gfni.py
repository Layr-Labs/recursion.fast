#!/usr/bin/env python3
"""Rewrite the two Keccak GFNI kernels in the final AT&T v4 assembly."""

import hashlib
import re


def require(cond, error):
    if not cond:
        raise ValueError(error)


def digest(body):
    body = re.sub(r"\.LBB\d+_", ".LBB_", body)
    body = re.sub(r"\.Lanon\.\w+\.\d+", ".Lanon", body)
    return hashlib.sha256(body.encode()).hexdigest()


def emit(lines):
    return "".join((s if s.endswith(":") else "\t" + s.replace(" ", "\t", 1)) + "\n" for s in lines)


def extend(src, num):
    # After pair 01, 13 and 23 the next output uses just one of the
    # pair's original columns (respectively 1, 3 and 2). Reload it directly.
    app = re.compile(r"\t#APP\n(.*?)\t#NO_APP\n", re.S)
    blocks = list(app.finditer(src))
    require(len(blocks) == 2, "expected exactly two inline assembly blocks")
    for block, factors in reversed(list(zip(blocks, (4, 6)))):
        ops = block[1].splitlines()
        n = 4 * factors
        require(len(ops) == {4: 600, 6: 954}[factors], "extension length")
        # Locate *all* column transitions and check addressing and destinations.
        found = []
        pattern = re.compile(r"\tvpxorq\t(\d*)\(%rsi\), %zmm0, %zmm0$")
        for i, line in enumerate(ops):
            m = pattern.fullmatch(line)
            if m:
                found.append((i, int(m[1] or 0) // 64))
        require([c for _, c in found] == [1, 0, 3, 1, 2, 3, 0, 1, 3], "extension schedule")

        def addr(k, c):
            return str(256 * k + 64 * c or "") + "(%rsi)"

        for t, (i, c) in enumerate(found):
            for k in range(n):
                check = f"\tvpxorq\t{addr(k, c)}, %zmm{k}, %zmm{k}"
                require(ops[i + k] == check, "unexpected value layout")
                if t in (1, 3, 5):
                    ops[i + k] = f"\tvmovdqa64\t{addr(k, found[t - 1][1])}, %zmm{k}"
        src = src[: block.start(1)] + "\n".join(ops) + "\n" + src[block.end(1) :]
    return src


def prep(src, num):
    # Keep vector data flow exactly as compiled. Strip the integer q->row
    # transform by specializing the two halves of q (0..7,8..15).
    for bb, nxt, sha in [
        (56, 49, "5c7e334ba109a5cf6dd409e4871f0373d29b2e5bc4319069b6c20ac691ac7f58"),
        (60, 52, "9a269512d035a85c683107183f3f94a4068f5a04cf9c4d8c6a7b82d4c0dd4b33"),
    ]:
        label = f".LBB{num}_{bb}"
        start = src.index(label + ":")
        end = src.index(f".LBB{num}_{nxt}:")
        original = src[start:end]
        require(digest(original) == sha, f"skip plan {bb} changed")
        # r8 = 4*half. The 10 broadcasts each come from two adjacent
        # qwords in a row at base + 64*(q%8) + 32*half + 16*(q//8).
        bases = ["rax", "r9", "rbx", "rsi", "r15"] if bb == 56 else ["r15", "rbx", "rax", "rsi", "r13"]
        lines = [label + ":", "leaq (,%r8,8), %r11", "leaq 32(%r11), %r14", ".p2align 5", label + "_octet:"]
        for q in range(8):
            b = 0
            for line in original.splitlines():
                if not line.startswith("\tv"):
                    continue
                op, args = line.strip().split("\t")
                if op == "vpbroadcastq":
                    off = 64 * q + 8 * (b % 2)
                    args = f"{off}(%{bases[b // 2]},%r11), " + args.rsplit(", ", 1)[1]
                    b += 1
                elif "(%r12" in args:
                    args = re.sub(r"(\d*)\(%r12", lambda m: str(int(m[1] or 0) + 64 * q) + "(%r12", args)
                lines.append(f"{op} {args}")
            require(b == 10, "expected 10 broadcasts")
        lines += [
            "addq $512, %r12",
            "addq $16, %r11",
            "cmpq %r14, %r11",
            f"jne {label}_octet",
            f"jmp .LBB{num}_61",
            ".p2align 4",
        ]
        src = src[:start] + emit(lines) + src[end:]
    return src


def transform(text):
    pattern = r"^_R\w+keccak_gkr\d+skip_gfni9SkipBlock\w*:\n(.*?)^\s*\.size"
    matches = [m for m in re.finditer(pattern, text, re.M | re.S) if m[1].count("vgf2p8") > 80]
    require(len(matches) == 1, "expected one SkipBlock kernel")
    m = matches[0]
    src = m[1]
    num = re.search(r"^\.LBB(\d+)_", src, re.M)[1]
    scope = src[src.index(f".LBB{num}_66:") : src.index(f".LBB{num}_32:")]
    require(
        digest(scope) == "075a0257d6b5424df8739f8fc89c7f5cc131b8aa59ba3f8bba762baff1bcfd87",
        "changed skip kernel or register allocation",
    )
    return text[: m.start(1)] + prep(extend(src, num), num) + text[m.end(1) :]
