#!/usr/bin/env python3
"""Reschedule only the common, fully unrolled Keccak-f rounds 1..22."""

import re

RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
ROWS = (0, 2, 4, 1, 3)
COLS = (1, 3, 0, 2, 4)
DREG = (30, 31, 27, 29, 26)


def pi(r):
    return [r[(x + 3 * y) % 5 + 5 * x] for y in range(5) for x in range(5)]


def schedule(i, fused):
    """Keep the original register at every round boundary, implementing pi by renaming."""
    r = list(range(25))
    for _ in range(i):
        r = pi(r)
    b = pi(r)
    idx = {v: k for k, v in enumerate(r)}
    lines = [f"\t# Round {i}"]

    def op(name, *args):
        operands = ", ".join(f"%zmm{v}" if type(v) is int else v for v in args)
        lines.append(f"\t{name}\t{operands}")

    # Start with rows 1,2,3. This keeps the iota dependence off the first parity step.
    for x in (2, 4, 1, 3, 0):
        op("vmovdqa64", r[x + 5], 25 + x)
        op("vpternlogq", "$150", r[x + 10], r[x + 15], 25 + x)
        op("vpternlogq", "$150", r[x + 20], r[x], 25 + x)

    # Traverse the column cycle by +2. D[3] consumes C[2] before D[0] reuses
    # zmm27. Likewise D[2] can reuse C[4], and D[4] can reuse C[1].
    op("vprolq", "$1", 27, 30)
    op("vprolq", "$1", 29, 31)
    for j, x in enumerate(COLS):
        t = DREG[j]
        if j >= 2:
            op("vprolq", "$1", 25 + (x + 1) % 5, t)
        left = 25 + (x - 1) % 5
        if j < fused:
            for y in ROWS:
                v = next(v for v in b[5 * y : 5 * y + 5] if idx[v] % 5 == x)
                op("vpternlogq", "$150", t, left, v)
        else:
            op("vpxorq", left, t, t)

    # Prepare the next pi row before chi consumes the previous one. At this
    # point C[0] and C[3] are dead. Use them as the two wraparound copies.
    for j in range(6):
        if j < 5:
            row = b[5 * ROWS[j] : 5 * ROWS[j] + 5]
            for v in row:
                k = COLS.index(idx[v] % 5)
                if k >= fused:
                    op("vpxorq", DREG[k], v, v)
            for v in row:
                if RHO[idx[v]]:
                    op("vprolq", f"${RHO[idx[v]]}", v, v)
        if j:
            y = ROWS[j - 1]
            row = b[5 * y : 5 * y + 5]
            op("vmovdqa64", row[0], 28)
            op("vmovdqa64", row[1], 25)
            saved = row + [28, 25]
            for k, v in enumerate(row):
                op("vpternlogq", "$210", saved[k + 2], saved[k + 1], v)
            if not y:
                op("vpxorq", f".Lrf_keccak_rc+{8 * i}(%rip){{1to8}}", 0, 0)
    return "\n".join(lines) + "\n"


def xor(*values):
    # A value is the XOR of its atoms. Symmetric difference cancels pairs.
    s = frozenset()
    for v in values:
        s = s ^ v
    return s


def symbolic(body):
    """Exact word identities. Nonlinear chi and rotates are uninterpreted atoms."""

    def atom(*terms):
        return frozenset([terms])

    def reg(s):
        if not re.fullmatch(r"%zmm(?:[0-9]|[12][0-9]|3[01])", s):
            raise ValueError(f"Unexpected operand {s}")
        return int(s[4:])

    a = [atom("input", i) for i in range(32)]
    for line in body.splitlines():
        line = line.partition("#")[0].strip()
        if not line:
            continue
        op, args = line.split(None, 1)
        fields = re.split(r",\s*", args)
        dst = reg(fields.pop())
        if op == "vmovdqa64":
            (src,) = fields
            val = a[reg(src)]
        elif op == "vpternlogq":
            imm, c, b = fields
            c, b = a[reg(c)], a[reg(b)]
            if int(imm[1:], 0) == 150 and imm.startswith("$"):
                val = xor(a[dst], b, c)
            elif int(imm[1:], 0) == 210 and imm.startswith("$"):
                val = xor(a[dst], atom("andnot", b, c))
            else:
                raise ValueError(line)
        elif op == "vprolq":
            imm, src = fields
            if not re.fullmatch(r"\$[0-9]+", imm):
                raise ValueError(line)
            val = atom("rol", int(imm[1:]), a[reg(src)])
        elif op == "vpxorq":
            src, b = fields
            c = (
                atom("constant", src)
                if re.fullmatch(r"\.Lrf_keccak_rc\+\d+\(%rip\)\{1to8\}", src)
                else a[reg(src)]
            )
            val = xor(c, a[reg(b)])
        else:
            raise ValueError(line)
        a[dst] = val
    return a[:25]


def split(text):
    label = ".Lrf_keccak_after_first:\n"
    if text.count(label) != 1:
        raise ValueError("Expected exactly one common Keccak entry")
    first = text.index(label) + len(label)
    last = re.search(r"(?m)^\s*testq\s+%rcx,\s*%rcx\s*$", text[first:])
    if last is None:
        raise ValueError("Missing last-round branch")
    end = first + last.start()
    rounds = re.split(r"(?m)(?=^[ \t]*# Round [0-9]+[ \t]*$)", text[first:end])
    if len(rounds) != 23 or rounds[0].strip():
        raise ValueError("Expected 22 complete rounds")
    return text[:first], rounds[1:], text[end:]


def transform(text, fused=1):
    before, old, after = split(text)
    new = []
    for i, body in enumerate(old, 1):
        replacement = schedule(i, fused)
        if body.splitlines()[0].strip() != f"# Round {i}" or symbolic(body) != symbolic(replacement):
            raise ValueError(f"Keccak round {i}: symbolic mismatch")
        new.append(replacement)
    if new == old:
        raise ValueError("Already patched")
    return before + "".join(new) + after
