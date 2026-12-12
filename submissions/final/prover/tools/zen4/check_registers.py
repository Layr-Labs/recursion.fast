"""Compare the six transposes before and after the private Keccak calling convention."""

import re
from pathlib import Path
from sys import argv
from hashlib import sha256

REG = re.compile(r"%([xyz]mm\d+|\w+)")


def fingerprint(*args):
    return sha256(repr(args).encode()).hexdigest()


def execute(lines):
    vals = {}
    stores = {}

    def rename(m):
        name = m[1]
        if name[1:3] == "mm":
            return name[0] + ":" + vals["z" + name[1:]]
        return vals.get(name, name)

    for line in lines:
        op, _, args = line.strip().partition("\t")
        if op == "vzeroupper":
            continue
        parts = args.split(", ")
        dest = parts.pop()
        if "(%rsp)" in dest:
            assert op in ["vmovaps", "vmovdqa64"] and len(parts) == 1, line
            stores[int(dest.split("(")[0])] = vals[parts[0][1:]]
            continue
        name, _, mask = dest.partition(" ")
        assert name.startswith("%") and "(" not in name, line
        if op in ["vpermt2q", "addq", "vpgatherqq"]:
            parts.append(name)
        if op in ["vpxor", "xorl", "kxnorw", "kxnorb"] and parts == [name]:
            parts = ["self"]
        operands = [REG.sub(rename, a) for a in parts + [mask]]
        dst = name[1:]
        if dst[1:3] == "mm":
            dst = "z" + dst[1:]
        vals[dst] = fingerprint(op, name[1:3] if "mm" in name else "", *operands)
    return vals, stores


def callers(path):
    s = Path(path).read_text().splitlines()
    out = {}
    for i, line in enumerate(s):
        if line.startswith("\tcallq") and (
            "rf_keccak_permute8_zero_cap" in line or ".Lrf_register_input" in line
        ):
            j = i - 1
            while not s[j].endswith(":"):
                j -= 1
            out[s[j]] = s[j + 1 : i]
    return out


orig = callers(argv[1])
new = callers(argv[2])
changed = 0
for label, a in orig.items():
    b = new[label]
    if a == b:
        continue
    base = int(re.search(r"leaq\s+(\d+)\(%rsp\), %rdi", "\n".join(a))[1])
    va, ma = execute(a)
    vb, mb = execute(b)
    for k in range(17):
        off = base + 64 * k
        old = ma.pop(off, fingerprint("vmovdqa64", "zm", f"{off}(rsp)", ""))
        assert vb["zmm" + str(k)] == old, (label, k, off)
    assert ma == mb, ("additional rate blocks", label)
    for gpr in ("ecx", "esi", "rdx", "edx", "r8d", "rbx", "r12", "r13", "r14", "r15"):
        assert va.get(gpr) == vb.get(gpr), (label, gpr)
    print(label, "17 input vectors matched,", len(ma), "other stack writes matched")
    changed += 1
assert changed == 6
