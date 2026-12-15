"""Check the expanded AT&T schedule as a GF(2)-bilinear polynomial."""
from collections import Counter
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O")
asm = Path(__file__).resolve().parents[1] / "prover" / "prover-v4.s"
name = "rf_cycle_products_lvm_v4"
code = asm.read_text()
assert code.count("\n" + name + ":") == 1
text = code.split("\n" + name + ":")[1].split(".size")[0]
assert "retq" in text and "call" not in text
assert "%rsp" not in text and "%rbp" not in text
pre, main = text.split(".Lrf_cp_rows:\n")
body, tail = re.split(r"jb\s+\.Lrf_cp_rows", main)
assert re.search(r"xorl\s+%eax, %eax", pre)
assert re.search(r"addl\s+\$64, %eax\s+cmpl\s+\$5120, %eax", body)

# A coefficient is the set of symbols (or pairs of symbols) occurring
# an odd number of times. Every instruction repeats on all four lanes.
rows = ["%rsi", "%rdx", "%rcx", "%r8"]
regs = {}
for a, b, c in re.findall(r"vpxord\s+(%zmm\d+), (%zmm\d+), (%zmm\d+)", pre):
    assert a == b == c
    regs[c] = set()
accs = {f"%zmm{i}" for i in range(24)}
assert regs.keys() == accs
for reg in regs:
    regs[reg].add(reg)
reads = Counter()
counts = Counter()

def read(arg):
    if arg in regs:
        return regs[arg]
    m = re.fullmatch(r"(\d*)\((%r\w+),%rax\)", arg)
    assert m, arg
    row = rows.index(m[2])
    pos = int(m[1] or 0)
    assert pos in (0, 5120, 12800, 17920)
    assert pos + 5120 <= 3200 * 8
    hi, second = pos // 12800, (pos % 12800) // 5120
    sym = row, hi, second
    reads[sym] += 1
    return {sym}

for line in body.splitlines():
    op = line.split("#")[0].strip()
    if not op:
        continue
    mnemonic, args = op.split(None, 1)
    operands = args.split(", ")
    counts[mnemonic] += 1
    dst = operands.pop()
    if mnemonic in ("addl", "cmpl"):
        continue
    assert re.fullmatch(r"%zmm\d+", dst)
    if mnemonic == "vmovdqu64":
        regs[dst] = read(operands[0])
    elif mnemonic == "vpxorq":
        regs[dst] = read(operands[0]) ^ read(operands[1])
    elif mnemonic == "vpclmulqdq":
        imm, y, x = operands
        assert imm in ("$0", "$17")
        terms = set()
        for a, b in product(read(x), read(y)):
            terms ^= {(imm, a, b)}
        regs[dst] = terms
    elif mnemonic == "vpternlogq":
        imm, x, y = operands
        assert imm == "$150"
        regs[dst] = read(dst) ^ read(x) ^ read(y)
    else:
        raise AssertionError(op)

assert len(reads) == 16 and set(reads.values()) == {2}
assert counts == dict(vmovdqu64=24, vpxorq=38, vpclmulqdq=48, vpternlogq=24, addl=1, cmpl=1)
stores = re.findall(r"vmovdqu64\s+(%zmm\d+), (\d*)\(%rdi\)", tail)
assert len(stores) == 24
for i, (reg, offset) in enumerate(stores):
    assert int(offset or 0) == 64 * i
    term, limb = divmod(i, 3)
    # Original Rust terms in their exact order. Low, mixed, high use
    # [0], [0,1], [1] respectively on both sides of the product.
    group = [[0], [0, 1], [2], [2, 3], [1], [0, 2], [1, 3], [0, 1, 2, 3]][term]
    planes = [[0], [0, 1], [1]][limb]
    expected = {f"%zmm{i}"}
    for row_a, row_b, lo, hi, sel in product(group, group, planes, planes, ("$0", "$17")):
        expected ^= {(sel, (row_a, lo, 0), (row_b, hi, 1))}
    assert regs[reg] == expected, (i, reg, regs[reg] ^ expected)
print("PASS: 24 accumulator updates, all four lanes, 80 iterations, 24 ordered stores.")
print("Per iteration:", dict(counts), "loads:", sum(reads.values()), "spills: 0")
