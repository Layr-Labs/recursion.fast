"""Generate or verify the common AVX-512 Keccak rounds from PR 326.

With no arguments, undo the schedule on the shipped kernel in memory and
verify its original hash and register dependencies. To regenerate, pass
--base original.s --output generated.s. Only Python 3.11+ is needed.
"""
import argparse
import hashlib
from pathlib import Path
import re

PIN = "71f75ea03110a752bee764fd889c2811552a340188b1c59b0c70a6c18b8e5d3a"
KERNEL = Path(__file__).resolve().parents[1]/"prover/crates/keccak256/src/keccak_avx512.s"
# Schedule b4mo. Each integer names a source instruction in one round.
# Repeat the same permutation in all 22 straight-line inner rounds.
ORDER = (
    0, 6, 12, 3, 9, 1, 7, 13, 4, 10, 2,
    8, 14, 5, 11, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 50, 24, 59, 25, 62, 26, 68, 27, 28,
    29, 30, 52, 31, 56, 32, 64, 33, 65, 34, 35,
    36, 37, 51, 38, 55, 39, 63, 40, 69, 41, 42,
    43, 44, 53, 45, 57, 46, 60, 47, 66, 48, 49,
    54, 58, 74, 75, 76, 77, 78, 79, 80, 61, 81,
    82, 83, 84, 85, 86, 87, 67, 88, 89, 90, 91,
    92, 93, 94, 70, 95, 71, 96, 97, 72, 98, 99,
    73, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
)


def access(line):
    op = line.split()[0]
    regs = re.findall(rb"%zmm[0-9]+",line)
    if op not in (b"vpxorq",b"vprolq",b"vmovdqa64",b"vpternlogq"):
        raise ValueError("unexpected instruction")
    # The only other input is the read-only iota constant at a fixed
    # RIP-relative address. VPTERNLOGQ also reads its old destination.
    return (regs if op == b"vpternlogq" else regs[:-1]),regs[-1]


def transform(data, reverse):
    if sorted(ORDER) != list(range(110)):
        raise ValueError("not a permutation of one full round")
    lines = data.splitlines(keepends=True)
    positions = [ORDER.index(i) for i in range(110)]
    undo = positions if reverse else ORDER
    for r in range(1,23):
        start = 147+111*(r-1)
        if lines[start-1] != f"# Round {r}\n".encode():
            raise ValueError("round boundary mismatch")
        chunk = lines[start:start+110]
        changed = [chunk[i] for i in undo]
        original = changed if reverse else chunk
        # Enumerate every hazard in the original instruction order.
        operands = list(map(access,original))
        for j,(reads,dst) in enumerate(operands):
            for i in range(j):
                earlier,old = operands[i]
                if (old in reads or dst in earlier or dst == old) and positions[i] >= positions[j]:
                    raise ValueError(f"round {r} dependency reversed at {i}, {j}")
        lines[start:start+110] = changed
    result = b"".join(lines)
    if hashlib.sha256(result if reverse else data).hexdigest() != PIN:
        raise ValueError("original kernel hash mismatch")
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("kernel",type=Path,nargs="?",default=KERNEL)
    ap.add_argument("--base",type=Path)
    ap.add_argument("--output",type=Path)
    args = ap.parse_args()
    if args.output:
        if not args.base:
            ap.error("--output needs --base")
        source = args.base.read_bytes()
        code = transform(source,False)
        if transform(code,True) != source:
            raise ValueError("inverse schedule mismatch")
        args.output.write_bytes(code)
    else:
        code = args.kernel.read_bytes()
        recovered = transform(code,True)
        if args.base and recovered != args.base.read_bytes():
            raise ValueError("reference mismatch")
    print("Verified 22 Keccak rounds against", PIN)
    print("Scheduled SHA-256", hashlib.sha256(code).hexdigest())


if __name__=="__main__":
    main()
