"""Check two AVX-512 hot loops in a generated AT&T prover-v4.s.

python3 -IB check_traffic.py /path/to/submissions/final [/other/prover-v4.s ...]

Accepts entry directories, prover directories or assembly files. Follows the
actual scalar address and branch instructions on valid input lengths. Counts
ZMM operands in the loops, including stack aliases and indexed addresses.
Counts direct stack ZMM operands in the straight-line epilogue through ret.
Does not measure cycles, execute vector arithmetic or validate the epilogue.
"""
import argparse
import hashlib
import re
from collections import Counter
from pathlib import Path


BASE = "c0c78d3b461d95f00922ae759dbb9d65ff39741be3b274d2e05723a805d55e87"
ALIGNED = "d404bf0b131358675a16db63ab61e185aedaeb9e3afe04a9df330ca37a3b074f"
SYMS = {"gamma": "5cycle.*4Plan4sums", "dense": "13products_gfni.*11ProductSums11stage_dense"}
STACK, ROWS, BIAS, META, PLAN, OUT = (i << 36 for i in range(1, 7))
IN = [ROWS + i * (1 << 22) for i in range(4)]


def check(test, message):
    if not test:
        raise ValueError(message)


def function(text, kind):
    pattern = r"(?m)^([\w.]*experimental_keccak_gkr" + SYMS[kind] + r"[.\w]*):\s*$"
    hits = list(re.finditer(pattern, text))
    check(len(hits) == 1, f"{kind} expects one function, found {len(hits)}")
    m = hits[0]
    end = re.search(r"(?m)^\s*\.size\s+" + re.escape(m[1]) + ",", text[m.end():])
    check(end, f"no .size for {m[1]}")
    body = text[m.end():m.end()+end.start()]
    ins, labels = [], {}
    for raw in body.splitlines():
        line = raw.split("#", 1)[0].strip()
        if line.endswith(":"):
            labels[line[:-1]] = len(ins)
        elif line and not line.startswith("."):
            tok = line.split(None, 1)
            args = re.split(r",\s*(?![^()]*\))", tok[1]) if len(tok) > 1 else []
            ins.append((tok[0], args))
    marker = "vpclmul" if kind == "gamma" else "vgf2p8mulb"
    loops = [(labels[a[0]], i) for i, (op, a) in enumerate(ins)
             if op.startswith("j") and a[0] in labels and labels[a[0]] < i
             and any(op2.startswith(marker) for op2, _ in ins[labels[a[0]]:i])]
    check(loops, f"{kind} has no backward branch around {marker}")
    first, last = max(loops, key=lambda pair: pair[1]-pair[0])
    return ins, labels, first, last


def reg(r):
    r = r.strip("%")
    if re.fullmatch(r"r\d+d", r):
        r = r[:-1]
    return "r" + r[1:] if r.startswith("e") else r


def profile(text, kind, hints=True):
    ins, labels, first, last = function(text, kind)
    dense = kind == "dense"
    # Valid data with disjoint address bands. No input-dependent branches in
    # these particular hot loops. Only the slice bounds guards use lengths.
    regs = dict(rsp=STACK, rbp=STACK)
    regs.update(dict(rdi=ROWS, rsi=12800, rdx=OUT, rcx=9600) if dense
                else dict(rdi=OUT, rsi=PLAN, rdx=META))
    mem = {META + i*8: v for i, v in enumerate(sum(([r,3200] for r in IN), []))}
    mem[PLAN+32] = BIAS
    counts, reads, writes, offsets = Counter(), Counter(), Counter(), Counter()
    prefetches = []
    unread, copied = set(), {}
    ops, trips = Counter(), Counter()
    pc = n = 0
    diff = None

    def addr(op):
        m = re.fullmatch(r"(-?\d*)\((.*?)\)", op)
        check(m, f"unknown address {op}")
        base, idx, scale = (m[2].split(",") + ["",""])[:3]
        return int(m[1] or 0) + (regs[reg(base)] if base else 0) + (regs[reg(idx)]*int(scale or 1) if idx else 0)

    def value(s):
        if s.startswith("$"):
            return int(s[1:], 0)
        if s.startswith("%"):
            return regs[reg(s)]
        return mem[addr(s)]

    def vector(op, args, hot):
        dst = args[-1]
        # A live stack reload is a redundant round-trip if copied straight
        # back to a different stack slot, before any arithmetic uses it.
        dst_reg = dst if dst.startswith("%zmm") else None
        move = op.startswith("vmov")
        if dst_reg:
            copied.pop(dst_reg, None)
        for arg in args[:-1]:
            if arg.startswith("%zmm") and not move:
                copied.pop(arg, None)
        for i, arg in enumerate(args):
            if "(" not in arg:
                continue
            if "%rip" in arg:
                counts["const"] += 1
                continue
            where = addr(arg)
            store = i == len(args)-1
            if not hot:
                if STACK-(1<<20) <= where < STACK:
                    counts["setup_stores" if store else "setup_loads"] += 1
                continue
            if STACK-(1<<20) <= where < STACK:
                offsets[where] += 1
                if store:
                    counts["stores"] += 1
                    if where in unread:
                        counts["overwritten"] += 1
                    unread.add(where)
                    if move and args[0] in copied and copied[args[0]] != where:
                        counts["recopies"] += 1
                else:
                    counts["loads"] += 1
                    unread.discard(where)
                    if move and dst_reg:
                        copied[dst_reg] = where
            elif store:
                writes[where] += 1
            else:
                reads[where] += 1

    while pc <= last:
        n += 1
        check(n < 250000, f"{kind} runaway loop")
        j = pc
        pc += 1
        op, a = ins[j]
        hot = first <= j <= last
        if hot:
            ops[op] += 1
        if op.startswith("v"):
            if "%zmm" in "".join(a):
                vector(op, a, hot)
            continue
        if op == "prefetcht1":
            check(hot and dense and hints and len(a)==1, "unexpected prefetch")
            prefetches.append((sum(reads.values()), addr(a[0])))
            continue
        if op.startswith("push"):
            regs["rsp"] -= 8
            continue
        if op in ("nop", "nopw", "nopl"):
            continue
        if op.startswith("call") and "rf_cycle_products" in a[0]:
            counts["products"] += 1
            continue
        if op.startswith("j"):
            check(diff is not None, "missing branch condition")
            cond = {"jmp": True, "jne":diff != 0, "je":diff == 0,
                    "jb":diff < 0, "jbe":diff <= 0, "ja":diff > 0, "jae":diff >= 0,
                    "jl":diff < 0, "jge":diff >= 0}
            check(op in cond, f"unrecognized branch {op}")
            if labels[a[0]] < j:
                trips[(labels[a[0]], j)] += 1
            if cond[op]:
                pc = labels[a[0]]
                check(pc <= last, f"{kind} input guard failed")
            continue
        dst = a[-1]
        if op.startswith("lea"):
            x = addr(a[0])
        elif op.startswith("mov"):
            x = value(a[0])
            if hot:
                for arg in a:
                    if "(" in arg and STACK-(1<<20) <= addr(arg) < STACK:
                        check(op in ("movl", "movq"), f"unexpected scalar move {op}")
                        counts["scalar_stack_bytes"] += 8 if op == "movq" else 4
        elif op.startswith("cmp"):
            diff = value(dst) - value(a[0])
            continue
        elif op.startswith("xor") and a[0] == dst:
            diff = x = 0
        elif op.startswith(("add","sub","inc","dec","and","shl","shr","or","imul")):
            x = value(a[-2] if len(a)==3 else dst)
            y = value(a[0]) if len(a) > 1 else 1
            if op.startswith(("add","inc")): x += y
            elif op.startswith(("sub","dec")): x -= y
            elif op.startswith("and"): x &= y
            elif op.startswith("or"): x |= y
            elif op.startswith("shl"): x <<= y
            elif op.startswith("shr"): x >>= y
            else: x *= y
            diff = x
        else:
            raise ValueError(f"unsupported scalar {op} {a} in {kind}")
        if op.endswith("l") and op != "imul":
            x &= (1 << 32) - 1
        if dst.startswith("%"):
            regs[reg(dst)] = x
        else:
            mem[addr(dst)] = x

    if dense:
        # Each hint precedes this strip's first demand load. The final
        # strip has no successor. Check order and timing as well as bounds.
        expected_hints = [
            (40*(n-1), ROWS+64*(320*(n//8)+8*(n%8)+64*x+k))
            for n in range(1, 40) for x in range(5) for k in range(8)
        ] if hints else []
        check(prefetches == expected_hints, "dense next-strip address or order")
        counts["hints"] = len(prefetches)
        want_reads = Counter(ROWS + 64*i for i in range(1600))
        want_writes = Counter(OUT + 64*i for i in range(4800))
        check(ops["vgf2p8mulb"] == 4800, "dense GFNI product count")
        check(ops["vgf2p8affineqb"] == 14400, "dense GFNI affine count")
    else:
        want_reads = Counter(row + 8*j for row in IN + [BIAS]
                             for slab in [0,1600] for j in range(slab+1280,slab+1600,8))
        want_writes = Counter()
        check(counts["products"] == 1, "expected one rf_cycle_products")
        check(sum(v for k,v in ops.items() if k.startswith("vpclmul")) == 720, "gamma CLMUL count")
    for name, have, want in [("input",reads,want_reads),("output",writes,want_writes)]:
        check(have == want, f"{kind} {name} mismatch, missing {(want-have).most_common(3)}, extra {(have-want).most_common(3)}")
    counts.update(ops=sum(ops.values()), scalar_ops=sum(v for k,v in ops.items() if not k.startswith("v")),
                  inputs=sum(reads.values()), outputs=sum(writes.values()),
                  stack_slots=len(offsets), outer=trips[first,last])
    counts["stack_bytes"] = 64*(counts["loads"] + counts["stores"])
    for op, args in ins[last+1:]:
        if op.startswith("ret"):
            break
        check(not op.startswith("j"), f"new branch {op} after {kind} loop, inspect epilogue")
        counts["exit_zmms"] += int("%zmm" in "".join(args) and "(%rsp" in "".join(args))
    counts["other_bytes"] = (counts["scalar_stack_bytes"] + 64 *
                              (counts["setup_stores"]+counts["setup_loads"]+counts["exit_zmms"]))
    return counts


def assembly(arg):
    if arg.is_dir():
        arg = (arg/"prover" if (arg/"prover").is_dir() else arg)/"prover-v4.s"
    src = arg.parent/"crates/keccak_gkr/src"
    for name, markers in [
        ("cycle", ["fn sums(", "rf_cycle_products(", "4*N..BITS", "STEP==8"]),
        ("products_gfni", ["fn stage_dense(", "N==200", "for yz in 0..40", "4*i+j", "5*yz"]),
    ]:
        path = src/(name+".rs")
        if path.is_file():
            body = re.sub(r"\s+", "", re.sub(r"//.*", "", path.read_text()))
            for marker in markers:
                check(marker.replace(" ","") in body, f"source lacks {marker} in {path}")
    return arg.read_bytes()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="+", type=Path)
    a = ap.parse_args()
    for path in a.paths:
        asm = assembly(path)
        digest = hashlib.sha256(asm).hexdigest()
        pinned = digest == BASE
        check(digest in (BASE, ALIGNED), "expected the parent or the aligned assembly")
        print(path, "(#337)" if pinned else "(aligned)")
        for kind in SYMS:
            r = profile(asm.decode(), kind, hints=not pinned)
            base = 360 if kind == "gamma" else 4320
            other = 1728 if kind == "gamma" else 0
            if pinned:
                expected = (360,0,351,0) if kind == "gamma" else (2160,2160,0,560)
                check(tuple(r[k] for k in ["stores","loads","overwritten","recopies"]) == expected, "baseline counts")
                check(r["other_bytes"] == other, "baseline overhead")
            else:
                expected = (0,0,0,0) if kind == "gamma" else (1600,1600,0,0)
                check(tuple(r[k] for k in ["stores","loads","overwritten","recopies"]) == expected, "aligned counts")
                check(r["other_bytes"] == (2944 if kind=="gamma" else 0), "aligned overhead")
                check(r["ops"] == (2000 if kind=="gamma" else 47873), "instruction count")
            print(f"  {kind:<5} outer {r['outer']}  instructions {r['ops']:,}  external ZMM reads {r['inputs']:,} writes {r['outputs']:,}  T1 hints {r['hints']:,}")
            print(f"        stack ZMM stores {r['stores']:,} loads {r['loads']:,} overwritten {r['overwritten']:,} recopied {r['recopies']:,}")
            print(f"        stack operands {r['stack_bytes']:,} B  reduction from #337 {(base*64-r['stack_bytes']):+,} B in loop")
            print(f"        scalar loop ops {r['scalar_ops']:,}  scalar stack moves {r['scalar_stack_bytes']:,} B  setup ZMM stores {r['setup_stores']} loads {r['setup_loads']}")
            print(f"        direct epilogue stack ZMM operands {r['exit_zmms']}  outside loop ZMMs + scalar loop moves {r['other_bytes']:,} B")
            print(f"        net reduction in counted stack operands {base*64+other-r['stack_bytes']-r['other_bytes']:+,} B")


if __name__ == "__main__":
    main()
