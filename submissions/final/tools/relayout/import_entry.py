#!/usr/bin/env python3
"""import_entry.py ENTRY_DIR OUT.json: placer.py import-leader for a BANKED entry (Z from PB_L0_ZERO_COUNT; the
placer's own import reads the older PB_L0_ZERO_MASK literal and fails here). Tables parsed exactly as placer.py does."""
import json, re, sys
entry, out = sys.argv[1:3]
rs = open(f"{entry}/prover/prover/src/relocated_b.rs").read()
def table(name):
    i = rs.find(f"const {name}")
    body = rs[rs.find("= [", i):rs.find("];\n", i)]
    return [[[int(v) for v in t] for t in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", p)] for p in body.split("&[")[1:]]
lean = open(f"{entry}/lean/Lvm6NodeBView.lean").read()
def lean_table(c):
    h = f"def comMoves{c} : List (ℕ × ℕ × ℕ) := ["
    b = lean[lean.index(h) + len(h):]
    return [[int(v) for v in t] for t in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", b[:b.index("\n]")])]
z = int(re.search(r"^pub const PB_L0_ZERO_COUNT: u32 = (\d+);", open(f"{entry}/prover/crates/fs6/src/sub32_l0.rs").read(), re.M).group(1))
zl = int(re.search(r"^def zeroWordsB : Nat := (\d+)$", open(f"{entry}/lean/CompactBVerify.lean").read(), re.M).group(1))
assert z == zl
mw, sc = table("MOVES"), table("SHARE_CLASS")
json.dump({"version": 1, "zero_from": 42 - z, "live_lanes": 43 - z, "moves_words": mw, "moves_pages": [lean_table(0), lean_table(1)],
           "share_class": sc, "stats": {"moves": [len(mw[0]), len(mw[1])]}}, open(out, "w"), sort_keys=True, separators=(",", ":"))
