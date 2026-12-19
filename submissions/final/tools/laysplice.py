#!/usr/bin/env python3
"""laysplice.py SHIPPED_LEANDIR SOLVER_BASE.hex SOLVER_NEW.hex OUTDIR: re-target the shipped layout's readd aliases.

The QxLay6 solver (mode 4) does not reproduce the shipped layout's chunking/aux/xs choices, but its `srcK` (the readd
alias targets) is a function of the program only: on the base program it equals the shipped `srcK` in every block
(asserted). This tool takes the shipped LayP, replaces every block's `srcK` by the solver's on the new program, asserts
that nothing else of the solver output changed between base and new, re-encodes, and writes Lvm6DataLay*.lean to
OUTDIR (laydecode.write_modules). Set LAYDECODE_DIR to the exporter's tools/ directory. See NOTES (Mask27)."""
import json, os, sys
sys.path.insert(0, os.environ["LAYDECODE_DIR"])  # the exporter's tools/ (laydecode.py)
import laydecode as L

def rd_hex(path):
    hx = open(path).read().strip()
    return L.Rd(bytes.fromhex(hx)).layp()

def rd_lean(d):
    import re
    idx = open(os.path.join(d, "Lvm6DataLay.lean")).read()
    n = len(re.findall(r"^import Lvm6DataLay\d+", idx, re.M))
    hx = ""
    for k in range(n):
        s = open(os.path.join(d, f"Lvm6DataLay{k}.lean")).read()
        hx += re.search(r'def layHex\d+ : String := "(.*?)"', s, re.S).group(1).replace("\\\n  ", "")
    return L.Rd(bytes.fromhex(hx)).layp(), hx

ship, shx = rd_lean(sys.argv[1]); base = rd_hex(sys.argv[2]); new = rd_hex(sys.argv[3])
assert len(ship["blocks"]) == len(base["blocks"]) == len(new["blocks"])
assert all(a["srcK"] == b["srcK"] for a, b in zip(ship["blocks"], base["blocks"])), "solver srcK != shipped on base"
for k in base:
    if k != "blocks":
        assert base[k] == new[k], f"solver changed {k} beyond srcK"
for b0, b1 in zip(base["blocks"], new["blocks"]):
    for f in b0:
        if f != "srcK":
            assert b0[f] == b1[f], f"solver changed block field {f}"
changed = [i for i, (a, b) in enumerate(zip(ship["blocks"], new["blocks"])) if a["srcK"] != b["srcK"]]
for i in changed:
    ship["blocks"][i]["srcK"] = new["blocks"][i]["srcK"]
out = L.Wr().layp(ship)
assert L.Rd(out).layp() == ship
hx = out.hex()
n, tot = L.write_modules(hx, sys.argv[4])
print(f"blocks re-targeted {changed}; LayP {len(out)} B (shipped {len(shx)//2} B); {n} modules, {tot} B -> {sys.argv[4]}")
