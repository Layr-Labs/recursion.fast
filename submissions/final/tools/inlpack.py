#!/usr/bin/env python3
"""inlpack.py: the v4c inline set as a packed string decoded at run time (like `layHex`).

  inlpack.py write SET.txt OUTDIR [MODULE VAR]   SET.txt: lines "x w k" (the `Lay.inl` items, dependency order).
                                                 Writes OUTDIR/MODULE{0..}.lean (`def VAR{k} : String`, lowercase
                                                 hex, `lz4pack.module_text` layout) and OUTDIR/MODULE.lean (the join),
                                                 then decodes the modules back and checks decode == SET.txt.
  inlpack.py check SET.txt OUTDIR [MODULE VAR]   only the round trip of existing modules.

Codec (bytes, then lowercase hex): LEB128 naturals (7 bits a byte, low first, high bit = more), as `LayP`.
  n                                    the number of items
  per item i (previous x₋, w₋ start at 0):
    zz(x − x₋)                         zigzag: d ≥ 0 ↦ 2d, d < 0 ↦ −2d − 1
    2·zz(w − w₋) + k                   k ∈ {0, 1} the limb
The order is the file's (a dependency order), kept exactly. Default MODULE Lvm6DataInl, VAR inlHex (namespace
Lvm6.Data, as layHex)."""
import os
import sys


def leb(v, out):
    while True:
        b = v & 127
        v >>= 7
        if v:
            out.append(b | 128)
        else:
            out.append(b)
            return


def zz(d):
    return 2 * d if d >= 0 else -2 * d - 1


def unzz(u):
    return u // 2 if u % 2 == 0 else -(u + 1) // 2


def encode(items):
    out = bytearray()
    leb(len(items), out)
    px = pw = 0
    for x, w, k in items:
        assert k in (0, 1)
        leb(zz(x - px), out)
        leb(2 * zz(w - pw) + k, out)
        px, pw = x, w
    return bytes(out)


def decode(b):
    i = 0

    def nat():
        nonlocal i
        v = sh = 0
        while True:
            c = b[i]
            i += 1
            v |= (c & 127) << sh
            if c < 128:
                return v
            sh += 7
    n = nat()
    items, px, pw = [], 0, 0
    for _ in range(n):
        x = px + unzz(nat())
        u = nat()
        w = pw + unzz(u // 2)
        items.append((x, w, u % 2))
        px, pw = x, w
    assert i == len(b), "trailing bytes"
    return items


CHUNK = 1 << 19
LINE = 128


def module_text(var, k, hx):
    lines = [hx[j:j + LINE] for j in range(0, len(hx), LINE)]
    return f'namespace Lvm6.Data\n\ndef {var}{k} : String := "' + "\\\n  ".join(lines) + '"\n\nend Lvm6.Data\n'


def read_modules(outdir, mod, var):
    import re
    hx, k = [], 0
    while os.path.exists(os.path.join(outdir, f"{mod}{k}.lean")):
        t = open(os.path.join(outdir, f"{mod}{k}.lean")).read()
        m = re.search(r'def ' + var + str(k) + r' : String := "(.*)"', t, re.S)
        hx.append(m.group(1).replace("\\\n  ", ""))
        k += 1
    return "".join(hx), k


def main():
    cmd, setf, outdir = sys.argv[1:4]
    mod = sys.argv[4] if len(sys.argv) > 4 else "Lvm6DataInl"
    var = sys.argv[5] if len(sys.argv) > 5 else "inlHex"
    items = [tuple(map(int, l.split())) for l in open(setf) if l.strip()]
    if cmd == "write":
        os.makedirs(outdir, exist_ok=True)
        hx = encode(items).hex()
        names = []
        for k, j in enumerate(range(0, len(hx), CHUNK)):
            open(os.path.join(outdir, f"{mod}{k}.lean"), "w").write(module_text(var, k, hx[j:j + CHUNK]))
            names.append(f"{mod}{k}")
        open(os.path.join(outdir, f"{mod}.lean"), "w").write(
            "".join(f"import {n}\n" for n in names) + "\nnamespace Lvm6.Data\n\n"
            f"/-- The v4c inline set `Lay.inl`, packed (`tools/inlpack.py`): hex of LEB128 naturals. -/\n"
            f"def {var} : String := String.join [{', '.join(f'{var}{k}' for k in range(len(names)))}]\n\nend Lvm6.Data\n")
        print(f"{len(items):,} items -> {len(hx) // 2:,} B packed, {len(hx):,} hex chars, modules {len(names)} in {outdir}")
    hx, nmod = read_modules(outdir, mod, var)
    back = decode(bytes.fromhex(hx))
    print(f"round trip: {nmod} modules, {len(hx) // 2:,} B; decode == {os.path.basename(setf)}: {back == items} "
          f"({len(back):,} items)")
    sys.exit(0 if back == items else 1)


if __name__ == "__main__":
    main()
