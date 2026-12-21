"""Adapt only the 3L-766 draw and codec calls in the pinned Wave 1F assembly."""

import hashlib
from pathlib import Path
import re
import sys

PARENT = {2: "9424bca74dbbd058edb15f5cdac3bda1e218b8b5", 4: "56d9dd67d756f1c05ba549f5c1cee265febe02f2"}


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"Expected {count} occurrences of {old!r}")
    return text.replace(old, new)


def instrument(data, tier):
    oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if oid != PARENT[tier]:
        raise ValueError("Use 555a3c22 as the assembly input")
    text = data.decode()
    label = f"_lvm_v{tier}"
    compact = "_RNvNtCs7u8TRLufQgk_3fs69compact_e"
    text = replace(text, "callq\t" + compact + "4pack" + label, "callq\trf_suffix_pack", 2)
    text = replace(text, "callq\t" + compact + "6unpack" + label, "callq\trf_suffix_unpack")
    pos = {2: 160, 4: 144}[tier]
    text = replace(text, f"cmpq\t$320000, {pos}(%rsp)", f"cmpq\t$316504, {pos}(%rsp)")
    text = replace(text, "324408 B <-> 320000 B", "324408 B <-> 316504 B")

    # Preserve the normal ground for all non-opening challenges. Clone its
    # exact frame, Rust Option layout and trace writes for opening searches.
    ground = "_RNvMNtCs7u8TRLufQgk_3fs610transcriptNtB2_10Transcript6ground" + label
    clone = "rf_opening_ground" + label
    start = text.index("\n" + ground + ":") + 1
    stop = text.index("\t.cfi_endproc", start) + len("\t.cfi_endproc")
    body = text[start:stop]
    body = replace(body, ground, clone, body.count(ground))
    body = re.sub(r"\.L(BB|func_begin|func_end)", r".Lforest_\1", body)
    ptr, grind = {2: ("%r15", "%ebp"), 4: ("%rbp", "%r15d")}[tier]
    body = replace(body, f"xorl\t%r8d, %r8d\n\tmovl\t{grind}, %r9d\n\tcallq\t*136({ptr})",
                   f"movq\t{ptr}, %r8\n\tmovl\t{grind}, %r9d\n\tcallq\trf_select")
    start = text.index("open614draw_positions" + label + ":")
    stop = text.index("\t.cfi_endproc", start)
    text = text[:start] + replace(text[start:stop], "callq\t" + ground, "callq\t" + clone) + text[stop:]
    return text + f'\n\t.text\n\t.p2align\t5\n\t.type\t{clone},@function\n{body}\n'


if __name__ == "__main__":
    root = Path(sys.argv[1])
    for tier in (2, 4):
        asm = root / f"prover-v{tier}.s"
        asm.write_text(instrument(asm.read_bytes(), tier))
