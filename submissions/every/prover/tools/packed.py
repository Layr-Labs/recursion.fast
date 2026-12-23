"""Adapt an unmodified copy of 04b4ebd's two assembly tiers in place.

Run python3 tools/packed.py /path/to/prover. Generate suffix.s separately
using clang -target x86_64-unknown-linux-gnu -S -O3 -fno-ident -fno-addrsig
-fno-verbose-asm tools/suffix.c -o suffix.s.
"""

from hashlib import sha1, sha256
from pathlib import Path
import sys


PARENT = {
    2: "2b9130249cf93971e5c76310622b6bbd5a5a09af",
    4: "9394f0af1ee2f5193ad8c8b8ceffbc02ba22ada3",
}


def patch_acc(text: str, tier: int) -> str:
    """Patch only 04b4ebd's acc_out_from_proof, as compiled for this tier.

    typed_position returns the original section start in RAX and the first
    trace index in RDX. The section schedule computes a logical offset for
    its only body read, the contiguous 704-byte h polynomial. This begins
    at raw byte 82392, now wire byte 74862. The last six dropped bytes are
    after h, so the displacement here is 7530, not the total saving 7536.
    Earlier HDR words come from the unchanged proof pointer. The trace
    vector and index also remain unchanged. Raw fallbacks retain the old
    geometry, as do the parent proofs used by the comparison tests.
    """
    if tier not in (2, 4):
        raise ValueError("Expected an x86-64 v2 or v4 tier")
    expected = {
        2: "b517b4042263cf3058eb287d3374196c3a9dcc5b985724c30b0f42607a7c3d5c",
        4: "dbcbd6e86a6e203f7758258bc6adf77077b78943c33fb11245ab84f66021dfeb",
    }
    stem = "_RNvNtCsfa88OiXEiKm_7r3typed5prove"
    marker = f"\n{stem}18acc_out_from_proof_lvm_v{tier}:"
    call = f"\tcallq\t{stem}14typed_position_lvm_v{tier}\n"
    label = f".Lrf_acc_base_v{tier}"
    if text.count(marker) != 1 or text.count(call) != 1 or label in text:
        raise ValueError("Expected one unchanged accumulator reader and one typed_position call")
    start = text.index(marker) + 1
    end = text.index("\t.cfi_endproc", start)
    body = text[start:end]
    if call not in body or sha256(body.encode()).hexdigest() != expected[tier]:
        raise ValueError("Accumulator reader differs from 04b4ebd")
    size = {2: "%r12", 4: "%rbx"}[tier]
    insertion = (
        "\t# The short wire moves the child h polynomial from 82392 to 74862.\n"
        f"\tcmpq\t$308968, {size}\n"
        f"\tjne\t{label}\n"
        f"\tsubq\t$7530, %rax\n"
        f"{label}:\n"
    )
    return text[:start] + body.replace(call, call + insertion) + text[end:]


def instrument(data: bytes, tier: int) -> str:
    """Use the original codec checks and adjust only their synthetic fixture."""
    oid = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if oid != PARENT[tier]:
        raise ValueError(f"Expected unmodified 04b4ebd prover-v{tier}.s")
    text = patch_acc(data.decode(), tier)
    label, buf, pos = {2: (".LBB264_396", "%rbx", 144), 4: (".LBB265_468", "%r14", 128)}[tier]
    prefix = f"{label}:\n"
    clear = "\tvzeroupper\n" if tier == 4 else ""
    original = (
        f"\tleaq\t{pos}(%rsp), %rdi\n"
        f"\tmovl\t$324408, %edx\n"
        f"\tmovq\t{buf}, %rsi\n"
        f"{clear}\tcallq\trf_suffix_pack\n"
    )
    fixture = f"\tmovq\t{buf}, %rdi\n{clear}\tcallq\trf_suffix_kat_fixture\n"
    if text.count(prefix + original) != 1 or text.count("callq\trf_suffix_pack\n") != 2:
        raise ValueError("Unexpected codec call sites")
    text = text.replace(prefix + original, prefix + fixture + original)
    for old in (f"cmpq\t$316504, {pos + 16}(%rsp)", "324408 B <-> 316504 B"):
        if text.count(old) != 1:
            raise ValueError("Unexpected KAT length or label")
        text = text.replace(old, old.replace("316504", "308968"))
    return text


if __name__ == "__main__":
    root = Path(sys.argv[1])
    outputs = {}
    for tier in (2, 4):
        path = root / f"prover-v{tier}.s"
        outputs[path] = instrument(path.read_bytes(), tier)
    for path, text in outputs.items():
        path.write_text(text)
