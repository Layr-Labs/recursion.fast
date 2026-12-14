#!/usr/bin/env python3
"""Audit H19 source bindings and provenance. This cannot certify Lean or execute a proof."""
import argparse
import hashlib
import json
import re
from pathlib import Path

REF = "598f480f66a5e0f76e347059e5135a7821e0cb15"
LEAN = "bae52c7b7614cbba1100807565c95ac82988470f"
BLOBS = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/qblob.s": "f46cceed4cd0931db41193557dfb63a8a3136550",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(kind, payload):
    return hashlib.sha1(kind + b" " + str(len(payload)).encode() + b"\0" + payload).digest()


def blob(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return digest(b"blob", path.read_bytes())


def provenance(root):
    modules = sorted((root / "lean").iterdir(), key=lambda f: f.name.encode())
    require(len(modules) == 1024, "H19 requires exactly 1024 flat Lean modules")
    tree = bytearray()
    for path in modules:
        require(path.suffix == ".lean" and not path.stat().st_mode & 0o111, str(path))
        tree += b"100644 " + path.name.encode() + b"\0" + blob(path)
    require(digest(b"tree", tree).hex() == LEAN, f"Lean tree differs from {REF}")
    for name, expected in BLOBS.items():
        require(blob(root / name).hex() == expected, f"{name} differs from {REF}")
    print(f"Matched {len(modules)} Lean modules, claim, fixed.rs and qblob.s to {REF}.")


def capture(pattern, source):
    hits = re.findall(pattern, source)
    require(len(hits) == 1, f"expected exactly one match for {pattern!r}")
    return hits[0]


def numbers(pattern, source):
    return [int(s) for s in capture(pattern, source).split(",") if s.strip()]


def check(root):
    def read(path):
        return (root / path).read_text(encoding="utf-8")

    claim = json.loads(read("claim.json"))
    require(claim == {"error": f"1/{2**128}", "completeness_error": "0",
                      "qV": 16384, "fuel_base": 2**48, "fuel_per_word": 8192}, "wrong H19 claim")
    sol = read("lean/Solution.lean")
    for clause in ("namespace RecursionFast.Challenge",
                   f"ε := ((1 : ℝ≥0) / {2**128})", "δ := ((0 : ℝ≥0) / 1)", "qV := 16384",
                   f"fuel t := {2**48} + 8192 * t",
                   "def submission : Submission := Lvm6.H19.Merge.submission19",
                   "theorem certified : CertificateR declared submission := Lvm6.H19.Merge.certified19",
                   "theorem certified19 : CertificateR XB.declared6B submission19 := by",
                   "def submission19 : Submission := entry (Cold.serve Cold.installed)",
                   "Wire.run p.flag"):
        require(clause in sol, f"missing Solution.lean binding {clause!r}")

    term = read("lean/R15Terminal.lean")
    verifier = read("lean/CompactBVerify.lean")
    cert = read("lean/CompactBCert.lean")
    params = read("prover/crates/fs6/src/params.rs")
    cap = int(capture(r"def payloadBytes : Nat := (\d+)", term))
    short = int(capture(r"def shortFrontBytes : Nat := (\d+)", term))
    require(cap == 58999 and short == 14767, "unexpected H19 front or payload capacity")
    require("abbrev shortFrontBytes : Nat := 14767" in read("lean/ShortFrontBDef.lean"),
            "front width mismatch")
    require("(true, true) => 58_579 + 420," in params, "unexpected Rust payload capacity")
    pattern = r"def cutsBC : List Nat := \[([^\]]+)\]"
    cuts = numbers(pattern, term)
    require(cuts == sorted(set(cuts)) and cuts[0] == 0 and cuts[-1] < cap, "invalid cuts")
    require(cuts == numbers(pattern, verifier), "Lean cut lists disagree")
    require(cuts == numbers(r"pub const PB_COMPACT_CUTS: .*if B_VARLEN \{ &\[([^\]]+)\]", params),
            "Rust and Lean cut lists disagree")
    lengths = [short + cap - d for d in cuts]
    require(lengths == numbers(r"theorem sizes : sizesBC = \[([^\]]+)\]", term), "wrong size lemma")
    require(re.findall(r"sizesBC.length = (\d+) := rfl", cert) == [str(len(cuts))] * 2,
            "extractor cost and size lemmas do not match cut count")
    require(f"show sizesBC.length = {len(cuts)} from rfl" in read("lean/R15Total.lean"),
            "terminal cost lemma uses the wrong cut count")
    union = read("lean/R15Union.lean")
    require("sizesBC = H19.sizesBC" in union, "missing extractor size link")
    front = int(capture(r"sizeIR frontAllBC = (\d+)", union))
    downward = int(capture(r"sizeIR downward = (\d+)", union))
    output = int(capture(r"sizeIR output = (\d+)", union))
    terminal = int(capture(r"theorem terminal_size : sizeIR terminal = (\d+)", union))
    require(front + downward + output + 2 == terminal, "wrong terminal instruction count")
    linked = read("lean/R15Linked.lean")
    size = int(capture(r"theorem actual_size : machine.body.size = (\d+)", linked))
    headroom = int(capture(r"progCap - machine.body.size = (\d+)", linked))
    require(size + headroom == 2**20 and size == 1027465, "wrong extractor headroom")
    print(f"Extractor uses {size:,} instructions with {headroom:,} remaining.")
    require("if π.size ∈ sizesBC then" in read("lean/R16Wire.lean"), "missing size guard")
    require("tightBC s.read = false" in verifier and "s.read.restZero = false" in verifier,
            "missing minimality or padding check")
    require("PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)" in params,
            "Rust must choose smallest fitting size")
    require("compact_payload_len(payload.len())" in read("prover/crates/r3core/src/open6.rs"),
            "opening encoder does not use the padding function")
    require("compact_len_ok(pi.len())" in read("prover/prover/src/prove_b.rs"),
            "native proof length check missing")
    caps = [cap - d for d in cuts]
    for used in range(cap + 2):
        native = next((size for size in reversed(caps) if used <= size), None)
        minimal = [size for size in caps if used <= size and
                   all(size <= other or other < used for other in caps)]
        require(minimal == ([] if native is None else [native]), f"ambiguous padding at {used}")
    print("Matched claim, theorem names and compact wire lengths:", lengths)
    print(f"Checked minimal padding for used lengths 0 through {cap + 1} inclusive.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path, help="path to submissions/final")
    ap.add_argument("--bindings-only", action="store_true", help="skip reference Git hash checks")
    args = ap.parse_args()
    if not args.bindings_only:
        provenance(args.entry)
    check(args.entry)
