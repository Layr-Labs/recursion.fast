#!/usr/bin/env python3
"""Check H19's four narrow lanes, certificate provenance and constrained opening policy.

Use python3 -IB tools/check_h19.py . --self-test inside submissions/final.
This script models the encoding. It does not certify Lean or execute the prover.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

REF = "0c77c33ccc881971a68a5ab5e0f292e41e961ad6"
LEAN = "e4dc3c429a1b7bc99343119b76032d0215a6fce0"
BLOBS = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/crates/fs6/src/merkle.rs": "08349e7c962a97a95974d6325f0b259e0d3f063c",
    "prover/crates/fs6/src/params.rs": "f3e0fbb53e7f3083df9ddf9a96b5d1e078a93fb4",
    "prover/qblob.s": "f46cceed4cd0931db41193557dfb63a8a3136550",
}
SELECTED = [72970, 73084, 73170]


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
    verified = ", ".join(Path(f).name for f in BLOBS)
    print(f"Matched {len(modules)} Lean modules and {verified} to {REF}.")


def capture(pattern, source):
    hits = re.findall(pattern, source)
    require(len(hits) == 1, f"expected exactly one match for {pattern!r}")
    return hits[0]


def numbers(pattern, source):
    return [int(s) for s in capture(pattern, source).split(",") if s.strip()]


def map_bits(columns, word):
    """Apply a binary linear map to a word in little-endian bit order."""
    value = 0
    for bit in range(word.bit_length()):
        if word & (1 << bit):
            value ^= columns[bit]
    return value


def check_rows(read, term, verifier, params, report):
    domain = read("lean/Subfield32Domain.lean")
    source = read("prover/crates/verifier/src/subdomain.rs")
    basis = numbers_hex(r"def coordinates : Array Nat := #\[([^]]+)\]", domain)
    forward = numbers_hex(r"const BASIS: \[u64;64\] = \[([^]]+)\]", source)
    inverse = numbers_hex(r"const INVERSE: \[u64;64\] = \[([^]]+)\]", source)
    require(basis == forward and len(forward) == len(inverse) == 64, "subfield tables disagree")
    require("encode (2^i.val) = coordinates[i.val]!" in domain, "missing coordinate theorem")
    for i, value in enumerate(basis):
        require(map_bits(inverse, value) == 1 << i, f"subfield contraction failed at bit {i}")

    fixed_rs = read("prover/crates/fs6/src/fixed.rs")
    fixed_table = capture(r"pub const FIXED: [^=]+=\s*\[([^]]+)\]", fixed_rs)
    fixed = {int(i): int(v) for i, v in re.findall(r"\((\d+), (\d+)\)", fixed_table)}
    merkle = read("prover/crates/fs6/src/merkle.rs")
    narrow = [int(i) for i in capture(r"matches!\(lane, ([\d |]+)\)", merkle).split("|")]
    require(narrow == [29, 31, 33, 34], "wrong set of compressed lanes")
    require("for lane in (0..42).rev()" in merkle and "let start = 8 * (45 - lane);" in merkle
            and "verifier::subdomain::contract(word)" in merkle and "fixed::offset(p)" not in merkle
            and "tr.push((row_map[&p].clone()," in merkle, "unexpected row encoding or trace")
    require("PB_L0_WORDS: usize = 46;" in params and "PB_L0_OMIT: usize = if B_SWAP { 128 }" in params
            and "PB_L0_WIRE: usize = 8 * PB_L0_WORDS - PB_L0_OMIT;" in params
            and "⟨128, H19.L2Recover.recoverSponge⟩" in verifier, "row width disagreement")
    offsets = [int(t) for t in re.findall(r"narrow raw (\d+)", term)]
    require(offsets == [56, 60, 72, 84], "wrong offsets for four subfield words")
    require("(h : r.size = 240) : (expandRows r).size = 256" in term and
            "(h : raw.size = 240) :" in term and "(recoverSponge pos raw).size = 368" in term,
            "missing row size theorems")

    # Use distinct placeholders for the three position-dependent values. This tests
    # lane placement independently of how the fixed polynomials are evaluated.
    first, middle, last = (bytes([x]) * 8 for x in (17, 34, 51))
    constants = (first, middle, last)
    for sample in range(-2, 240 * 8 + 64):
        if sample < 0:
            wire = bytes([255 if sample == -1 else 0]) * 240
        elif sample < 240 * 8:
            wire = (1 << sample).to_bytes(240, "little")
        else:
            wire = hashlib.shake_256(sample.to_bytes(2, "little")).digest(240)
        # Lean expands the four coordinates and restores the missing words.
        r = wire
        for j in offsets[::-1]:
            x = int.from_bytes(wire[j:j+4], "little")
            r = r[:j] + map_bits(basis, x).to_bytes(8, "little") + r[j+4:]
        row = (bytes(32) + r[:120] + last + r[120:144] + middle * 3 + r[144:184]
               + first * 3 + r[184:224] + first * 3 + r[224:])
        require(len(row) == 368 and row[:32] == bytes(32), "bad authenticated row")
        # Follow Rust's descending lane loop, skipping the fixed values.
        encoded = bytearray()
        for lane in range(41, -1, -1):
            j = (45 - lane) * 8
            raw = row[j:j+8]
            if lane in fixed:
                require(raw == constants[fixed[lane]], "fixed lane placement mismatch")
            elif lane in narrow:
                code = map_bits(inverse, int.from_bytes(raw, "little"))
                require(code < 2**32, "coordinate does not fit the wire")
                encoded.extend(code.to_bytes(4, "little"))
            else:
                encoded.extend(raw)
        require(encoded == wire, f"wire round trip failed for row {sample}")
    report("Checked 64 field coordinates and 1,986 four-lane wire rows, including every bit position.")


def numbers_hex(pattern, source):
    return [int(x, 16) for x in capture(pattern, source).split(",") if x.strip()]


def check_policy(opening, cap, short, lengths):
    budget = capture(r"(?s)fn compact_level_budget\(.*?\{(.*?)\n}", opening)
    reserve = int(capture(r"let rem = rem.saturating_sub\((\d+)\);", budget))
    require(reserve == 456, "wrong opening reserve")
    require("Some((&mut payload, payload_cap))" in opening, "encoder must keep full payload capacity")
    rem = r"let rem = cap\.saturating_sub\(payload\.len\(\)\);\s*let \(target, max_tries\) = compact_level_budget\(i, n_levels, rem\);"
    require(len(re.findall(rem, opening)) == 2, "both level paths must use cumulative payload length")
    require("compact_payload_len(payload.len())" in opening and "payload.resize(len, 0);" in opening,
            "opening encoder must choose a canonical size and pad with zeros")
    guard = capture(r"(?s)if payload_cap == fs6::params::PB_COMPACT_PAYLOAD \{\s*"
                    r"assert!\(\s*matches!\(len, ([0-9_ |]+)\)", opening)
    allowed = [int(t) for t in guard.split("|")]
    require([short + x for x in allowed] == SELECTED and max(allowed) == cap - reserve
            and SELECTED == sorted(lengths[-3:]), "incorrect constrained payload sizes")
    require(opening.index("compact_payload_len(payload.len())") < opening.index(guard)
            < opening.index("payload.resize(len, 0);"), "guard must precede zero padding")
    return allowed


def check(read, report=print):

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
    require(cap == 58859 and short == 14767, "unexpected H19 front or payload capacity")
    require("abbrev shortFrontBytes : Nat := 14767" in read("lean/ShortFrontBDef.lean"),
            "front width mismatch")
    require("(true, true) => 58_859," in params, "unexpected Rust payload capacity")
    require("def payloadBytes : Nat := H19.payloadBytes" in verifier, "verifier capacity mismatch")
    pattern = r"def cutsBC : List Nat := \[([^\]]+)\]"
    cuts = numbers(pattern, term)
    require(cuts == sorted(set(cuts)) and cuts[0] == 0 and cuts[-1] < cap, "invalid cuts")
    require(cuts == numbers(pattern, verifier), "Lean cut lists disagree")
    require(cuts == numbers(r"pub const PB_COMPACT_CUTS: .*if B_VARLEN \{ &\[([^\]]+)\]", params),
            "Rust and Lean cut lists disagree")
    lengths = [short + cap - d for d in cuts]
    require(lengths == [73626, 73569, 73512, 73426, 73369, 73312, 73255, 73170, 73084, 72970],
            "unexpected certified proof sizes")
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
    report(f"Extractor uses {size:,} instructions with {headroom:,} remaining.")
    require("if π.size ∈ sizesBC then" in read("lean/R16Wire.lean"), "missing size guard")
    require("tightBC s.read = false" in verifier and "s.read.restZero = false" in verifier,
            "missing minimality or padding check")
    require("PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)" in params,
            "Rust must choose smallest fitting size")
    allowed = check_policy(read("prover/crates/r3core/src/open6.rs"), cap, short, lengths)
    require("compact_len_ok(pi.len())" in read("prover/prover/src/prove_b.rs"),
            "native proof length check missing")
    caps = [cap - d for d in cuts]
    for used in range(cap + 2):
        native = next((size for size in reversed(caps) if used <= size), None)
        minimal = [size for size in caps if used <= size and
                   all(size <= other or other < used for other in caps)]
        require(minimal == ([] if native is None else [native]), f"ambiguous padding at {used}")
        require((native in allowed) == (used <= 58403), f"incorrect opening guard at {used}")
    report(f"Matched claim, theorem names and compact wire lengths {lengths}.")
    report(f"Checked minimal padding for used lengths 0 through {cap + 1} and selected sizes {SELECTED}.")
    check_rows(read, term, verifier, params, report)


def test_rejections(read):
    cases = [
        ("open6.rs", "saturating_sub(456)", "saturating_sub(455)", "wrong opening reserve"),
        ("open6.rs", "58_203 | 58_317 | 58_403", "58_203 | 58_317 | 58_404", "incorrect constrained"),
        ("open6.rs", "payload.resize(len, 0);", "payload.resize(len, 1);", "pad with zeros"),
        ("Solution.lean", "Wire.run p.flag", "Wire.run false", "missing Solution.lean binding"),
        ("R15Terminal.lean", "narrow raw 60", "narrow raw 61", "wrong offsets"),
        ("R15Terminal.lean", "payloadBytes : Nat := 58859", "payloadBytes : Nat := 58860", "unexpected H19"),
        ("merkle.rs", "29 | 31 | 33 | 34", "29 | 31 | 33", "wrong set of compressed lanes"),
        ("params.rs", "B_SWAP { 128 }", "B_SWAP { 124 }", "row width disagreement"),
    ]
    for filename, before, after, expected in cases:
        def altered(path):
            original = read(path)
            return original.replace(before, after) if Path(path).name == filename else original

        try:
            check(altered, report=lambda _: None)
        except ValueError as exc:
            require(expected in str(exc), f"unexpected result for {filename}: {exc}")
        else:
            raise ValueError(f"missed altered binding in {filename}: {after}")
    print(f"Rejected {len(cases)} altered source bindings in memory.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path, help="path to submissions/final")
    ap.add_argument("--bindings-only", action="store_true", help="skip reference Git hash checks")
    ap.add_argument("--self-test", action="store_true", help="exercise rejection of altered source bindings")
    args = ap.parse_args()

    def read(path):
        return (args.entry / path).read_text(encoding="utf-8")

    if not args.bindings_only:
        provenance(args.entry)
    check(read)
    if args.self_test:
        test_rejections(read)
