#!/usr/bin/env python3
"""Static projected row and short-run checks. Run python3 -IB tools/check_h19.py . from the final entry.

These are source and encoding checks. They do not execute native code or certify Lean.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

REF = "the PR 404 child claim and PR 408 terminal thresholds"
LEAN = "3a2efe85912839faa02c0320e0f810ea23841912"
BLOBS = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/crates/fs6/src/params.rs": "904d2be51c0520fe30891df0cbccefed122f94c7",
    "prover/crates/verifier/src/subdomain.rs": "2e4f1cd26093314833029272c757bb755b055c5c",
    "prover/qblob.s": "acc4eec3e21d53b0ef46b02b7b77cf6742426a66",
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
    require(len(modules) == 1014, "H19 requires exactly 1014 flat Lean modules")
    tree = bytearray()
    for path in modules:
        require(path.suffix == ".lean" and not path.stat().st_mode & 0o111, str(path))
        tree += b"100644 " + path.name.encode() + b"\0" + blob(path)
    require(digest(b"tree", tree).hex() == LEAN, f"Lean tree differs from {REF}")
    for name, expected in BLOBS.items():
        require(blob(root / name).hex() == expected, f"{name} differs from {REF}")
    print(f"Matched {len(modules)} Lean modules, claim, fixed.rs, params.rs, subdomain.rs and qblob.s to {REF}.")


def capture(pattern, source):
    hits = re.findall(pattern, source)
    require(len(hits) == 1, f"expected exactly one match for {pattern!r}")
    return hits[0]


def numbers(pattern, source):
    return [int(s) for s in capture(pattern, source).split(",") if s.strip()]


def linear(columns, x):
    """Apply a binary matrix stored as integer columns."""
    out = 0
    while x:
        bit = x & -x
        out ^= columns[bit.bit_length() - 1]
        x ^= bit
    return out


def fold(x):
    return (x & 0xffffffff) ^ (x >> 32)


def words_le(words):
    return b"".join(w.to_bytes(8, "little") for w in words)


def check_packet(lanes):
    """Check the mapping of distinct source columns to the two AVX-512 absorption blocks."""
    body = capture(r"(?s)unsafe fn fill_distinct32_packet<const STEP: usize>\(.*? \{(.*?)\n    }", lanes)
    require("STEP == 1 || STEP == 4" in body and body.count("ptr.add(l * STEP * 32") == 4,
            "incorrect leaf stride")
    wide = [(int(i), int(j)) for i, j in re.findall(r"buf\[(\d+)\] = Avx512\(c1\[(\d+)\]\);", body)]
    require(wide == list(zip(range(10, 15), (1, 3, 5, 6, 7))), "incorrect c1 packet columns")
    for dst, src in ((4, 0), (15, 2), (23, 3)):
        require(f"buf[{dst} + i] = Avx512(c{src}[i]);" in body, f"incorrect c{src} packet columns")
    require(all(line in body for line in (
        "buf[31] = pair_fold(c0[6], c0[7]);",
        "buf[32] = pair_fold(c1[0], c1[2]);",
        "_mm512_mask_blend_epi32(0xaaaa, lo, hi)",
        "let last = _mm512_xor_si512(c1[4], _mm512_srli_epi64::<32>(c1[4]));",
        "0x8000_0101_0000_0000u64",
        "buf[33] = Avx512(_mm512_mask_blend_epi32(0xaaaa, last, pad));",
    )), "folded packet columns or padding changed")


def packet(s):
    """Model one vector lane after transposing the four groups of eight words."""
    c0, c1, c2, c3 = s[:8], s[8:16], s[16:24], s[24:]
    words = c0[:6] + [c1[1], c1[3]] + c1[5:] + c2 + c3
    words += [fold(c0[6]) | (fold(c0[7]) << 32), fold(c1[0]) | (fold(c1[2]) << 32),
              fold(c1[4]) | 0x8000_0101_0000_0000]
    return words_le(words)


def subfield(read, fs):
    rs = read("prover/crates/verifier/src/subdomain.rs")
    domain = read("lean/Subfield32Domain.lean")
    gates = [(int(i), int(m, 16)) for i, m in re.findall(r"⟨(\d+),(0x[0-9a-f]+)⟩", domain)]
    require(gates and all(i < 64 and m < 2**64 and not (m >> i & 1) for i, m in gates),
            "invalid Lean shear circuit")

    def table(name):
        body = capture(r"const " + name + r": \[u64;64\] = \[([^\]]+)\]", rs)
        return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", body)]

    basis, inverse = table("BASIS"), table("INVERSE")
    undo = [int(x, 16) for x in capture(r"def inverseFold .*?#\[([^\]]+)\]", fs).split(",")]
    require((len(basis), len(inverse), len(undo)) == (64, 64, 32), "invalid subfield table sizes")
    for j in range(64):
        w = 1 << j
        for bit, mask in gates:
            if w >> bit & 1:
                w ^= mask
        require(w == basis[j] and linear(inverse, w) == 1 << j, f"basis mismatch at bit {j}")
        if j < 32:
            require(linear(undo, fold(w)) == w, f"projected word cannot be recovered at bit {j}")
    return basis, inverse, undo


def projection(read, term, params):
    """Compare the logical row, compact row, prover query and extractor slot layouts."""
    fs = read("lean/TruncatedFS.lean")
    merkle = read("prover/crates/fs6/src/merkle.rs")
    lanes = read("prover/crates/keccak256/src/lanes.rs")
    basis, inverse, undo = subfield(read, fs)
    fixed_list = capture(r"pub const FIXED: [^=]+=\s*\[([^\]]+)\]", read("prover/crates/fs6/src/fixed.rs"))
    fixed = {int(x): int(y) for x, y in re.findall(r"\((\d+), (\d+)\)", fixed_list)}
    require(fixed == {4: 0, 5: 0, 6: 0, 12: 0, 13: 0, 14: 0, 20: 1, 21: 1, 22: 1, 26: 2}, "fixed lanes")
    narrow = [35, 34, 33, 31, 29]
    dynamic = [i for i in reversed(range(42)) if i not in fixed]
    wide = [i for i in dynamic if i not in narrow]
    require(len(wide) == 27 and len(dynamic) == 32, "wrong lane partition")
    require(all(x in params for x in ("PB_L0_WORDS: usize = 46;", "PB_L0_OMIT: usize = if B_SWAP { 132 }",
                                     "PB_L0_WIRE: usize = 8 * PB_L0_WORDS - PB_L0_OMIT;")), "row geometry")
    require("matches!(lane, 29 | 31 | 33 | 34 | 35)" in merkle and
            "verifier::subdomain::contract(word)" in merkle, "wire subfield encoding")
    shifts = [int(x) for x in re.findall(r"narrow raw (\d+)", term)]
    require(shifts == [48, 52, 56, 68, 80], "wrong compact lane offsets")
    slots = numbers(r"def slots : List Nat :=\s*\[([^\]]+)\]", fs)
    require(len(slots) == 46, "wrong number of extractor slots")
    project = capture(r"(?s)def project \(b : ByteArray\).*?then(.*?)else b", fs)
    lean_ranges = [(int(a), int(b)) for a, b in re.findall(r"b.extract (\d+) (\d+)", project)]
    lean_fold = [int(i) for i in re.findall(r"fold32 b (\d+)", project)]
    rust = capture(r"(?s)pub fn leaf_query\(row: &\[u8\]\) -> \[u8; 237\] \{(.*?)\n}", merkle)
    rust_ranges = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", rust)]
    rust_fold = numbers(r"for base in \[([^\]]+)\]", rust.replace("usize", ""))
    require(rust_ranges == lean_ranges and rust_fold == lean_fold == [8 * (45 - i) for i in narrow],
            "prover and Lean query offsets disagree")
    require("out[236] = 1;" in rust and "row[base + j] ^ row[base + j + 4]" in rust and
            "⟨#[1]⟩" in project, "wrong projected query tag or XOR")
    packed = capture(r"(?s)pub fn distinct_query_237\(.*? \{(.*?)\n}", lanes)
    indices = numbers(r"for &idx in &\[([^\]]+)\]", packed.replace("usize", ""))
    require(indices == [dynamic.index(i) for i in narrow] and "q[236] = 1;" in packed,
            "distinct row folding indices or tag disagree")
    require(all(x in packed for x in ("&s[..6]", "put_wide(s[9])", "put_wide(s[11])",
                                      "&s[13..32]", "fold32(s[idx])")), "distinct wide slots disagree")
    check_packet(lanes)

    # Fixed words depend on position. Distinct markers exercise their placement independently
    # of the polynomial evaluation, which is outside this static check.
    markers = [0x1111111111111111 * i for i in (1, 2, 3)]

    def row_test(wire):
        raw = wire
        for at in reversed(shifts):
            w = linear(basis, int.from_bytes(wire[at:at+4], "little"))
            raw = raw[:at] + w.to_bytes(8, "little") + raw[at+4:]
        s = [int.from_bytes(raw[j:j+8], "little") for j in range(0, 256, 8)]
        values = dict(zip(dynamic, s))
        values.update({i: markers[k] for i, k in fixed.items()})
        words = [values.get(i, 0) for i in reversed(range(46))]
        row = words_le(words)
        encoded = b"".join(linear(inverse, values[i]).to_bytes(4, "little") if i in narrow
                           else values[i].to_bytes(8, "little") for i in dynamic)
        require(encoded == wire and len(row) == 368, "subfield wire round trip")
        query = b"".join(row[a:b] for a, b in lean_ranges)
        query += bytes(row[t+j] ^ row[t+j+4] for t in lean_fold for j in range(4)) + b"\x01"
        distinct = words_le(s[:6] + [s[9], s[11]] + s[13:])
        distinct += b"".join(fold(s[i]).to_bytes(4, "little") for i in indices) + b"\x01"
        require(query == distinct and len(query) == 237, "projected query mismatch")
        # The omitted 32-byte key plus the query and Keccak padding fill two rate blocks.
        require(packet(s) == query + b"\x01\x00\x80" and len(query) + 32 + 3 == 2 * 136,
                "projected AVX-512 packet or Keccak padding mismatch")
        regs = [0] * 57
        regs[1:28] = [int.from_bytes(query[j:j+8], "little") for j in range(0, 216, 8)]
        regs[48:51] = markers
        regs[51:56] = [linear(undo, int.from_bytes(query[j:j+4], "little")) for j in range(216, 236, 4)]
        require([regs[j] for j in slots] == words, "extractor did not reconstruct logical row")

    row_test(bytes(236))
    row_test(bytes([255]) * 236)
    for bit in range(236 * 8):
        row_test((1 << bit).to_bytes(236, "little"))
    for k in range(64):
        row_test(hashlib.shake_256(b"wave55" + bytes([k])).digest(236))
    print("Checked 64 basis vectors and 1,954 rows, including every wire bit, projection, packets and slot recovery.")


def check_bindings(read, report=print):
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
    require(cap == 58424 and short == 14696, "unexpected H19 front or payload capacity")
    require("abbrev shortFrontBytes : Nat := 14696" in read("lean/ShortFrontBDef.lean"),
            "front width mismatch")
    require("(true, true) => 58_424," in params, "unexpected Rust payload capacity")
    pattern = r"def cutsBC : List Nat := \[([^\]]+)\]"
    cuts = numbers(pattern, term)
    require(cuts == sorted(set(cuts)) and cuts[0] == 0 and cuts[-1] < cap, "invalid cuts")
    require("def cutsBC : List Nat := H19.cutsBC" in verifier and
            "def payloadBytes : Nat := H19.payloadBytes" in verifier, "missing H19 capacity or cuts")
    require(cuts == numbers(r"pub const PB_COMPACT_CUTS: .*if B_VARLEN \{ &\[([^\]]+)\]", params),
            "Rust and Lean cut lists disagree")
    lengths = [short + cap - d for d in cuts]
    require(lengths == [73120, 72980, 72896, 72812, 72728, 72644, 72560, 72476, 72392],
            "unexpected short-run proof lengths")
    require(lengths == numbers(r"theorem sizes : sizesBC = \[([^\]]+)\]", term), "wrong size lemma")
    per_len, fixed = (int(x) for x in re.search(
        r"theorem sizeIR_frontAllBC_eq : sizeIR frontAllBC = (\d+) \* sizesBC.length \+ (\d+)", cert).groups())
    require("cost frontAllBC t ≤ 42 * sizesBC.length + " in cert and
            int(capture(r"sizeIR frontAllBC = (\d+)", read("lean/R15Union.lean"))) == per_len * len(cuts) + fixed,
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
    require(size + headroom == 2**20 and size == 1023955, "wrong extractor headroom")
    report(f"Extractor uses {size:,} instructions with {headroom:,} remaining.")
    require("if π.size ∈ sizesBC then" in read("lean/R16Wire.lean"), "missing size guard")
    require("tightBC s.read = false" in verifier and "s.read.restZero = false" in verifier,
            "missing minimality or padding check")
    require("PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)" in params,
            "Rust must choose smallest fitting size")
    opening = read("prover/crates/r3core/src/open6.rs")
    require("compact_payload_len(payload.len())" in opening and "payload.resize(len, 0);" in opening,
            "missing minimal length selection or zero padding")
    require("let search_cap = if payload_cap == fs6::params::PB_COMPACT_PAYLOAD && payload_cap == 58_424 {"
            in opening, "missing terminal search guard")
    reserve = int(capture(r"payload_cap - (\d+)\s*\} else \{\s*payload_cap", opening))
    require(reserve == 0 and "Some((&mut payload, search_cap))" in opening and
            "assert!(len <= search_cap," in opening, "missing terminal search budget or bound")
    limit = cap - reserve
    require(short + limit == 73120 and limit == max(x - short for x in lengths if x < 73121),
            "wrong constrained search cap")
    require("compact_len_ok(pi.len())" in read("prover/prover/src/prove_b.rs"),
            "native proof length check missing")
    caps = [cap - d for d in cuts]
    for used in range(cap + 2):
        native = next((size for size in reversed(caps) if used <= size), None)
        minimal = [size for size in caps if used <= size and
                   all(size <= other or other < used for other in caps)]
        require(minimal == ([] if native is None else [native]), f"ambiguous padding at {used}")
        if used <= limit:
            require(short + native in (72392, 72476, 72560, 72644, 72728, 72812, 72896, 72980, 73120), f"unexpected constrained length at {used}")
    report(f"Matched claim, theorem names and compact wire lengths: {lengths}")
    report(f"Checked minimal padding for used lengths 0 through {cap + 1} inclusive.")
    projection(read, term, params)


def test_rejections(read):
    """Change one source fragment at a time, entirely in memory, without provenance checks."""
    cases = [
        ("open6.rs", "payload_cap - 0\n", "payload_cap - 57\n", "missing terminal search budget"),
        ("open6.rs", "payload.resize(len, 0);", "payload.resize(len, 1);", "zero padding"),
        ("R15Terminal.lean", "narrow raw 52", "narrow raw 53", "wrong compact lane offsets"),
        ("merkle.rs", "out[236] = 1;", "out[236] = 0;", "wrong projected query tag"),
        ("lanes.rs", "buf[10] = Avx512(c1[1]);", "buf[10] = Avx512(c1[2]);", "incorrect c1 packet columns"),
        ("lanes.rs", "0x8000_0101_0000_0000u64", "0x8000_0201_0000_0000u64", "padding changed"),
        ("Solution.lean", "Wire.run p.flag", "Wire.run false", "missing Solution.lean binding"),
        ("R15Linked.lean", "machine.body.size = 1023955", "machine.body.size = 1023954", "wrong extractor headroom"),
    ]
    for filename, old, new, message in cases:
        def changed(path):
            source = read(path)
            return source.replace(old, new) if Path(path).name == filename else source

        try:
            check_bindings(changed, report=lambda _: None)
        except ValueError as exc:
            require(message in str(exc), f"unexpected failure in {filename}: {exc}")
        else:
            raise ValueError(f"accepted changed {filename} containing {new!r}")
    print(f"Rejected all {len(cases)} deliberately altered source bindings.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path, help="path to submissions/final")
    ap.add_argument("--bindings-only", action="store_true", help="skip reference Git hash checks")
    ap.add_argument("--self-test", action="store_true", help="also test rejection of changed source fragments")
    args = ap.parse_args()

    def read(path):
        return (args.entry / path).read_text(encoding="utf-8")

    if not args.bindings_only:
        provenance(args.entry)
    check_bindings(read)
    if args.self_test:
        test_rejections(read)
