#!/usr/bin/env python3
"""Check H19's four narrow lanes, 30-bit query nonces and constrained opening policy.

Use python3 -IB tools/check_h19.py . --self-test inside submissions/final.
This script models the encoding. It does not certify Lean or execute the prover.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

REF = "0c77c33ccc881971a68a5ab5e0f292e41e961ad6"
BASE_TREE = "e4dc3c429a1b7bc99343119b76032d0215a6fce0"
LEAN = "8cf31228945185398f530f887a99ad209af6d330"
BASE_MODULES = {
    "CompactBVerify.lean": "9bfd11904a70facb6eed0a85f920e749a8324c9d",
    "R15Terminal.lean": "148629fe66e479bca4f0032e710d2491e2ec4b48",
    "ShortFrontBDef.lean": "e7e1a76c2f7ee93ffee884f8a0a94a25f12c3b3d",
}
BLOBS = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/crates/fs6/src/merkle.rs": "08349e7c962a97a95974d6325f0b259e0d3f063c",
    "prover/crates/fs6/src/params.rs": "4b52f7c8ec40ef911a313fddd4130c93515e6dd9",
    "prover/crates/fs6/src/diet.rs": "e190f36d60d3f8de82ec9e88c1c7df8a7a75a2a3",
    "prover/qblob.s": "f46cceed4cd0931db41193557dfb63a8a3136550",
}
OLD_CUTS = [0, 57, 114, 200, 257, 314, 371, 456, 542, 656]
CUTS = [0, 399, 428, 456, 485, 513, 542, 599, 656, 770]
SELECTED = [72853, 72967, 73024, 73081, 73110, 73138, 73167, 73195, 73224]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(kind, payload):
    return hashlib.sha1(kind + b" " + str(len(payload)).encode() + b"\0" + payload).digest()


def blob(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return digest(b"blob", path.read_bytes())


def original_module(name, content):
    """Undo only the expected edits, then demand byte identity with the parent."""
    if name == "ShortFrontBDef.lean":
        for new, old in (("14,764", "14,767"), ("14764", "14767"), ("196 B", "199 B"),
                         ("1,567", "1,591"), ("1567", "1591"),
                         ("1,615", "1,639"), ("1615", "1639")):
            content = content.replace(new, old)
        require(content.count("(3, 30)") == 3, "expected exactly three new query widths")
        for old in (34, 36, 44):
            content = content.replace("(3, 30)", f"(3, {old})", 1)
    elif name == "CompactBVerify.lean":
        content = content.replace(str(CUTS), str(OLD_CUTS))
        content = content.replace("73,623", "73,626").replace("72,853", "72,970")
    elif name == "R15Terminal.lean":
        def compact(values):
            return ",".join(str(v) for v in values)
        content = content.replace("14764", "14767").replace(compact(CUTS), compact(OLD_CUTS))
        content = content.replace(compact(73623 - d for d in CUTS), compact(73626 - d for d in OLD_CUTS))
    old_hash = digest(b"blob", content.encode())
    require(old_hash.hex() == BASE_MODULES[name], f"unaccounted changes in {name}")
    return old_hash


def provenance(root):
    modules = sorted((root / "lean").iterdir(), key=lambda f: f.name.encode())
    require(len(modules) == 1024, "H19 requires exactly 1024 flat Lean modules")
    tree, parent = bytearray(), bytearray()
    for path in modules:
        require(path.suffix == ".lean" and not path.stat().st_mode & 0o111, str(path))
        prefix = b"100644 " + path.name.encode() + b"\0"
        file_hash = blob(path)
        tree += prefix + file_hash
        if path.name in BASE_MODULES:
            file_hash = original_module(path.name, path.read_bytes().decode())
        parent += prefix + file_hash
    require(digest(b"tree", parent).hex() == BASE_TREE, f"cannot reproduce the Lean tree of {REF}")
    require(digest(b"tree", tree).hex() == LEAN, "wrong 30-bit Lean tree")
    for name, expected in BLOBS.items():
        require(blob(root / name).hex() == expected, f"unexpected file digest for {name}")
    verified = ", ".join(Path(f).name for f in BLOBS)
    print(f"Matched {len(modules)} Lean modules and {verified}.")
    print(f"Reversing the front and cut changes in three modules recovers the exact Lean tree of {REF}.")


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


def check_front(read, short, params, report):
    """Compare the diet.rs stream order with the individual Lean extraction slots."""
    lean = read("lean/ShortFrontBDef.lean")
    rust = read("prover/crates/fs6/src/diet.rs")
    for key, value in (("shortFrontBytes", short), ("wireDataEndB", 14568), ("wireDataWordsB", 1820),
                       ("wireMainNonceBitsB", 1567), ("wireNonceBitsB", 1615), ("wirePadBitsB", 1)):
        require(f"abbrev {key} : Nat := {value}" in lean, f"wrong front constant {key}")
    require("let query_bits = if B_SWAP { 30 }" in params and
            "d += query_bits - wire_nonce_bits(gq0[i], Some(i));" in params,
            "incorrect nonce schedule adjustment")
    require(re.search(r"if n\.query && crate::params::B_SWAP \{\s*30\s*\}", rust)
            and "WIRE_HDR_NONCE_BITS: usize = 48;" in rust
            and "assert!(b >= 64 || v >> b == 0," in rust
            and "assert!(bit + b <= main_bits," in rust, "wrong nonce field or missing overflow check")
    body = capture(r"def frontSpec : Array \(Nat × Nat\) := #\[([^]]+)\]", lean)
    spec = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", body)]
    data_words = nonce_bits = logical = 0
    slots = []
    for tag, arg in spec:
        if tag == 0:
            data_words += arg
        elif tag == 3:
            physical = 14568 * 8 + nonce_bits if nonce_bits < 1567 else 8 + nonce_bits - 1567
            require(not (nonce_bits < 1567 < nonce_bits + arg), "nonce crosses header boundary")
            slots.append((logical, physical, arg))
            nonce_bits += arg
        logical += arg if tag in (0, 1) else 1
    require((logical, data_words, len(slots), nonce_bits) == (2065, 1820, 237, 1615),
            "wrong logical front or nonce counts")
    require([(k, pos) for k, pos, n in slots if n == 30] ==
            [(1402, 117877), (1456, 117971), (2024, 118081)], "wrong query nonce slots")
    require([n for _, pos, n in slots if pos < 64] == [6] * 8 and
            sum(pos % 64 == 0 for _, pos, _ in slots) == 7, "header layout or alignment changed")
    require(short * 8 == 14568 * 8 + 1567 + 1, "wrong padding bit position")

    # Build the Rust packing stream independently of the computed slot offsets.
    # Check maximum values, every single bit and a nonuniform full pattern.
    def round_trip(bits):
        main = bits & ((1 << 1567) - 1)
        tail = bits >> 1567
        header = b"\x53" + tail.to_bytes(6, "little") + b"\x03"
        stream = main.to_bytes(196, "little")
        require(stream[-1] < 128, "nonzero padding")
        for _, pos, width in slots:
            if pos < 64:
                data, local = header, pos
            else:
                data, local = stream, pos - 8 * 14568
            word = int.from_bytes(data[local // 8:local // 8 + 8], "little")
            mask = (1 << width) - 1
            require(((word >> (local % 8)) & mask) == (bits & mask), "nonce bit round trip failed")
            bits >>= width
        require(bits == 0, "nonce bits left after decoding")

    for i in range(1615):
        round_trip(1 << i)
    round_trip((1 << 1615) - 1)
    round_trip(int.from_bytes(hashlib.shake_256(b"nonce fields").digest(202), "little") >> 1)
    report("Checked all 1,615 nonce bits, the 48-bit header tail, one padding bit and three 30-bit queries.")


def check_policy(opening, cap, short, lengths):
    budget = capture(r"(?s)fn compact_level_budget\(.*?\{(.*?)\n}", opening)
    reserve = int(capture(r"let rem = rem\.saturating_sub\((\d+)\);", budget))
    require(reserve == 399, "wrong opening reserve")
    require("Some((&mut payload, payload_cap))" in opening, "encoder must keep full payload capacity")
    rem = r"let rem = cap\.saturating_sub\(payload\.len\(\)\);\s*let \(target, max_tries\) = compact_level_budget\(i, n_levels, rem\);"
    require(len(re.findall(rem, opening)) == 2, "both level paths must use cumulative payload length")
    require("compact_payload_len(payload.len())" in opening and "payload.resize(len, 0);" in opening,
            "opening encoder must choose a canonical size and pad with zeros")
    guard = capture(r"if payload_cap == fs6::params::PB_COMPACT_PAYLOAD \{\s*"
                    r"(assert!\(len <= [0-9_]+),", opening)
    limit = int(guard.split()[-1])
    allowed = sorted(length - short for length in lengths if length - short <= limit)
    require(limit == cap - reserve == 58460 and [short + x for x in allowed] == SELECTED,
            "incorrect constrained payload sizes")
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
    require(cap == 58859 and short == 14764, "unexpected H19 front or payload capacity")
    require("(true, true) => 58_859," in params, "unexpected Rust payload capacity")
    require("def payloadBytes : Nat := H19.payloadBytes" in verifier, "verifier capacity mismatch")
    pattern = r"def cutsBC : List Nat := \[([^\]]+)\]"
    cuts = numbers(pattern, term)
    require(cuts == CUTS and cuts == sorted(set(cuts)) and cuts[0] == 0 and cuts[-1] < cap, "invalid cuts")
    require(cuts == numbers(pattern, verifier), "Lean cut lists disagree")
    require(cuts == numbers(r"pub const PB_COMPACT_CUTS: .*if B_VARLEN \{ &\[([^\]]+)\]", params),
            "Rust and Lean cut lists disagree")
    lengths = [short + cap - d for d in cuts]
    require(lengths == [73623] + SELECTED[::-1], "unexpected certified proof sizes")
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
        require((native in allowed) == (used <= 58460), f"incorrect opening guard at {used}")
    report(f"Matched claim, theorem names and compact wire lengths {lengths}.")
    report(f"Checked minimal padding for used lengths 0 through {cap + 1} and selected sizes {SELECTED}.")
    check_rows(read, term, verifier, params, report)
    check_front(read, short, params, report)


def test_rejections(read):
    cases = [
        ("open6.rs", "saturating_sub(399)", "saturating_sub(398)", "wrong opening reserve"),
        ("open6.rs", "len <= 58_460", "len <= 58_461", "incorrect constrained"),
        ("open6.rs", "payload.resize(len, 0);", "payload.resize(len, 1);", "pad with zeros"),
        ("Solution.lean", "Wire.run p.flag", "Wire.run false", "missing Solution.lean binding"),
        ("R15Terminal.lean", "narrow raw 60", "narrow raw 61", "wrong offsets"),
        ("R15Terminal.lean", "payloadBytes : Nat := 58859", "payloadBytes : Nat := 58860", "unexpected H19"),
        ("merkle.rs", "29 | 31 | 33 | 34", "29 | 31 | 33", "wrong set of compressed lanes"),
        ("params.rs", "B_SWAP { 128 }", "B_SWAP { 124 }", "row width disagreement"),
        ("params.rs", "B_SWAP { 30 }", "B_SWAP { 31 }", "incorrect nonce schedule"),
        ("ShortFrontBDef.lean", "(3, 30)", "(3, 31)", "nonce crosses header boundary"),
        ("ShortFrontBDef.lean", "wireMainNonceBitsB : Nat := 1567", "wireMainNonceBitsB : Nat := 1568",
         "wrong front constant"),
        ("diet.rs", "v >> b == 0", "v >> b == 1", "missing overflow check"),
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
    for name in BASE_MODULES:
        try:
            original_module(name, read("lean/" + name) + "\n")
        except ValueError as exc:
            require("unaccounted changes" in str(exc), f"unexpected provenance failure in {name}")
        else:
            raise ValueError(f"unexpected edit escaped the reverse check for {name}")
    print(f"Rejected {len(cases)} altered source bindings and {len(BASE_MODULES)} extra Lean edits in memory.")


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
