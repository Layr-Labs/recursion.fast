#!/usr/bin/env python3
"""Audit the H19 projected terminal from a source snapshot.

Run python3 -IB tools/check_projected.py . --self-test from submissions/final.
No Git checkout or network is required. Run opening_policy.py separately for
the fitted numeric stops. This check does not execute the verifier or prover.
"""
import argparse
import hashlib
import json
import re
from bisect import bisect_left
from pathlib import Path


PR328 = "6c6e1b669692c132aa98381ef40e6e4c66159d8c"
LEAN_TREE = "2f48e33fd2f947af7ebc85ecd805e7df64553e5e"
OPEN = "prover/crates/r3core/src/open6.rs"
KAT = "prover/crates/fs6/src/kat.rs"
SHORT_RUN_FILES = {
    "prover/crates/fs6/src/diet.rs": "96fb760d90063dc0c46398b58f1e7c542772fcaa",
    "prover/crates/fs6/src/params.rs": "faeca32507f0be769892354216fcaf0481f80f46",
    "prover/crates/fs6/src/lib.rs": "411dd3e7a0c91f5ff433ed54c0ab9b9f50721e59",
    "prover/crates/fs6/src/transcript.rs": "d5f5bbfc4d499fc91c862ffcb0639fe499aa8259",
    "prover/crates/r3sponge/src/prove.rs": "0155189dd1d1d4f192abe4191a0a79b81509b761",
    "prover/crates/fiat_shamir_prover/src/transcript.rs": "3a3c6226f95d243266c84176426101fe4ae2de8f",
}
PR328_FILES = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/qblob.s": "f46cceed4cd0931db41193557dfb63a8a3136550",
    "prover/crates/fs6/src/codec.rs": "adfc91a9ff0da42ba0eb7acb93dac4b3c46d1ad1",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/crates/fs6/src/merkle.rs": "ffd1666f93c852ad6ccddb9fa2bc670446a902aa",
    "prover/crates/fs6/src/oracle.rs": "01e84bff1986238bd8e6529165b29d52177b3a0f",
    "prover/crates/fs6/src/schedule.rs": "5286077a998fc6778b23da5c75242ac40771fc0b",
    "prover/crates/keccak256/src/lib.rs": "40ffe00541e8189d724248615fe2a78e57f0f22a",
    "prover/crates/keccak256/src/positions.rs": "43515431330d305a984779ffae9913e020fdde47",
    "prover/crates/keccak256/src/single_avx512.rs": "8bc98f5bdcc0d2edffbd50c984fa466a345ee63b",
    "prover/crates/r3core/src/layout.rs": "769c156a0a7fcd8a1cf4d9e9fee202c4a760eade",
    "prover/crates/verifier/src/subdomain.rs": "2e4f1cd26093314833029272c757bb755b055c5c",
    "prover/tools/refv/src/merkle.rs": "aa3a2db4da1cfca7737f73f2188e5ebac5c9ee37",
}
# Derived from the PR 328 leaf loader and window reducer. Only the processing
# order of independent queries changes. Test against scalar keyed Keccak.
QUARTET_FILES = {
    "prover/crates/keccak256/src/lanes.rs": "bbd2d3c4c125592f6aaace77370d3c6ee699fed2",
    "prover/crates/keccak256/src/lanes/window.rs": "4d6a689ebc435672c256140b209dd39c21337879",
    "prover/crates/keccak256/tests/quartet.rs": "dd93586084af6abfb551952887bfedc8e9e048dc",
}
# Retained from the local projection branch at b807a88.
LOCAL_FILES = {
    "prover/prover/src/prove6.rs": "e01b06a81d917c2dcb1a29d329aed243d7bc629a",
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def git_id(data, kind=b"blob"):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def read_file(root, relative):
    p = root
    for part in Path(relative).parts:
        p = p / part
        check(not p.is_symlink(), f"symlink at {p}")
    check(p.is_file() and not p.stat().st_mode & 0o111, f"expected a regular 100644 file at {p}")
    return p.read_bytes()


def check_lean(root):
    directory = root / "lean"
    check(directory.is_dir() and not directory.is_symlink(), "missing Lean directory")
    files = sorted(directory.iterdir(), key=lambda p: p.name.encode())
    check(len(files) == 1024 and all(p.suffix == ".lean" for p in files), "unexpected Lean file set")
    tree = b"".join(b"100644 " + p.name.encode() + b"\0" + git_id(read_file(directory, p.name)) for p in files)
    check(git_id(tree, b"tree").hex() == LEAN_TREE, "Lean tree differs from checked selector snapshot")


def one(rx, text):
    matches = re.findall(rx, text)
    check(len(matches) == 1, f"expected a unique source binding for {rx!r}")
    return matches[0]


def check_opening(data):
    # Check the new basis computation, then reconstruct its exact scalar call
    # before applying both of the historical opening hashes.
    start = data.index(b"/// The 128 coefficients scale")
    stop = data.index(b"fn terms6_where_for(", start)
    check(hashlib.sha256(data[start:stop]).hexdigest() == "fa2150a2eceed09d351ba36dd9f0d5e1672d01da585ef6f9ae12de865a1c0590",
          "unexpected Frobenius weights implementation")
    data = data[:start] + data[stop:]
    ring = b"                let weights: [F128; DEGREE_E] = ring_basis_weights(&coef, scale);"
    check(data.count(ring) == 1, "Frobenius weight call")
    data = data.replace(ring, b"                let weights: [F128; DEGREE_E] =\n"
                              b"                    std::array::from_fn(|w| scale * RingMap::apply(&coef, pcs::open6::coordinate_basis(w)));")
    # Undo just the packed 28-word child stride before checking the
    # parent. All other commitment code must match its original source.
    packed = (b"        // Commit all 28 child columns, omitting four internal zero pads.\n"
              b"        // The authenticated bytes and column order are identical.\n"
              b"        let rw8 = if *sh == fs6::params::P17S { 28 } else { sh.lanes.next_multiple_of(8) };")
    check(data.count(packed) == 1, "packed child stride")
    data = data.replace(packed, b"        let rw8 = sh.lanes.next_multiple_of(8);")
    # PR 328, omitting lines 1546..1609 inclusive. This preserves the
    # commitment and all code after the three application-specific cutoffs.
    begin = data.index(b"/// Compact Shape-B opening (")
    tables = data.index(b"        const L1: &[(usize, usize)] = &[", begin)
    end = data.index(b"        let (runs, tries) = if i == 1", tables)
    check(git_id(data[:begin] + data[end:]).hex() == "58cbd52e613269b009e0778d220065822107dc69",
          "open6.rs outside the opening policy differs from PR 328")
    # Selector search, omitting only the fitted threshold tables. This pins the
    # reservation, its application, failure guard and zero padding as well.
    check(git_id(data[:tables] + data[end:]).hex() == "11b5e994b5bbb7cc800ca92d3f0c602061f1f1fb",
          "unexpected change to the constrained opening implementation")
    pairs = r"(?:\s*\(\d[\d_]*,\s*\d[\d_]*\),)+\s*"
    numeric = "".join(rf"\s*const L{i}: &\[\(usize, usize\)\] = &\[{pairs}\];" for i in [1, 2])
    numeric += r"\s*if i == 0 \{\s*return \(\d[\d_]*, 256\);\s*\}\s*"
    check(re.fullmatch(numeric, data[tables:end].decode()), "non-table code in the opening thresholds")


def check_sources(root):
    check_lean(root)
    for files, source in [
        ({"prover/crates/keccak256/src/keccak_avx512.s": "82ac53ebce8f6b3249b3039b8e215ff9a0b99da4"}, "verified Keccak schedule"),
        ({"prover/crates/r3typed/src/prove.rs": "ae15ed7f2bdfabd60b9d132bcb7165b24ea9f67e"}, "PR 344 relayout with local paired wiring and folded interpolation"),
        ({"prover/crates/keccak_gkr/src/tree.rs": "271ded37dcfa9d4b59634fda0aeaed737d993cb1"}, "integrated PR 347 dot products"),
        (SHORT_RUN_FILES, "selector tree"), (PR328_FILES, "PR 328"),
        (LOCAL_FILES, "b807a88"), (QUARTET_FILES, "quartet layout")
    ]:
        for name, expected in files.items():
            data = read_file(root, name)
            if name == "prover/crates/fs6/src/merkle.rs":
                # Undo only the extra child layout before checking PR 328.
                padded = b"            (256, 32, 224) => Some(keccak256::WindowRows::Aligned28),"
                both = padded + b"\n            (224, 0, 224) => Some(keccak256::WindowRows::Packed28),"
                check(data.count(both) == 1, "packed child hash layout")
                data = data.replace(both, padded)
            check(git_id(data).hex() == expected, f"{name} differs from {source}")
    check_opening(read_file(root, OPEN))
    # kat.rs is deliberately not pinned. The exact lib.rs binds it only for tests.
    check(b"#[cfg(test)]\nmod kat;" in read_file(root, "prover/crates/fs6/src/lib.rs"), "ungated KAT")
    kat = read_file(root, KAT)
    check(b"256, 512, 237]" in kat, "missing projected length KAT")
    check(b"for code in [0usize, 1, 731, 732, 733, 734, 1023]" in kat
          and b"assert_eq!(slots[924], slots[926]);" in kat
          and b"catch_unwind(|| crate::diet::pack_wire(&overflow))" in kat,
          "missing selector, copy or overflow KAT")
    print(f"Matched the selector Lean tree and linked {len(PR328_FILES)} files including claim and Q to PR 328 ({PR328}).")
    print("Matched the padded and packed child layouts and the quartet scalar comparison test.")
    print("Matched the verified Keccak schedule, tree and prove6. Checked opening code outside the fitted numbers.")


def check_bounds(read):
    expected = dict(error=f"1/{2**128}", completeness_error="0", qV=16384, fuel_base=2**48, fuel_per_word=8192)
    check(json.loads(read("claim.json")) == expected, "claim parameters")
    sol = read("lean/Solution.lean")
    check("Wire.run p.flag" in sol and "theorem certified : CertificateR declared submission" in sol,
          "certificate binding")
    term = read("lean/R15Terminal.lean")
    params = read("prover/crates/fs6/src/params.rs")
    front = int(one(r"def shortFrontBytes : Nat := (\d+)", term))
    cap = int(one(r"def payloadBytes : Nat := (\d+)", term))
    cuts = list(map(int, one(r"def cutsBC : List Nat := \[([\d, ]+)\]", term).split(",")))
    native = list(map(int, one(r"PB_COMPACT_CUTS: .*?if B_VARLEN \{ &\[([\d, ]+)\]", params).split(",")))
    sizes = list(map(int, one(r"theorem sizes : sizesBC = \[([\d, ]+)\]", term).split(",")))
    check((front, cap) == (14732, 59061) and "(true, true) => 59_061," in params, "front and cap")
    check(cuts == native == [0, 570, 599, 627, 656, 713, 770, 827, 912, 1026], "Lean and Rust cuts")
    check(sizes == [front + cap - c for c in cuts], "size theorem")
    check("PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)" in params,
          "native size selection")
    v = read("lean/CompactBVerify.lean")
    check("s.read.restZero = false" in v and "tightBC s.read = false" in v
          and "def cutsBC : List Nat := H19.cutsBC" in v, "minimality or padding guard")
    check("if π.size ∈ sizesBC then" in read("lean/R16Wire.lean"), "missing length guard")
    budget = int(one(r"payload_cap - (\d+)\s*\n\s*\} else", read(OPEN)))
    limit = cap - budget
    check(budget == 570 and front + limit == max(s for s in sizes if s < 73224) == 73223, "reserve")
    check("compact_len_ok(pi.len())" in read("prover/prover/src/prove_b.rs"), "terminal length guard")
    # For each cursor, the unique tight admissible size is the first
    # allowed byte length at or above ceil(cursor / 8).
    allowed = sorted(s - front for s in sizes)
    seen = set()
    for used in range(cap + 2):
        k = bisect_left(allowed, used)
        tight = [p for p in allowed if used <= p and all(p <= q or q < used for q in allowed)]
        check(tight == allowed[k:k+1], f"tightness failed at byte {used}")
        if used <= limit:
            seen.add(front + allowed[k])
    check(seen == {72767, 72881, 72966, 73023, 73080, 73137, 73166, 73194, 73223}, "constrained lengths")
    link = read("lean/R15Linked.lean")
    size = int(one(r"theorem actual_size : machine.body.size = (\d+)", link))
    left = int(one(r"progCap - machine.body.size = (\d+)", link))
    check(size == 1035546 and size + left == 2**20, "extractor size")
    print(f"Checked all {cap + 2:,} payload byte counts through overflow. Permitted outputs are {sorted(seen)}.")
    print(f"Extractor uses {size:,} instructions with {left:,} remaining.")


def check_pages(read):
    rust = read("prover/crates/r3core/src/layout.rs").split("pub const RESULT_RUNS:", 1)[1].split("];", 1)[0]
    lean = read("lean/R15Pages.lean").split("def runs0 :", 1)[1].split("def runs :", 1)[0]
    tuples = lambda text: [tuple(map(int, t)) for t in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", text)]
    runs = tuples(rust)
    check(len(runs) == 2616 and runs == tuples(lean), "result page maps disagree")
    cursor = 0
    live = set()
    for log, a, b in runs:
        check(4 <= log <= 16, "page exponent")
        count = 1 << (log - 4)
        check(not (cursor | a | b) & (count - 1), "page alignment")
        cursor += count
        if a == b == 360448:
            continue
        for first in [a, b]:
            check(first + count <= 42 * 8192, "result page in a zero lane")
            for page in range(first, first + count):
                lane, offset = divmod(page, 8192)
                check(lane in (29, 31) or 33 <= lane < 42
                      or (lane == 28 and (1280 <= offset < 4096 or offset >= 6272))
                      or (lane in (30, 32) and offset >= 4352), "result page in a reserved region")
                check(page not in live and not (lane == 39 and 2048 <= offset % 4096 < 2123),
                      "result page collision")
                live.add(page)
    check(cursor == 65536, "incomplete result map")
    print(f"Matched {len(runs):,} placement runs and checked {len(live):,} distinct live pages across both copies.")


def check_projection(read):
    """Reconstruct the wire order, hash order and extractor registers independently."""
    fs = read("lean/TruncatedFS.lean")
    domain = read("prover/crates/verifier/src/subdomain.rs")
    hexes = lambda text: [int(h, 16) for h in re.findall(r"0x[0-9a-f]+", text)]
    basis, inverse = [hexes(one(r"const " + name + r": \[u64;64\] = \[([^]]+)\]", domain))
                      for name in ["BASIS", "INVERSE"]]
    undo = hexes(one(r"def inverseFold : Array UInt64 := #\[([^]]+)\]", fs))
    check((len(basis), len(inverse), len(undo)) == (64, 64, 32), "subfield map dimensions")
    gates = [(int(i), int(m, 16)) for i, m in re.findall(r"⟨(\d+),(0x[0-9a-f]+)⟩", read("lean/Subfield32Domain.lean"))]
    check(gates and all(i < 64 and m < 2**64 and not (m & 1 << i) for i, m in gates), "subfield circuit")
    for j, w in enumerate(basis):
        x = 1 << j
        for i, m in gates:
            if x & (1 << i):
                x ^= m
        check(x == w, f"Lean basis column {j}")
        for columns, arg, want in [(inverse, x, 1 << j)] + ([(undo, (x ^ (x >> 32)) & 0xffffffff, x)] if j < 32 else []):
            got = 0
            for k, y in enumerate(columns):
                if arg & (1 << k):
                    got ^= y
            check(got == want, f"inverse at basis column {j}")

    fixed_src = read("prover/crates/fs6/src/fixed.rs")
    pairs = one(r"pub const FIXED: [^=]+=\s*\[([^]]+)\]", fixed_src)
    fixed = {int(i): int(j) for i, j in re.findall(r"\((\d+), (\d+)\)", pairs)}
    narrow = (35, 34, 33, 31, 29)
    dynamic = [j for j in range(41, -1, -1) if j not in fixed]
    wide = [j for j in dynamic if j not in narrow]
    check(len(fixed) == 10 and len(wide) == 27 and len(dynamic) == 32, "projection dimensions")
    registers = dict.fromkeys(range(42, 46), 56)
    registers.update((j, 48 + k) for j, k in fixed.items())
    registers.update((j, 51 + k) for k, j in enumerate(narrow))
    registers.update((j, 1 + k) for k, j in enumerate(wide))
    slots = list(map(int, one(r"def slots : List Nat :=\s*\[([^]]+)\]", fs).split(",")))
    check(slots == [registers[j] for j in range(45, -1, -1)], "extractor register placement")
    narrow_indices = [dynamic.index(j) for j in narrow]
    offsets = [8 * idx - 4 * i for i, idx in enumerate(narrow_indices)]
    wire = read("lean/R15Terminal.lean")
    check(offsets == list(map(int, re.findall(r"narrow raw (\d+)", wire))), "wire offsets")
    project = fs.split("def project (b : ByteArray)", 1)[1].split("else b", 1)[0]
    leaf = read("prover/crates/fs6/src/merkle.rs").split("pub fn leaf_query(", 1)[1].split("\n}", 1)[0]
    projected = [8 * (45 - j) + k for j in wide for k in range(8)]
    for chunks in [re.findall(r"b.extract (\d+) (\d+)", project), re.findall(r"\((\d+), (\d+)\)", leaf)]:
        check(projected == [k for a, b in chunks for k in range(int(a), int(b))], "wide projection bytes")
    indices = [8 * (45 - j) for j in narrow]
    check(indices == list(map(int, re.findall(r"fold32 b (\d+)", project))), "Lean projection offsets")
    check(indices == list(map(int, re.findall(r"\d+", one(r"for base in \[([^]]+)\]", leaf)))), "Rust projection offsets")
    check("out[236] = 1;" in leaf and "⟨#[1]⟩" in project, "projection tag")
    lanes = read("prover/crates/keccak256/src/lanes.rs")
    distinct = lanes.split("pub fn distinct_query_237(", 1)[1].split("\n}", 1)[0]
    check(narrow_indices == list(map(int, re.findall(r"\d+", one(r"for &idx in &\[([^]]+)\]", distinct)))),
          "distinct columns")
    check("q[236] = 1;" in distinct and "0x8000_0101_0000_0000u64" in lanes, "packet padding")
    size = 8 * len(wide) + 4 * len(narrow)
    check(size == 236 and size + 1 + 32 + 3 == 2 * 136, "two-block query geometry")
    print("Matched 64 subfield basis columns, the five folded slots and the 368 / 236 / 237 byte layouts.")


def self_test(read):
    """Exercise rejection paths in memory without changing the entry."""
    cases = [
        (check_bounds, "lean/R15Terminal.lean", "59061", "59062"),
        (check_bounds, "prover/crates/fs6/src/params.rs", "599, 627, 656", "599, 628, 656"),
        (check_bounds, "lean/CompactBVerify.lean", "s.read.restZero = false", "false"),
        (check_projection, "lean/R15Terminal.lean", "narrow raw 68", "narrow raw 69"),
        (check_projection, "prover/crates/fs6/src/merkle.rs", "out[236] = 1;", "out[236] = 0;"),
        (check_pages, "lean/R15Pages.lean", "(11, 325760, 321664)", "(11, 325760, 321792)"),
    ]
    for audit, filename, before, after in cases:
        source = read(filename)
        check(before in source, f"mutation target {filename}")
        try:
            audit(lambda p: source.replace(before, after, 1) if p == filename else read(p))
        except ValueError:
            continue
        raise ValueError(f"accepted altered {filename}")
    for before, after in [("low[k] * y[k]", "low[k] * y[63 - k]"),
                          ("ring_basis_weights(&coef, scale);", "ring_basis_weights(&coef, F128::ONE);"),
                          ("P17S { 28 }", "P17S { 27 }"), ("payload_cap - 570", "payload_cap - 513"), ("payload.resize(len, 0)", "payload.resize(len, 1)"),
                          ("const L1:", "const L1: /* injected code */"), ("pub fn open_reusing(", "pub fn altered(")]:
        altered = read(OPEN).replace(before, after, 1)
        check(altered != read(OPEN), "opening mutation target")
        try:
            check_opening(altered.encode())
        except ValueError:
            continue
        raise ValueError(f"accepted altered opening code at {before}")
    print("Rejected thirteen altered bindings in memory.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path, help="submissions/final directory")
    ap.add_argument("--self-test", action="store_true", help="test source mutation rejection")
    args = ap.parse_args()
    root = args.entry.resolve(strict=True)
    read = lambda name: read_file(root, name).decode()
    check_sources(root)
    check_bounds(read)
    check_pages(read)
    check_projection(read)
    if args.self_test:
        self_test(read)


if __name__ == "__main__":
    main()
