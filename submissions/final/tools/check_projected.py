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
LEAN_TREE = "3a2efe85912839faa02c0320e0f810ea23841912"
OPEN = "prover/crates/r3core/src/open6.rs"
KAT = "prover/crates/fs6/src/kat.rs"
SHORT_RUN_FILES = {
    "prover/crates/fs6/src/diet.rs": "2f64ed5e74beface84e4a296f532392f873b648f",
    "prover/crates/fs6/src/lib.rs": "411dd3e7a0c91f5ff433ed54c0ab9b9f50721e59",
    "prover/crates/fs6/src/transcript.rs": "57e9052a3e2e733eea95a0afbc8a82afdf6d2591",
    "prover/crates/r3sponge/src/prove.rs": "b51c5ead3daf1fc61034f7efb46e92e3d9053a88",
    "prover/crates/fiat_shamir_prover/src/transcript.rs": "87254c2870afb6b0d732383bc0db45b59d5edd6f",
}
TREE404_FILES = {
    "prover/qblob.s": "acc4eec3e21d53b0ef46b02b7b77cf6742426a66",
    "lean/G3PHead.lean": "8ea06586d94a238538493d4b5eb5175984c1afe8",
    "lean/LvmE2VSpecTape.lean": "79a3cecb4fb744790653de0b5a4db4d08b9fe9b0",
    "lean/LvmE2VZero.lean": "feb6de77cf5d739b6fd145894360644948def7ed",
    "lean/R16Data.lean": "d70332006ce2f7f32d8666527e40cd704979b886",
    "lean/R16Step.lean": "cddced1d5b5fcc7842238a7e5cbfc33e5d618106",
    "lean/R16Tree.lean": "015a9e4d3f3c7c99b51a75e1b1667b364798e7e9",
    "lean/T24Core.lean": "51920c224c17c4c97b0173ad9b8fed10f2202209",
}
BUDGET408_FILES = {
    "prover/crates/fs6/src/params.rs": "904d2be51c0520fe30891df0cbccefed122f94c7",
    "lean/Lvm6Params17BS.lean": "a30992a8f60f6aa2babada2366f51f110455f0d6",
    "lean/R16Merge.lean": "97a0f7e2e7291dee0468d930f38e2909ee9598d2",
    "lean/R16Wire.lean": "c22691636bfe19ce746aaaf65cade59e0b8d58d6",
}
PR328_FILES = {
    "claim.json": "1058d69aae606831dd4ca13a00b1b5cbe538fca7",
    "prover/crates/fs6/src/codec.rs": "adfc91a9ff0da42ba0eb7acb93dac4b3c46d1ad1",
    "prover/crates/fs6/src/fixed.rs": "3fd73ed5b6f8e2eb4289dcaebf94c6953e04e185",
    "prover/crates/fs6/src/merkle.rs": "dfc69e9fa153ac3a9c334bad8f17cbf1e8aeeda8",
    "prover/crates/fs6/src/oracle.rs": "7e684322677507181f903688fed6da20c592af9c",
    "prover/crates/fs6/src/schedule.rs": "5286077a998fc6778b23da5c75242ac40771fc0b",
    "prover/crates/keccak256/src/lib.rs": "f90882de3da1d498a58babe064bdb096b57d373d",
    "prover/crates/keccak256/src/positions.rs": "43515431330d305a984779ffae9913e020fdde47",
    "prover/crates/keccak256/src/single_avx512.rs": "8bc98f5bdcc0d2edffbd50c984fa466a345ee63b",
    "prover/crates/r3core/src/layout.rs": "769c156a0a7fcd8a1cf4d9e9fee202c4a760eade",
    "prover/crates/verifier/src/subdomain.rs": "2e4f1cd26093314833029272c757bb755b055c5c",
    "prover/tools/refv/src/merkle.rs": "f99b25558f90d1811c53ca068f911627d269d6b5",
}
# The PR 398 quartet layout derives from the PR 328 leaf loader. The PR 383
# packed 28-column variant changes the stride for child commitments only.
# Keep the projected terminal packets and the comparison to scalar Keccak.
QUARTET_FILES = {
    "prover/crates/keccak256/src/lanes.rs": "af97602eaa3c7a07d55499d66af2da753c087064",
    "prover/crates/keccak256/src/lanes/window.rs": "bf474f2ec18d8f634ce6d102653da5d5a9f7a8de",
    "prover/crates/keccak256/tests/quartet.rs": "6dc053f583dc60f0c076a14762061535dc3b9e85",
}
# The AVX-512 schedule itself is unchanged from PR 398.
LOCAL_FILES = {
    "prover/crates/keccak256/src/keccak_avx512.s": "f4c8b4c0e9f836820a93946c8b1827aedad51267",
}
# New source bindings for the adaptations on top of PR 398. These hashes do
# not replace the independent lane, transform, witness and T24 tests.
CPU_FILES = {
    "prover/crates/keccak_gkr/tests/r6_tree.rs": "36287e97bc95868dc8324c399f1ce2909602eb1b",
    # The reference verifier still reads all 21 scalars and all five coordinates.
    "prover/tools/refv/src/tree.rs": "587515995694a540e52d372f770ac9de187e4510",
    "prover/prover/src/stream.rs": "49f0a3ead066452046afe5a275771c538612318f",
    # First-row chi and Skip use the same five-lane cyclic support.
    "prover/crates/keccak_gkr/src/chi_quad_x86.s": "6734eddf29bc4d9f8baa46229b481d90f7344554",
    "prover/crates/keccak_gkr/src/power.rs": "b5ad7cec4ed1b68a732344ad5b2bb0b0f70968e5",
    "prover/crates/keccak_gkr/src/prover.rs": "28dd9d50f0c02b4cb5e6c97d97462e1a8137133f",
    "prover/crates/keccak_gkr/src/skip_gfni.rs": "07315297e319cf73725d5687faac648ac70eac43",
    # Eight workers split P17S paired projections into 16-block ranges.
    "prover/crates/pcs/src/stack_open/basis.rs": "9e74b508084f1778d91a1b2b7613412b0361b938",
    # Packed child NTT from PR 383.
    "prover/crates/pcs/src/ntt/gathered.rs": "c35465e47059588116a2e3ae63d69f7459be600d",
    "prover/crates/pcs/src/ntt/plan.rs": "e5477b79ee686383b1b5713f2393167270799301",
    "prover/crates/pcs/src/ntt/stage.rs": "d4107b7069164aba76303f5220be1da8f48a5f69",
    # Reuse checked typed rows on the sponge rerun. The prove6.rs parent
    # in PR 398 has Git blob 22deb78ac983837a46db9d4f0983c7cd536d25fd.
    "prover/crates/r3typed/src/witness.rs": "933f756d6892a747fa7fa4f440561db80961d93e",
    "prover/crates/r3sponge/src/witness.rs": "7057871617cc7e739a282be5d10b74852bb58165",
    "prover/crates/r3core/src/lib.rs": "16c29090f6450a09d2072085459607ac18b8b1df",
    "prover/prover/src/prove6.rs": "617c82ebd1bda25f8caea869409b166ffe2e202d",
    "prover/prover/src/prove_b.rs": "ef65a35f46260db5e217707271352463ffe1e9ac",
    # T24 witness and round kernel.
    "prover/crates/keccak_gkr/src/witness.rs": "217b73933c00b562c26ae68ef8db1b2a0d7300d9",
    "prover/crates/keccak_gkr/src/t24_theta.s": "7012e63346156ccc3aee3b94973aad078d1fcb7f",
}
MERKLE = "prover/crates/fs6/src/merkle.rs"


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
    check(len(files) == 1014 and all(p.suffix == ".lean" for p in files), "unexpected Lean file set")
    tree = b"".join(b"100644 " + p.name.encode() + b"\0" + git_id(read_file(directory, p.name)) for p in files)
    check(git_id(tree, b"tree").hex() == LEAN_TREE, "Lean tree differs from merged PR 404 and PR 408 snapshot")


def one(rx, text):
    matches = re.findall(rx, text)
    check(len(matches) == 1, f"expected a unique source binding for {rx!r}")
    return matches[0]


def original_merkle(data):
    """Verify the packed dispatch and recover the exact PR 328 Merkle source."""
    packed = b"            (224, 0, 224) => Some(keccak256::WindowRows::Packed28),\n"
    check(data.count(packed) == 1 and git_id(data).hex() == "1a8654cd154a7e3b98629b2a6f6931bbddcdf0a6",
          "unexpected packed child Merkle implementation")
    return data.replace(packed, b"", 1)


def original_opening(data):
    """Check the three PR 383 adaptations before comparing to PR 398."""
    def restore(src, first, after, expected, replacement):
        check(src.count(first) == 1, f"expected one copy of {first!r}")
        begin = src.index(first)
        end = src.find(after, begin)
        check(end > begin and git_id(src[begin:end]).hex() == expected,
              f"unexpected packed or Frobenius source at {first!r}")
        return src[:begin] + replacement + src[end:]

    data = restore(data, b"        // Commit all 28 child columns", b"        let z8 = rw8 - sh.lanes;",
                   "6252802254ca2735ee7df1fc649bd2f3e9cec329",
                   b"        let rw8 = sh.lanes.next_multiple_of(8);\n")
    data = restore(data, b"/// The 128 coefficients scale ", b"fn terms6_where_for(",
                   "96040270ad076534ca1f59b0e1f05d7d94ded4e5", b"")
    return restore(data, b"                let weights: [F128; DEGREE_E] = ring_basis_weights(",
                   b"                t.rings.push(", "50df968766ce7a8df66c1f3b360be6e39cfbdaae",
                   b"                let weights: [F128; DEGREE_E] =\n"
                   b"                    std::array::from_fn(|w| scale * RingMap::apply(&coef, "
                   b"pcs::open6::coordinate_basis(w)));\n")


def check_opening(data):
    data = original_opening(data)
    # PR 328, omitting lines 1546..1609 inclusive. This preserves the
    # commitment and all code after the three application-specific cutoffs.
    begin = data.index(b"/// Compact Shape-B opening (")
    tables = data.index(b"        const L1: &[(usize, usize)] = &[", begin)
    end = data.index(b"        let (runs, tries) = if i == 1", tables)
    check(git_id(data[:begin] + data[end:]).hex() == "58cbd52e613269b009e0778d220065822107dc69",
          "open6.rs outside the opening policy differs from PR 328")
    # Selector search, omitting only the fitted threshold tables. This pins the
    # reservation (zero for all nine lengths), its application, failure guard and zero padding as well.
    check(git_id(data[:tables] + data[end:]).hex() == "e88fd919356fe2b2db25f8cc579b4e03ec799414",
          "unexpected change to the constrained opening implementation")
    pairs = r"(?:\s*\(\d[\d_]*,\s*\d[\d_]*\),)+\s*"
    numeric = "".join(rf"\s*const L{i}: &\[\(usize, usize\)\] = &\[{pairs}\];" for i in [1, 2])
    numeric += r"\s*if i == 0 \{\s*return \(\d[\d_]*, 256\);\s*\}\s*"
    check(re.fullmatch(numeric, data[tables:end].decode()), "non-table code in the opening thresholds")
    check(git_id(data[tables:end]).hex() == "4f75e14bbacc7cb099f0ffff089b4dbf9984629f",
          "opening cutoffs differ from the nine-length PR 408 policy")


def check_sources(root):
    check_lean(root)
    for files, source in [
        ({"prover/crates/r3typed/src/prove.rs": "ae15ed7f2bdfabd60b9d132bcb7165b24ea9f67e"}, "PR 344 parallel relayout"),
        ({"prover/crates/keccak_gkr/src/tree.rs": "22db914f19bd932561e54246361734c8e29a9efd"}, "PR 347 dot products and four-lane tree"),
        (SHORT_RUN_FILES, "selector tree"), (PR328_FILES, "PR 328"),
        (TREE404_FILES, "PR 404 child proof and Q"), (BUDGET408_FILES, "PR 408 soundness budget"),
        (LOCAL_FILES, "PR 398"), (QUARTET_FILES, "packed quartet layout"),
        (CPU_FILES, "integrated transform and witness changes")
    ]:
        for name, expected in files.items():
            data = read_file(root, name)
            if name == MERKLE:
                data = original_merkle(data)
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
    print(f"Matched the merged Lean tree and {len(PR328_FILES)-1} unchanged PR 328 files including the claim ({PR328}).")
    print("Matched PR 404 Q and all seven child-proof modules, plus the PR 408 soundness budget.")
    print("Matched the packed dispatch and recovered the complete PR 328 Merkle source.")
    print("Matched the quartet layout and its scalar comparison test.")
    print("Matched the NTT, typed row reuse and T24 sources. Checked the PR 398 opening code and PR 408 cutoffs.")


def check_lane_and_budget(read):
    """Bind the drawn point and the projected first claim, then compare the terminal thresholds."""
    core = read("lean/T24Core.lean")
    check("e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lp" in core
          and "[] (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow" in core
          and "let lpz := lp.take 2 ++ [z, z, z]" in core
          and "g2EqTab z [one] lpz >>= fun lanes" in core, "T24 first claim or point changed")
    step = read("lean/R16Step.lean")
    point = "fFirstSh LeanVM.Protocol.KeccakGkr.Shape.tape (u :: ρ) [] (lp.take 2 ++ [0, 0, 0]) (oLowF"
    check("VF.bind (fGPoint Lvm6.K.gSeg 4) fun lp =>" in step and point in step
          and "[] (lp.take 2 ++ [0, 0, 0]) output 0) >>=" in read("lean/R16Tree.lean"),
          "child first claim changed")
    ledger = read("lean/Lvm6Params17BS.lean")
    check("def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ 2047 * 2 ^ 64)" in ledger
          and "noncomputable abbrev εIB : ℝ≥0 := 2047 * (2 : ℝ≥0)⁻¹ ^ 139" in ledger,
          "terminal soundness allocation changed")
    src = read("prover/crates/fs6/src/params.rs")
    block = one(r"const PB_POW_FOLDG: PbPow = PbPow \{([^}]+)\};", src)
    for name, expected in [
        ("fold", [5369172065944906, 5759992775524776, 5203990085931360]),
        ("query", [1896442844830, 13258827647987, 34993251782869]),
    ]:
        native = one(rf"{name}: \[([0-9_, ]+)\]", block)
        lean = one(rf"def {name}T : List ℕ := \[([0-9, ]+)\]", ledger)
        check(list(map(int, native.split(","))) == list(map(int, lean.split(","))) == expected,
              f"PR 408 {name} thresholds changed")
    check(int(one(r"batch: ([0-9_]+)", block)) == int(one(r"def batchT : ℕ := ([0-9]+)", ledger))
          == 1654944517947653, "PR 408 batch threshold changed")
    print("Matched PR 404 first-claim projections and PR 408 terminal thresholds in Lean and Rust.")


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
    check((front, cap) == (14696, 58424) and "(true, true) => 58_424," in params, "front and cap")
    check(cuts == native == [0, 140, 224, 308, 392, 476, 560, 644, 728], "Lean and Rust cuts")
    check(sizes == [front + cap - c for c in cuts], "size theorem")
    check("PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)" in params,
          "native size selection")
    v = read("lean/CompactBVerify.lean")
    check("s.read.restZero = false" in v and "tightBC s.read = false" in v
          and "def cutsBC : List Nat := H19.cutsBC" in v, "minimality or padding guard")
    check("if π.size ∈ sizesBC then" in read("lean/R16Wire.lean"), "missing length guard")
    budget = int(one(r"payload_cap - (\d+)\s*\n\s*\} else", read(OPEN)))
    limit = cap - budget
    check(budget == 0 and front + limit == max(s for s in sizes if s < 73121) == 73120, "reserve")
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
    check(seen == {72392, 72476, 72560, 72644, 72728, 72812, 72896, 72980, 73120}, "constrained lengths")
    link = read("lean/R15Linked.lean")
    size = int(one(r"theorem actual_size : machine.body.size = (\d+)", link))
    left = int(one(r"progCap - machine.body.size = (\d+)", link))
    check(size == 1023955 and size + left == 2**20, "extractor size")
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
        (check_lane_and_budget, "lean/T24Core.lean", "let lpz := lp.take 2 ++ [z, z, z]", "let lpz := lp"),
        (check_lane_and_budget, "lean/R16Step.lean", "[] (lp.take 2 ++ [0, 0, 0]) (oLowF", "[] lp (oLowF"),
        (check_lane_and_budget, "lean/Lvm6Params17BS.lean", "2048 * c * T ≤ 2047 * 2 ^ 64", "2048 * c * T ≤ 2048 * 2 ^ 64"),
        (check_lane_and_budget, "prover/crates/fs6/src/params.rs", "1_896_442_844_830", "1_896_442_844_831"),
        (check_bounds, "lean/R15Terminal.lean", "58424", "58425"),
        (check_bounds, "prover/crates/fs6/src/params.rs", "140, 224, 308", "140, 225, 308"),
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
    for before, after in [("payload_cap - 0\n", "payload_cap - 57\n"), ("payload.resize(len, 0)", "payload.resize(len, 1)"),
                          ("const L1:", "const L1: /* injected code */"), ("pub fn open_reusing(", "pub fn altered("),
                          ("25_424", "25_425"), ("33000, 17148", "33000, 17149"), ("15852, 15852", "15852, 15853"),
                          ("P17S { 28 }", "P17S { 27 }"), ("let mut p = F128::Y;", "let mut p = F128::ONE;"),
                          ("ring_basis_weights(&coef, scale);", "ring_basis_weights(&coef, F128::ONE);")]:
        altered = read(OPEN).replace(before, after, 1)
        check(altered != read(OPEN), "opening mutation target")
        try:
            check_opening(altered.encode())
        except ValueError:
            continue
        raise ValueError(f"accepted altered opening code at {before}")
    changed = read(MERKLE).replace("(224, 0, 224)", "(224, 1, 224)", 1)
    check(changed != read(MERKLE), "packed dispatch mutation target")
    try:
        original_merkle(changed.encode())
    except ValueError:
        pass
    else:
        raise ValueError("accepted altered packed Merkle dispatch")
    print("Rejected 21 altered bindings in memory.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path, help="submissions/final directory")
    ap.add_argument("--self-test", action="store_true", help="test source mutation rejection")
    args = ap.parse_args()
    root = args.entry.resolve(strict=True)
    read = lambda name: read_file(root, name).decode()
    check_sources(root)
    check_lane_and_budget(read)
    check_bounds(read)
    check_pages(read)
    check_projection(read)
    if args.self_test:
        self_test(read)


if __name__ == "__main__":
    main()
