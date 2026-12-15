# H19 with jointly fitted proof sizes and opening budgets

The final prover encodes each opening in the smallest permitted size. The ten sizes below use the same decoding algorithm, transcript and public circuit as the six-selector format in `0e701eee`. The new cut list and size lemma live in `lean/R15Terminal.lean`. The verifier rejects both nonzero padding and any representation long enough to drop to the next smaller size. Steps 1 through 15 still produce 246,040-byte proofs.

| Final proof bytes | 72,938 | 73,080 | 73,194 | 73,280 | 73,365 | 73,451 | 73,536 | 73,622 | 73,707 | 73,793 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Modeled share | 5.95% | 8.58% | 10.77% | 11.99% | 12.63% | 13.21% | 12.38% | 10.63% | 8.17% | 5.69% |

The previous list left 570 bytes between its two longest encodings. Those cuts came from a policy that reserved 570 bytes. Once the prover used the entire capacity, the model assigned about 55% of the probability to the maximum size. I kept the maximum and refit the nine shorter lengths along with the stopping rules for the three batches.

Each sibling costs 228 bits. If no rows coincide, a given total number of siblings produces at most two adjacent lengths because each of the three batches rounds up to a full byte. The search starts at three-sibling intervals. It scores all single-cut replacements on this grid, then includes the adjacent lengths. Every tentative list gets a fresh backward search over accepted opening costs. The occupancy model includes repeated rows. This procedure finds a local optimum within that neighborhood.

| Independent-draw model | Parent `0e701eee` | This entry |
|---|---:|---:|
| Mean final bytes | 73,476.53 | 73,398.65 |
| Mean padding bytes | 90.60 | 33.32 |
| Median final bytes | 73,793 | 73,451 |
| Mean query trials, millions | 16.0081 | 15.5627 |
| Standard deviation of query trials, millions | 12.0358 | 11.6182 |

To reproduce the fit from `submissions/final`, run

```sh
python3 -B tools/opening_policy.py --fit-cuts
python3 -B tools/opening_policy.py
python3 -B tools/median_policy.py
python3 -IB tools/projected_risk.py .
python3 -B tools/test_median_policy.py
```

The second command checks the Rust source and all three assembly tiers. To regenerate the tables before rebuilding, use `python3 -B tools/opening_policy.py --write-rust`. The final wire begins with 14,732 bytes and allows up to 59,061 payload bytes. The extraction program still dispatches over ten lengths. Its 1,035,546 instructions leave 13,030 instructions under the contract limit.

## Provenance

The base is Baker272’s `0e701eee` (commit `52e287d6a271b8021d9f0f5410cf161ed2e40322`). It supplies the unrestricted opening search, overlapping tree fill, the mapped leaf input and both dense-pass prefetches. I integrated the shared field powers, grouped typed products, folded interpolation and Keccak schedule from smilesvua’s `252ac7db` (commit `344c8ca4ffe59ce77fa13427552bca7c23bfa7ea`). Both build on smilesvua’s `f968021d`. The claim, circuit blob and 1,023 other Lean modules are unchanged from both direct parents. The original authors’ notes and benchmarks below describe their respective versions.

The final encoding uses a 14,732-byte front. It retains 1,820 aligned data words, a fixed eight-byte header and all query and commitment checks. After the data, six 10-bit selectors precede 1,251 nonce bits and one zero padding bit. Another 48 nonce bits are in the header. The earlier version used 17 more bytes.

For 139 early two-bit challenges the prover stores the five low bits of each nonce. Selector zero leaves all words alone. A positive selector c adds 32 modulo 2⁶⁴ at logical word 193 + c after unpacking the base words and copies. Repeating an index adds another 32. The producer uses this only for nonce overflows. The verifier and extractor also agree on unusual encodings such as selectors that address data or a copied slot. Header and Merkle caps cannot be changed. The verifier checks the resulting transcript.

Three runs of 14, 19 and 21 one-bit challenges use an eight-bit root, two-bit intervening choices and one-bit choices at the final eleven positions of each run. The search tries complete paths in lexicographic order with a 4,096-request bound per run. The three adaptive opening queries each have 30 bits. The saving is 139 + 33 + 24 − 60 = 136 bits.

The search can fail if a nonce does not fit the encoding or its search budget is exhausted. The probability estimates in the tools assume independent draws. The Lean completeness theorem concerns the specified honest prover. It does not turn statistical estimates about the optimized executable into formal guarantees.

## CPU changes

The last transpose step is implicit. A vector retains two adjacent low words, a second vector their high words. Six carry-less multiplications select the halves for two weighted outputs. The shared exclusive-or supplies both mixed products. A compile-time partition check and an independent arithmetic test cover all 47 rank results. The GKR stage writes these results in place. It borrows the completed array directly from the same storage to avoid an 8 KiB copy before weighting.

This build draws the row broadcasts, byte inverses, parallel typed claims and signature buffer sizing from [PR 344](https://github.com/Layr-Labs/recursion.fast/pull/344). The low tiles stay in their vector representation between passes. They use disjoint mutable slices of spare capacity, and the worker pool joins before the vector publishes its length. The tree and sponge stages adapt the dot products and affine cycle of [PR 347](https://github.com/Layr-Labs/recursion.fast/pull/347). This version retains the existing ring projections and does not use the 99,746-byte terminal proof from that entry.

## Shared powers and the typed prover

The dynamic power basis and the forward evaluator now share one set of 128 powers of the challenge. Seven doublings also give the next power. The inverse map still checks every pivot and rejects dependent bases. Each byte table combines two sets of sixteen subset sums, written directly in byte order. The reciprocal for polynomial reduction uses the characteristic-two identity in the source. Squaring the residual on each refinement gives the required 128 bits after seven refinements.

The 42 known values of a typed line use the base-field nodes 0 through 41. Write the polynomial as A(U) + X B(U), with U = X² + X. Two adjacent nodes give the same U. Their evaluations sum to B(U), and one more multiplication recovers A(U). Both A and B have degree at most 21. The two previously known high coefficients determine their leading terms. A 3,840-byte constant matrix supplies the other coefficients from the 21 samples. The independent 44-point reconstruction remains available.

The AVX-512 wiring code reads 32 elements with eight unaligned loads. Sixteen shuffles group the four destinations. Only the horizontal totals combine odd and even products before accumulation. Per-lane values keep both planes. See the portable shuffle and multiplication tests below.

In the common 22 Keccak rounds, parity correction uses a three-input XOR, and each five-word row uses one saved lane. The chosen order is 0, 2, 4, 1, 3. Updating a by adding (~b & c) cannot change (~a & b). The schedule checker independently evaluates each row on all 32 bit patterns and reconstructs the original kernel including its three exits. This removes ten vector instructions per round. The permutation, proof-of-work predicate and winning nonce order are preserved.

### Sharing repeated typed factors

A middle tile may multiply the same low value by several coefficients. Its interned key already orders equal low IDs together. The plan keeps isolated factors as direct products. For each repeated factor, it stores the coefficient indices as a run. At evaluation it adds the weights before multiplication. For 40 points on the H19 circuit this changes 441,480 vector products into 374,805 vector products and 66,675 vector additions. No values are shared across SIMD lanes.

Partitioning by slot count put 9,656 of 12,688 nontrivial coefficient products in one of eight low partitions. The low cuts now weight slot count plus six times the number of coefficient groups plus five times the number of tiles. Each of the three prefix counts is monotone. The endpoints are 0 and the total number of low tiles. The middle cuts count actual products, including one per shared run. The table dispatch issues the 4,096-entry jobs first, then the 2,048-entry jobs and finally the two 1,024-entry sets. Results are read at their original coordinates. The selected plan uses 64 partitions for each low and middle vector. On five independent inputs the 64-part schedule improved on 24 partitions in 355 of 440 alternating eight-worker pairs. The paired median gains ranged from 15.9 to 27.1 microseconds per prepared line.

The Keccak kernel now moves rotations closer to the last column update they depend on. This preserves every instruction and the 25 final lane expressions of each common round from the reduced schedule. The checker reverses the permutation before validating the row and column transformations.

### Reproduce the CPU checks

From the benchmark root on x86-64 Linux with Rust, Python and the vendored dependencies, run the following commands. These portable tests check arithmetic and the generated assembly separately. A native run on the official CPU is needed for the wall-time comparison.

```sh
(
  cd submissions/final
  out=$(mktemp -d)
  python3 -IB tools/check_field_maps.py
  python3 -IB tools/check_grid.py
  python3 -IB tools/keccak_schedule.py --self-test
  python3 -IB tools/check_kernel.py --out "$out/wire.rs"
  rustc --edition=2024 -O "$out/wire.rs" -o "$out/wire"
  "$out/wire"
  src=prover/crates/keccak_gkr/src/products_gfni.rs
  python3 -IB tools/verify_at47.py --source "$src" --asm prover/prover-v4.s
  python3 -IB tools/portable_at47.py "$src" > "$out/at47.rs"
  python3 -IB tools/check_pairs.py "$src" --out "$out/pairs.rs"
  for name in pairs at47; do
    rustc --edition=2024 -O "$out/$name.rs" -o "$out/$name"
    "$out/$name"
  done
  python3 -IB tools/at47model.py prover/prover-v4.s --out "$out/weight.s"
  python3 -IB tools/check_baker.py .
  python3 -IB tools/check_lane_maps.py .
  python3 -IB tools/unqblob.py prover/qblob.s "$out/q.bin"
  python3 -IB tools/check_phi.py . "$out/q.bin"
  LVM_THREADS=8 python3 -IB tools/check_wave.py .
  echo "$out"
)
```

The assembly test extracts a single row into `weight.s`. With LLVM 20 run `llvm-mca-20 -mcpu=znver4 -iterations=24 weight.s` in its output directory to model the vector instructions. The cycle estimate excludes dispatch, calls and cache effects.

## Grouped Skip plans and aligned GKR tables

This version combines the aligned entry in [PR 345](https://github.com/Layr-Labs/recursion.fast/pull/345) with the four CPU changes from [kaiwei-0's PR 343](https://github.com/Layr-Labs/recursion.fast/pull/343). The worker pool writes 40 disjoint ranges of 22 Skip plans each. The dispatcher handles the small position rounds and uses extension-field dot products for the product polynomials. A byte transpose constructs the lane matrices. The typed witness reuses the initially zeroed commitment words and checks their indexing once on the immutable circuit.

Run `python3 -IB tools/check_lane_maps.py` from this entry with Rust available. It exercises all 1,024 single-bit inputs and 200 dense cases. The Rust tests below use the same P17 shape as the competition.

The AVX-512 child path retains the layout from [PR 345](https://github.com/Layr-Labs/recursion.fast/pull/345). It aligns the 25 MiB input table and the 12.5 MiB fold buffer within a single allocation. Residue staging also starts on a 64-byte boundary. The allocations retain their original owners. Working slices can skip up to seven 64-bit words or one 32-byte vector respectively.

The affine kernel now accumulates the three linear terms locally and merges their results after the last 40 positions of eight elements each. The dense transform materializes five separate columns before evaluating six residue points. The assembly checker follows both loops and counts input and output addresses, vector stack accesses and arithmetic instructions. The measurements are static counts.

The dense transform borrows the next-strip T1 prefetch from [iSanae233’s PR 352](https://github.com/Layr-Labs/recursion.fast/pull/352). The four-block Skip path also retains the eight-position lookahead from PR 352. Each of 39 strips requests 40 cache lines ahead of their first use. Strip 39 issues no hints. In the emitted kernel the checker tests each of the 1,560 addresses in order, separately from 1,600 input reads and 4,800 output writes. It also tests two deliberate errors in the prefetch and its guard. The loop executes 47,873 instructions per dense block. The earlier loop used 45,960. The outer kernel, memory hierarchy and parallelism also determine elapsed time.

The final track scores elapsed proving time multiplied by final proof bytes. This entry changes the certified front and admissible length table while retaining the claim and two-block commitment of [GumbiiDigital’s PR 328](https://github.com/Layr-Labs/recursion.fast/pull/328). Its first opening carries 27 full field words and five 32-bit coordinates. On the wire each distinct row occupies 236 bytes. The keyed Merkle query contains the 27 full words, the folded values of the five narrow words and a tag. Its 237 bytes plus 32 bytes of key fit in two Keccak rate blocks. The matching verifier checks the projected queries and the representation of the original row.

For the pruned commitments, SIMD lane j carries rows 4j through 4j+3 of the current tile. This lets the first two levels of each subtree use direct pairs. Higher levels use the original split. The AVX-512 child path skips four alignment words and transposes the next four before reading the remaining 24 words. Scalar and boundary tests are in the keccak256 crate.

## Opening and computation changes

In the later WHIR rounds [eylonyogev’s PR 327](https://github.com/Layr-Labs/recursion.fast/pull/327) combines a pair of projections into the exact extension-field dot product consumed by the next round. This build adds an AVX2 kernel with six accumulators per pair of blocks. Ring terms keep their original bit slices. First-round projections still use the cache from [PR 326](https://github.com/Layr-Labs/recursion.fast/pull/326) for matching P17S points, and compute every other evaluation directly.

Unmasked NTT sweeps over complete vectors use a direct path when all twiddles are nonzero. The affine product loop keeps 24 accumulators in registers. The middle 22 Keccak rounds use the verified row order above. The portable checks below emulate the actual Rust vector code, validate the emitted product instructions and reverse the permutation schedule.

```sh
entry="$PWD/submissions/final"
out=$(mktemp -d)
python3 -IB "$entry/tools/check_projected.py" "$entry" --self-test
python3 -IB "$entry/tools/check_h19.py" "$entry" --self-test
python3 -IB "$entry/tools/check_runs.py"
python3 -IB "$entry/tools/check_ladder.py"
python3 -IB "$entry/tools/check_alignment.py"
python3 -IB "$entry/tools/check_traffic.py" "$entry"
python3 -IB "$entry/tools/test_traffic.py" "$entry"
python3 -B "$entry/tools/test_median_policy.py"
python3 -IB "$entry/tools/check-paired.py"
python3 -IB "$entry/tools/check_products.py"
python3 -IB "$entry/tools/keccak_schedule.py"
python3 -IB "$entry/tools/portable_ntt.py" "$entry" > "$out/portable_ntt.rs"
rustc --edition=2024 --test -O "$out/portable_ntt.rs" -o "$out/ntt"
"$out/ntt" --nocapture
(
  cd "$entry/prover"
  export CARGO_TARGET_DIR="$out/target"
  cargo test --release --locked --offline -p fs6 --features p17 --lib terminal_g1
  cargo test --release --locked --offline -p fs6 --features p17 --lib lean_l18s_literals
  RUSTFLAGS="-C target-cpu=x86-64-v3" cargo test --release --locked --offline -p keccak256 --test quartet --test quartet_edges
  cargo run --release --locked --offline -p experimental_primitives --example paired
  for mode in 0 4 8; do
    LVM6_LAZY_WHIR=$mode cargo test --release --locked --offline -p experimental_pcs --test projections --test reuse --test ntt_sweeps
  done
)
```

The new kernels adapt minimalsm’s [rf-l85](https://github.com/Layr-Labs/recursion.fast/pull/308) to GumbiiDigital’s [Wave 53](https://github.com/Layr-Labs/recursion.fast/pull/299). We batch the scale inversions over eight independent cycles, reuse each transform over four rows and vectorize the power-basis elimination. The tiled terminal transpose and three shared field reductions retain the changes inspired by [rf-l84](https://github.com/Layr-Labs/recursion.fast/pull/303).

The AVX-512 target remains `v4`. The legacy slot `v4p` now uses x86-64-v3 plus PCLMULQDQ and VPCLMULQDQ. The portable tier remains `v2`. Let the dispatcher select a tier automatically. The setup self-test deliberately probes each selected variant in a separate child.

Use the portable `check81.py` arithmetic oracle, the Rust `cycle_check` example and the guard tests above to check the changed kernels independently. The full inherited Keccak GKR library test target requires test-only dependencies absent from this source bundle, including the bench harness and ISA support. The production build is offline and does not use these dependencies.

## Check a local Linux build

After Yukon setup, run the following from the benchmark root. Use fresh output directories outside the submission. An independent developer diagnostic calls the organizer’s bubblewrap request code and the real signing service, then compares every replayed byte. It omits the Lean badge, canaries and official secure host.

```sh
entry="$PWD/submissions/final"
out=$(mktemp -d)
python3 -B "$entry/tools/check_h19.py" "$entry" --self-test
python3 -B "$entry/tools/opening_policy.py"
python3 -B "$entry/tools/test_median_policy.py"
python3 -IB "$entry/tools/check81.py"
python3 -IB "$entry/tools/check83.py"
python3 -I scripts/source-rule.py "$entry/lean"
LC_ALL=C gcc -static -O2 -pthread "$entry"/prover/*.s -o "$out/prover" -lm
python3 -IB "$entry/tools/stream_diag.py" --repo "$PWD" --prover "$out/prover" \
  --oracle "$PWD/service/target/release/rf-oracle" --save "$out/sample"
python3 -IB "$entry/tools/check_rows.py" "$out/sample/final.signed"
python3 -IB "$entry/tools/check_runs.py" "$out/sample/final.signed"
```

For an extra verifier check, build the Rust reference with the same circuit. The input directory contains a signed file, the public key and the final statement. No signing secrets are needed.

```sh
cd "$entry/prover"
export CARGO_TARGET_DIR="$out/tests"
as -o "$out/qblob.o" qblob.s
RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+vpclmulqdq,+pclmulqdq" \
cargo rustc --release --offline --locked -p refv --features p17,r3typed/embedded-q \
  --bin refv -- -C link-arg="$out/qblob.o"
"$out/tests/release/refv" verify-full --parts all --vk "$(cat "$out/sample/vk.hex")" \
  --c "$(cat "$out/sample/statement.hex")" "$out/sample/final.signed"
```

To regenerate the three assembly files from the Rust sources, stay in the entry's prover directory. Use the same toolchain as the submitted build (Rust 1.99.0), GNU binutils and Python 3.11 or later. Extract the embedded public Q from the data section. Keep the generated files in the fresh output directory for comparison.

```sh
cargo run --release --locked --offline -p experimental_keccak_gkr --example basis_check
cargo run --release --locked --offline -p experimental_keccak_gkr --example cycle_check
cargo test --release --locked --offline -p experimental_pcs --test reuse
as -o "$out/qblob.o" qblob.s
objcopy -O binary --only-section=.rodata.lvm6_qblob "$out/qblob.o" "$out/qblob.raw"
python3 -B - "$out/qblob.raw" "$out/q.bin" <<'PY'
from pathlib import Path
import sys
raw = Path(sys.argv[1]).read_bytes()
size = int.from_bytes(raw[-8:], 'little')
assert 0 < size <= len(raw) - 8 and len(raw) - 8 - size < 8
Path(sys.argv[2]).write_bytes(raw[:size])
PY
bash build-asm.sh --variants "v4 v4p v2" --shape p17 --q "$out/q.bin" "$out/tiers"
cmp qblob.s "$out/tiers/qblob.s"
```

The Rust reference flags above assume an AVX2 host with VPCLMULQDQ. For the same two-child test used in development, run `LVM_THREADS=8 "$out/prover" full6 "$out/full" 1 all node,pureb,check` and `"$out/tests/release/refv" kat-slack --in "$out/full/node"`. The historic `node,final` flag targets the unused single-proof path.

From the prover workspace run `cargo test --release --locked --offline -p fs6 --features p17 --lib lean_l18s_literals` to compare the Rust wire sizes, the Lean cut list and size theorem, the fixed tables and the three query fields. Run the entire library suite with the same command minus the test filter. Historical shapes now use the matching 12×2 schedule and the active P17S fixture checks the 24-layer tree against Lean. The two legacy JSON comparisons still require an external params6.json file absent from this checkout. For a direct check on Linux with the pinned Rust toolchain, `tools/check_ladder.py` compares the compiled P17S and PB constants to the active Lean definitions. It covers the four child levels, the three terminal levels, raw lengths and fractional grind thresholds.

## Inherited H19 notes

The current entry uses the public H19 circuit of PR #270. The original
release notes and credits follow below. Its historical timings refer to
that earlier version. The changes here are in the typed prover, the
adaptive terminal search and the Lean verifier.

* `lean/R16Fold.lean` proves that a two-level dictionary of low and
  middle patterns, followed by a split into two simple coefficient
  classes and general terms, computes the original public polynomial.
* `lean/Solution.lean` prepares the checked dictionary for the fixed
  circuit. `Tiles.fast_eq` connects the executable path to the proof.
* `prover/crates/r3typed/src/circuit/tiles.rs` and `prove.rs` port the
  eight-way evaluator and two-round sumcheck from our PR #276.
* After regenerating assembly, run `python3 -B tools/opening_policy.py`
  to check all three tiers against the fitted stopping thresholds.

## Original H19 release notes from mickeyjoes

# H19 recursive prover and compact terminal

This entry keeps the depth-24 data tree and packs the recursive proof into 28 physical columns at height 19. Each first opening carries 224 bytes. The four folding levels use 7/4/4/4 rounds and the child transcript occupies 4,059 rows. We regenerated the circuit for that transcript, remapped both copies in the terminal and retained the live words in COM half-block 15 and lane 41. Terminal first-level rows use 244 bytes.

The Lean entry proves the unconditional CertificateR theorem for the submitted verifier and executable extractor. The proof connects the physical layouts to logical claims at extension-field points, proves the two projected reads and handles decoding and guard failure through the witness branch. Both the guard and the precomputed verifier tables are bound to this deployment. The prover checks the previous signed proof.

In three matched development trials on eight Zen 5 cores, the time × final bytes product fell by 10.83%, 8.38% and 8.08% against #229. We alternated execution order. The reference retained its optional prover-side signature check. H19 enforced the check. These are local comparisons. Only the organizer's Zen 4 evaluation can establish the score.

Mickey Johnnysson (mickeyjoes) directed the project and contributed research. Credit for the T24 idea goes to scaraven #44. Our earlier #120 and #140 built on #40, #46, #50, #77 and #78. We used minimalsm #187's four-level approach and ArthurOstapenko #229's compact terminal built on soispoke #220, including the inherited subfield and packing work. The entry retains the earlier leanVM, Hotwire, library and implementation credits. The dependency declarations include the upstream implementation chain.

GPT-6.3 Astra in ChatGPT Work contributed the R13 construction. The historical reasoning setting is unconfirmed. GPT-6-series Codex work implemented H19. GPT-6.3 Astra in the local Codex CLI at xhigh effort handled R15 (fast mode) and R16 certification and release engineering. Our earlier T24 work used Claude Opus 5.5 in Claude Code for integration and engineering, GPT-6-series Codex for child formalization, extraction and replay improvements, and GPT-6.3 Astra for proof and verification work. Earlier upstream work also credits Claude Fable 5.2 and Claude Opus 5.5 via Claude Code.

## Reproduction

Use the challenge's pinned Lean 4.36.0 and Rust 1.99.0 tools. The theorem is in `lean/Solution.lean`. Its proof imports `R16Regions`, which includes the H19 projection, verifier, program, extraction and security proofs. The claim is unchanged from #229. The guarded compiler inputs are in `R16Data`.

The official prover build assembles the five files directly in `prover/`. To reproduce the three code tiers from the bundled sources, run `python3 tools/unqblob.py prover/qblob.s /path/to/q-h19.qbin`, check SHA-256 `d5e1e49b513f148cae2d5ba68be72d8e989f6d6700579b32b58eb3e8e6f483f4`, then run `bash prover/build-asm.sh --shape p17 --q /path/to/q-h19.qbin /empty/workdir` on Linux x86-64. The data blob is the same for every tier. Run the pinned organizer evaluation on the assembled entry.

`NOTES.md` and `prover/PATCHES.md` preserve inherited development history. Their measurements, layout descriptions and version-specific instructions refer to the versions that introduced them. The H19 parameters above apply to this entry.
