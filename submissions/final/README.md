# H19 recursive prover with three short nonce runs

## Revision: re-spaced terminal lengths

This tree is PR 352 (PR 344 with two prefetches) with one change: the ten admissible final-proof lengths are now 72,784, 72,926, 73,040, 73,154, 73,268, 73,354, 73,468, 73,582, 73,696 and 73,810 bytes (`cutsBC` in `lean/R15Terminal.lean`, `PB_COMPACT_CUTS` in `fs6::params`), and the opening search's stopping tables in `r3core::open6::compact_level_budget` are refitted to them with `python3 -B tools/median_policy.py --tables`. Under the uncapped search the old lengths left a 599-byte gap below the full 73,810-byte form, which took 57 % of proofs in the model; with the new lengths the modelled mean falls from 73,499 to 73,417 bytes and the expected query search from 16.1 M to 15.6 M trials. The claim, Q, the row format, the front and the grind thresholds are unchanged. See the first section of NOTES.md. Where the text below speaks of the older lengths or a cap, it describes the earlier versions.

## Revision: prover speedups and uncapped terminal opening policy

This tree is the entry described below with prover-only changes. The claim, Q, the proof formats and every Lean
module are unchanged.

- `prover/crates/keccak_gkr/src/skip_gfni.rs`: `SkipBlock4::prep_weights` writes its plans in place and inverts
  bytes with GFNI.
- `prover/prover/src/prove6.rs`, `prover/crates/keccak_gkr/src/witness.rs`: the pool runs tree-fill blocks while the
  main thread waits for the typed witness (`TreeFill24::run_more`).
- `prover/crates/r3typed`: pooled relayout fill, no second clear of the `Com` region, rebalanced `PhiPlan::eval`.
- `prover/prover/src/{mem.rs,service.rs,stream.rs}`: `leaf.bin` mapped with `MAP_POPULATE`, one write for the final
  log line, presized SIGN request.
- `prover/crates/keccak_gkr/src/table_maps.rs`: broadcast loads replace most `vpermb` in `rows_shared`.
- `prover/crates/r3core/src/open6.rs` and `tools/`: the 599-byte release reserve is removed and the
  `compact_level_budget` tables are refitted, so the opening search may stop at the certified full form.

The first five leave every proof byte unchanged. With the last, the final proof has ten possible lengths (72,784,
72,898, 72,983, 73,040, 73,097, 73,126, 73,154, 73,183, 73,211 and 73,810 bytes); about 57 % of runs produce
73,810 bytes, the modelled mean is 73,499 bytes and the expected number of query-nonce trials falls from 27.8 M to
16.1 M. Where the text below speaks of nine lengths, a cap of 73,224 bytes or a prover that stops when the shorter
cap cannot be met, it describes the parent policy.

The final track scores elapsed proving time multiplied by final proof bytes. This entry changes the certified front and admissible length table while retaining the claim and two-block commitment of [GumbiiDigital’s PR 328](https://github.com/Layr-Labs/recursion.fast/pull/328). Its first opening carries 27 full field words and five 32-bit coordinates. On the wire each distinct row occupies 236 bytes. The keyed Merkle query contains the 27 full words, the folded values of the five narrow words and a tag. Its 237 bytes plus 32 bytes of key fit in two Keccak rate blocks. The matching verifier checks the projected queries and the representation of the original row.

The compressed front takes 14,749 bytes. The opening search reserves 599 of 59,061 payload bytes and requires a padded payload no larger than 58,462 bytes. It can produce nine final lengths between 72,784 and 73,211 bytes. The Lean verifier also recognizes the full-capacity length of 73,810. The prover stops if the shorter cap cannot be met. Run `python3 -B tools/median_policy.py` to see estimates. [The PRD](docs/PRD.md) records design decisions and reproducibility checks.

In the terminal caller, link and typed points, the prover asks for runs of 14, 19 and 21 consecutive one-bit challenges. It selects the first complete path in lexicographic order from 256 possible root nonces and four possibilities at each later draw. Every request is computed with the normal oracle and counted. Only the complete path enters the proof. When all four choices at one depth fail, the search backtracks. Proof generation stops if all root choices fail or if the run consumes 4,096 requests without completing a path. The 54 fields take 126 bits in place of 270. The three adaptive query fields still occupy 34, 36 and 44 bits. The development hook for invalidating a challenge in one of these runs also aborts. The other probes retain their logical indices.

For the pruned commitments, SIMD lane j carries rows 4j through 4j+3 of the current tile. This lets the first two levels of each subtree use direct pairs. Higher levels use the original split. The AVX-512 child path skips four alignment words and transposes the next four before reading the remaining 24 words. Scalar and boundary tests are in the keccak256 crate.

## Opening and computation changes

In the later WHIR rounds [eylonyogev’s PR 327](https://github.com/Layr-Labs/recursion.fast/pull/327) combines a pair of projections into the exact extension-field dot product consumed by the next round. This build adds an AVX2 kernel with six accumulators per pair of blocks. Ring terms keep their original bit slices. First-round projections still use the cache from [PR 326](https://github.com/Layr-Labs/recursion.fast/pull/326) for matching P17S points, and compute every other evaluation directly.

Unmasked NTT sweeps over complete vectors use a direct path when all twiddles are nonzero. The affine product loop keeps 24 accumulators in registers. The middle 22 Keccak rounds interleave independent work with unchanged dependencies. The portable checks below emulate the actual Rust vector code, validate the emitted product instructions and reverse the permutation schedule.

```sh
entry="$PWD/submissions/final"
out=$(mktemp -d)
python3 -IB "$entry/tools/check_projected.py" "$entry" --self-test
python3 -IB "$entry/tools/check_h19.py" "$entry" --self-test
python3 -IB "$entry/tools/check_runs.py"
python3 -IB "$entry/tools/check_ladder.py"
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
