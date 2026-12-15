# H19 with balanced child WHIR projections, a four-lane data tree and a bipartite terminal

This entry combines [PR 404](https://github.com/Layr-Labs/recursion.fast/pull/404) and [PR 408](https://github.com/Layr-Labs/recursion.fast/pull/408) with the prover sources in [PR 403](https://github.com/Layr-Labs/recursion.fast/pull/403). All 16 steps hash fresh data and the proof still covers 4,194,288 Keccak-256 outputs. The signed container carries a 246,040-byte proof on intermediate steps. The final proof has one of nine permitted lengths, from 72,392 to 73,120 bytes.

## Data tree

The first data-tree claim gives nonzero weight only to the four digest lanes. As in kaiwei-0’s PR 404, the transcript absorbs the 21 remaining words and draws five coordinates. The prover emits zero for each of those words. The certificate, prover and independent reader evaluate at `(r0,r1,0,0,0)`. All 24 rounds, the complete witness and the full-state sponge argument remain in use. Keep the seven changed Lean modules in sync with `prover/qblob.s`. Two lane-weight tables in the recursive circuit now use zero for three coordinates. The supplied circuit changes 62 operands and adds 248 entries to the class table in `R16Data`.

The new Rust path retains four digest words per row and skips the 50 MiB whole-output table at 262,144 rows. Its AVX-512 loop processes eight leaves or parents together, with smaller batches at the top of each subtree. The portable path reuses the digest builder. Deferred witness generation still reads every needed input. The integration test compares every digest, the root and the reference inputs against the full-state construction.

Chi takes both cyclic neighbours from the same group of five lanes. The quad calculation keeps the 1,600-position stride and handles a five-lane prefix only if both its weights and constants vanish outside that prefix. Otherwise it uses all 25 lanes. The AVX-512 Skip pass makes its own zero-tail check and keeps the original tag indices. The remaining GKR and sponge layers can use the original dense kernels.

## Fresh input and raw words

This version borrows a whole number of 32-byte input blocks as four native words each when the target is little-endian and the slice is sufficiently aligned. The existing checked cast enforces those conditions. An unaligned slice or another byte order selects an owned buffer of decoded words. A partial block is rejected. A borrowed input stays alive through the last deferred tree reader. Only the owned buffer can go to the heap release hook.

With AVX2 the raw stack writer assigns disjoint intervals of 2,048 parent rows and 2,048 leaf rows to each task. It transposes contiguous four-word digests, writing both children into the original eight columns. Row zero receives a zero left child and the digest of row one on the right. Fresh leaves occupy the low four columns and the writer fills the high four with zeros even on newly allocated memory. The scalar implementation remains available on the portable tier. The terminal proof, hash function, transcript and certificate are unchanged by the memory layout.

## Balancing the seven child WHIR rounds

PR 327 introduced the paired WHIR projections retained in this family. The first child opening works over 28 lanes of 131,072 field elements. For a paired projection the old minimum of 32 blocks gives just four work units once a single pair remains. Half the eight workers can sit idle. The new minimum of 16 applies only to paired projections on this child shape with eight workers. Rounds 2 through 7 have 56, 32, 16, 8, 8 and 8 tasks. The first round, terminal proof and other pool sizes keep the original scheduling rule.

Each range has its own projection accumulator and resets its repeat state. The preceding value for a shifted coefficient at a new range boundary comes from the same folded value as the last coefficient of the previous block. This makes the split independent of what ran on another worker. The final sum gathers the partial results in lane order. The finite-field calculation is exact. No claim, challenge, proof length or query changes.

## Terminal

Baker272’s PR 408 budgets the final Fiat–Shamir groups at 2047 · 2⁻¹³⁹. The child budget stays at 1792 · 2⁻¹³⁹. The merged proof takes their maximum and includes the bipartite binding term. Both stopping tables and the fold, batch and query targets come from that same revision. The procedure still selects the shortest admissible length after the query search. Bounded native searches can fail. The perfect-completeness theorem applies to the honest witness encoder defined in Lean.

## Inherited implementation from PR 403

The typed evaluator already computes the 1,024 Keccak-f transitions in the X suffix of each linked P17S chain. This build retains those pairs for the following rerun. It checks all 7,168 STREAM messages and compares all 25 input lanes of every X row before the first write. At a fresh row the capacity is zero. At a continuation the previous verified output supplies the carry. Induction on these rows gives the same state as evaluating the deterministic permutation again. The first changed input selects the same suffix for Y writes as the original rerun. Any unmatched word, layout or count selects the complete rerun. The final joined Shape-B chain still uses the ordinary rerun. The cache is private to one solve.

The compact 16-byte direct row descriptor, public ring basis, 28-word P17S transform and T24 kernel come from [PR 383](https://github.com/Layr-Labs/recursion.fast/pull/383). The shorter in-memory stride omits the four zero padding words before each 224-byte child row. Raw windows that need tagged leaves decline the packed fast path. The distinct projected 237-byte terminal leaves use the original 224-bit labels with alternating node tags. The revised independent scalar test covers depths 5, 6 and 7, misalignment, incomplete groups and unchanged guards.

## Rebuild and check

In this directory on Linux with the pinned Rust tools and the assembler available, run the following. Use a new scratch directory so the installed files remain available for comparison.

```sh
out=$(mktemp -d)
python3 -IB tools/check_projected.py . --self-test
python3 -IB tools/check_h19.py .
python3 -IB tools/keccak_schedule.py --self-test
python3 -IB tools/check_t24.py
python3 -IB tools/check_t24_bytes.py
python3 -IB tools/check_ladder.py
python3 -B tools/test_median_policy.py
python3 -IB tools/unqblob.py prover/qblob.s "$out/q.bin"
(
  cd prover
  bash build-asm.sh --variants "v4 v4p v2" --shape p17 --q "$out/q.bin" "$out/tiers"
  for asm in qblob.s dispatch.s prover-v4.s prover-v4p.s prover-v2.s
  do
    cmp "$asm" "$out/tiers/build/$asm"
  done
  export CARGO_TARGET_DIR="$out/test"
  export RUSTFLAGS="-C target-cpu=native"
  cargo test --release --locked --offline -p experimental_keccak_gkr --test r6_tree
  cargo test --release --locked --offline -p keccak256 --test quartet
  cargo test --release --locked --offline -p fs6 --features p17 --lib window_tests
  cargo test --release --locked --offline -p fs6 --features p17 --lib lean_l18s_literals
  cargo test --release --locked --offline -p r3core --features fs6/p17 --lib ring_basis_weights_match_direct
)
"$out/tiers/build/prover" kat
```

Byte comparisons of generated assembly require the same compiler and assembler versions. For the official submission the organizer uses the five installed assembly files under `prover/`. The tests above complement the organizer's full certificate, timed proving run and isolated replay. Two separate legacy FS6 JSON checks require the optional P17 params6.json fixture. See [the development record](docs/PRD.md) for the selection and verification details. The remaining sections below are historical notes.

# H19 with six correction selectors and paired weighting

The final encoding uses a 14,696-byte front. It retains 1,818 aligned data words (the Hotwire pointer bit-slice that is zero by construction is not sent), a fixed eight-byte header and all query and commitment checks. After the data, six 10-bit selectors precede 1,092 nonce bits, with no padding bit. Another 48 nonce bits are in the header. The earlier version used 33 more bytes.

For 139 early two-bit challenges the prover stores the four low bits of each nonce. Selector zero leaves all words alone. A positive selector c adds 16 modulo 2⁶⁴ at logical word 193 + c after unpacking the base words and copies. Repeating an index adds another 16. The producer uses this only for nonce overflows. The verifier and extractor also agree on unusual encodings such as selectors that address data or a copied slot. Header and Merkle caps cannot be changed. The verifier checks the resulting transcript.

Three runs of 14, 19 and 21 one-bit challenges use an eight-bit root, two-bit intervening choices and one-bit choices at the final eleven positions of each run. The search tries complete paths in lexicographic order with a 4,096-request bound per run. The three adaptive opening queries have 29, 28 and 28 bits (L0, L1, L2). The saving is 139 + 33 + 24 − 60 = 136 bits, and the narrow layout below removes 159 more.

Narrow layout (step 16 only, prover side): §6.3, §6.4a and §6.4b are each one rewindable section. Inside them the early two-bit nonces send four bits (more than six selector steps of 16 in total is a miss), the twelve Hotwire row nonces six bits, the two typed one-shot one-bit nonces four bits and the typed four-bit nonce seven bits. The least passing nonce stays the nonce. When one does not fit, the prover rewinds the section and proves it again with the section's first ground group taking its next passing nonce, which the verifier accepts like any passing nonce. Under independent draws the section rerun estimates are 7.7e-5 for §6.3, 9e-4 for §6.4a and 2.3e-3 for §6.4b, with a sum of about 0.33%. `LVM6_NARROW_FORCE=n` forces a rewind of the n-th section for testing. Each query width keeps the probability that no nonce below 2^w meets its level's target under 1.4e-16 (tools/projected_risk.py).

Shape-B Merkle labels are 224 bits. A pruned sibling of the three final opening batches is sent as 28 aligned bytes (digest bytes 0 to 23 and 28 to 31) where the earlier version packed 228 bits. A node query is the two trimmed children (bytes 24 to 27 cleared) followed by a level-parity tag: `0x01` on even levels (65 bytes) and `0x02 0x02` on odd levels (66 bytes), level 0 being the parent of the leaves. Leaf queries are unchanged in content (the 237-byte projected first-level leaf, and `row ‖ 0x00` at 257 and 513 bytes for the other two levels) and caps stay full 32-byte roots. The construction, its tags and its potential argument come from [PR 370](https://github.com/Layr-Labs/recursion.fast/pull/370); the Lean modules `Bipartite*` and `BipLength*` and the rewritten `TruncatedReplayB`, `CompactB*`, `R15*` and `R16*` modules certify it for this entry's verifier and extractor. `tools/check_bip.py` recomputes every Merkle answer of a signed final proof with its own Keccak and checks the layout above without calling any Rust.

The search may use the whole 58,424-byte payload and can emit exactly nine final lengths, spaced 84 to 140 bytes apart. They are 72,392, 72,476, 72,560, 72,644, 72,728, 72,812, 72,896, 72,980 and 73,120 bytes. The prover pads each proof to the shortest of them that holds its payload. A byte ceiling below the full form costs more search time than it saves in bytes. The search can fail if a nonce does not fit the encoding or its search budget is exhausted. The probability estimates in the tools assume independent draws. The Lean completeness theorem concerns the specified honest prover. It does not turn statistical estimates about the optimized executable into formal guarantees. The `lean/` directory holds 1,014 modules: sixteen modules with a single importer were folded into that importer, and six were added.

## CPU changes

This revision also takes three prover-only changes from [PR 359](https://github.com/Layr-Labs/recursion.fast/pull/359): the cheaper `PowerField` set-up, the tiled typed fold, and the 8-way Keccak kernel with a ternary θ and a χ that saves one register copy per row. The two kernel rewrites are extended to round 0, the last full round, the digest row and the proof-of-work χ. None of them changes an output byte.

From [PR 377](https://github.com/Layr-Labs/recursion.fast/pull/377) it takes the direct evaluation of recurring rows in the serial typed witness and the reuse of zero-input Keccak blocks in the sponge and GKR witnesses, without that entry's reordered Keccak kernel. Each shortcut is taken only after checking the actual inputs, so outputs are unchanged.

The last transpose step is implicit. A vector retains two adjacent low words, a second vector their high words. Six carry-less multiplications select the halves for two weighted outputs. The shared exclusive-or supplies both mixed products. A compile-time partition check and an independent arithmetic test cover all 47 rank results. The GKR stage writes these results in place. It borrows the completed array directly from the same storage to avoid an 8 KiB copy before weighting.

This build draws the row broadcasts, byte inverses, parallel typed claims and signature buffer sizing from [PR 344](https://github.com/Layr-Labs/recursion.fast/pull/344). The low tiles stay in their vector representation between passes. They use disjoint mutable slices of spare capacity, and the worker pool joins before the vector publishes its length. The tree and sponge stages adapt the dot products and affine cycle of [PR 347](https://github.com/Layr-Labs/recursion.fast/pull/347). This version retains the existing ring projections and does not use the 99,746-byte terminal proof from that entry.

### Reproduce the CPU checks

From the benchmark root on x86-64 Linux with Rust, Python and the vendored dependencies, run the following commands. These portable tests check arithmetic and the generated assembly separately. A native run on the official CPU is needed for the wall-time comparison.

```sh
(
  cd submissions/final
  out=$(mktemp -d)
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

The affine kernel now accumulates the three linear terms locally and merges their results after the last 40 positions of eight elements each. The dense transform materializes five separate columns before evaluating six residue points. The assembly checker follows both loops and counts input and output addresses, vector stack accesses and arithmetic instructions. The measurements are static counts. The outer kernel, memory hierarchy and parallelism also determine elapsed time.

The final track scores elapsed proving time multiplied by final proof bytes. This entry changes the certified front and admissible length table while retaining the claim and two-block commitment of [GumbiiDigital’s PR 328](https://github.com/Layr-Labs/recursion.fast/pull/328). Its first opening carries 27 full field words and five 32-bit coordinates. On the wire each distinct row occupies 236 bytes. The keyed Merkle query contains the 27 full words, the folded values of the five narrow words and a tag. Its 237 bytes plus 32 bytes of key fit in two Keccak rate blocks. The matching verifier checks the projected queries and the representation of the original row.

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
