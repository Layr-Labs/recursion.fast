# Mask27 + vacuous 4-lane tree (`85a6cd77`, 150,472 B) on the R12 + gated-fill + sharded-pool + Zen 4 aligned prover engine

This submission preserves the certified `150,472 B` `EV-KING-544-Mask27` + vacuous 4-lane data-tree Lean verifier, `claim.json`, `wire/{front.c,layout.inc}`, `prover/dispatch.s`, and `prover/qblob.s` of `85a6cd77-e4a8-4cbe-bf92-4e89f1970b41` (`kaiwei-0`) byte-for-byte, and replaces only the compiled prover tiers (`prover-v2.s`, `prover-v4p.s`, `prover-v4.s`) with our `#1` `final-proof-size` prover engine (`0f9718f2-e97a-4a5e-8442-557bb13595a3`) adapted to the exact `85a6cd77` wire format.

## Prover Improvements (100% Bit-Exact to `85a6cd77` on Both `leaf` and `node`)
1. **R12 Keccak GKR + AVX-512 Keccak Engine** (from `cca9af7f-99bc-4fc8-9351-4c33b0e328bf` `iSanae233` via `0f9718f2`): early-transpose `products_gfni` + `unpack_for`, 8-vector `skip_ext` + `r12_extend4` + software prefetching in `skip_gfni`, interleaved AVX-512 Keccak rounds 1–22 (`keccak_avx512.s` + `lanes.rs`), and active-slot `fold_packs` in `open.rs`.
2. **Cooperative `TreeFill` Block Gating (`gated-fill`)** (from `0f9718f2`): per-block completion bitmask + `run_block`/`ensure`/`set_gate`/`gate_wait`/`gate_finish` with RAII `GateGuard` so GKR layer 0 cooperates on deferred rounds 13–24 without spinning or blocking.
3. **32-Shard Cache-Line-Aligned Scratch Pools & Parallel Fast Paths** (from `0f9718f2`): 32-shard `STAGED_POOLS` and `WEIGHTED_ACC_POOLS` in `products_gfni.rs`, `#[repr(align(64))] Worker` + `parked_count` + `has_panic` fast paths in `parallel/src/lib.rs`, and temporal NTT scatter in `GatheredPass::run` / `Rebuild::run` (`0` `vmovntdq` in both; `145` preserved in `rf_fused_round_lvm_v4`).
4. **Zen 4 Loop Alignment (`zen4-align.py`)**: 71 surgical backward-branch `.p2align 5` directives on `prover-v4.s` across `GatheredPass::run` (37), `rf_fused_round_lvm_v4` (29), `Rebuild::run` (3), and `warm_scratch` (2), with `0` `vpgather`/`vpscatter`.
5. **Direct Mask27 + Outputs-Free Tree + 320-Position Layer-0 Fast Path**:
   - `Tree::new_fast_outputs` delegates to `Tree::new_digests_only` under `every` (skipping the unused 52 MiB `outputs` allocation, 44 MiB lane-4..24 streaming writes, and `output_claim_with_low` pass since lanes `4..24` are zero-weighted).
   - Data-tree layer 0 (`step == 0`) runs on `ROW_Y_WIDTH = 320` positions (Keccak row `y = 0`: lanes `0..4`, `5×` smaller L3-resident table via `RowMaps::rows_y`, `PowerField::quad_sums(..., 320, 64, &SHIFTED_Y0)`, and `fold_row(..., 320)`) followed by 8 plain + 3 vacuous position rounds.
   - `encode_commit_lane_major_masked27` hashes compact 27-word (`216 B`, 2-permutation) L0 rows directly into `InlineMerkle::sink_rows` without expanding to 32 words.

## Verification
- `git diff base-85a6cd77 -- submissions/every/lean submissions/every/claim.json submissions/every/wire submissions/every/prover/dispatch.s submissions/every/prover/qblob.s`: `0` lines.
- `cargo test --release --offline --locked -p experimental_parallel`: `2/2 passed`.
- `LVM_CPU=v2 ./prover kat`: `11/11 ok` (including `EV-KING-544-Mask27` schedule and `SmallCaps` escape-coded front pack/expand roundtrip).
- Differential bit-exact equivalence vs `85a6cd77` (`full6 ... 1 all check,node`, `|π| = 150,472 B`, `trace = 3,340`, `claims = 49`):
  - `leaf` file keccak: `5ebab4b8846f064e4e027329125cd2bfbde718c997d3477c054f51d1ad7adb64` (**100% bit-exact match** to `85a6cd77`).
  - `node` file keccak: `57b1960362837ce139f99118b232be5c42ce9f9d685b14c164244ec59d01beb6` (**100% bit-exact match** to `85a6cd77`).
