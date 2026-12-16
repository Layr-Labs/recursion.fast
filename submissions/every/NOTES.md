# 5-Lane Chi-Cycle Affine GKR Folding (`cycle.rs`) + R12 Kernels on `09447087`'s `151,288 B` Format (Prover Only; Proofs Bit-Exact)

This submission preserves the entire certified `151,288 B` `EV-KING-544-Mask27` + vacuous 4-lane data-tree + cheaper WHIR query/grinding ladder (`gQuery = [17, 16, 16]`, `qs = [75, 46, 29]`) Lean verifier, `claim.json`, `wire/{front.c,layout.inc}`, `prover/dispatch.s`, and `prover/qblob.s` of `09447087-41ab-4607-8e5c-aedb01e54039` (`kaiwei-0`, commit `5eec846973164b2ffa1960ba3e6b013dddb602ed`, `4.6638 s × 151,288 B = 705,580.16 s·B`) **100% byte-for-byte**.

Only `prover/prover-v2.s`, `prover/prover-v4p.s`, `prover/prover-v4.s`, `NOTES.md`, and `NOTICE` change.

## Key Prover Upgrade Over `09447087`
`09447087` ported iSanae233's R12 kernels (`cca9af7f-99bc-4fc8-9351-4c33b0e328bf`) into its older `eeffa34c` workspace, which explicitly lacked the **5-lane chi-cycle affine coordinate GKR layer plan (`cycle.rs` / `rf_cycle_products`)** (`0` occurrences in `09447087`'s `prover-v4.s`).

This entry builds the three CPU tiers from the clean `66e4350b-036c-491a-b1bb-42c0ccc423db` (`soispoke`) + `cca9af7f-99bc-4fc8-9351-4c33b0e328bf` (`iSanae233`) prover workspace (combining **both** R12 and `cycle.rs` / `rf_cycle_products` across all `16 × 23 = 368` dense data-tree layers, while preserving full non-temporal `vmovntdq` NTT streaming stores in `GatheredPass::run` and `Rebuild::run`), adapted strictly to `09447087`'s `151,288 B` wire format:
1. **5-Lane Chi-Cycle Affine GKR Layer Plan (`cycle.rs` / `rf_cycle_products`)**: active on all 23 dense data-tree layers (`step = 1..24`) per step (`7` `rf_cycle_products` references in `prover-v4.s` vs `0` in `09447087`).
2. **R12 Per-Step Kernels (`cca9af7f`)**: early-transpose `products_gfni` + `unpack_for`, 8-vector `skip_ext` + `r12_extend4` + prefetching in `skip_gfni`, interleaved AVX-512 Keccak rounds 1–22 (`keccak_avx512.s` + `lanes.rs`), and active-slot `fold_packs` in `open.rs`.
3. **Outputs-Free Data Tree & 320-Position Layer-0 Table**: `Tree::new_fast_outputs` delegates to `Tree::new_digests_only` under `every` (skipping the unused 52 MiB `outputs` buffer and lane-4..24 stores), and data-tree layer 0 (`step == 0`) builds/folds a 320-position (`ROW_Y_WIDTH`, Keccak row `y = 0`) L3-resident table via `RowMaps::rows_y`, `quad_sums(..., 320, 64, &SHIFTED_Y0)`, and `fold_row(..., 320)`, followed by 8 plain + 3 vacuous position rounds.
4. **Direct `Mask27` `216 B` L0 Commitment & `wire/layout.inc` Front Codec**: hashes compact 27-word (`216 B`) rows directly into `InlineMerkle::sink_rows` without 32-word expansion, and ports `wire/front.c` + `wire/layout.inc` (`151,288 B`, `86,952 B` payload cap, `L0_LIM = 43,960`, `L1_CUM = 70,784`) verbatim.

## Verification
- `git diff base-09447087 -- submissions/every/lean submissions/every/claim.json submissions/every/wire submissions/every/prover/dispatch.s submissions/every/prover/qblob.s`: `0` lines.
- `cargo test --release --offline --locked -p experimental_parallel`: `2/2 passed`.
- `LVM_CPU=v2 ./prover kat`: `11/11 ok`.
- 100% bit-exact differential proof equivalence vs `09447087` (`full6 ... 1 all check,node`, `|π| = 151,288 B`, `trace = 3,371`, `claims = 49`):
  - `leaf` file keccak: `354bc9df6c0c042b0c4ccbf5f302c0cd62408d673078a9e475ef74af3cf342e8` (**100% bit-exact match** to `09447087`).
  - `node` file keccak: `cf5571c6e5a698b7bc35bc06e009767e9a6568d9c35db7a1c2ceb17ae91b6fb7` (**100% bit-exact match** to `09447087`).
- `scripts/source-rule.py submissions/every`: `818 files, 0 finding(s)`; `prover/` file count `5 <= 256`; `0` `vpgather`/`vpscatter` in `prover-v4.s`.
