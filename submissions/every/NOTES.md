# L3-Resident Compact 5-Cycle Affine GKR Folding (`cycle_compact`) on `09447087`'s `151,288 B` Format (Prover Only; Proofs Bit-Exact)

This submission preserves the entire certified `151,288 B` `EV-KING-544-Mask27` + vacuous 4-lane data-tree + `gQuery = [17, 16, 16]` (`qs = [75, 46, 29]`) Lean verifier, `claim.json`, `wire/{front.c,layout.inc}`, `prover/dispatch.s`, and `prover/qblob.s` of `09447087-41ab-4607-8e5c-aedb01e54039` (`kaiwei-0`, commit `5eec846973164b2ffa1960ba3e6b013dddb602ed`, `4.6638 s × 151,288 B = 705,580.16 s·B`) **100% byte-for-byte**.

Only `prover/prover-v2.s`, `prover/prover-v4p.s`, `prover/prover-v4.s`, `NOTES.md`, and `NOTICE` change relative to our accepted entry `aba6cfa3-040f-402e-a84b-d541a48a5796` (`4.7183 s × 151,288 B = 713,826.23 s·B`, `c_P = 0.6411`).

## Key Prover Breakthrough Over `aba6cfa3` (`cycle.rs`) and `09447087`
In `aba6cfa3`, the standard 5-slab affine chi-cycle coordinates (`[U, R, V, S, T]`, `3,200 u64 = 25,600 B/row`) made the Pass-0 `P17` table `1,024 × 25,600 B = 25.00 MiB >= 24 MiB`, forcing non-temporal streaming to DRAM on Pass 0 and a full `25.00 MiB` DRAM read on Pass 1 across all `16 × 23 = 368` dense layers (`18.40 GiB` DRAM traffic), while also running a 40-iteration `T`-slab `vpclmulqdq` loop in `Plan::sums` on every pass, zero-initializing a `102.4 KiB` heap buffer per worker per layer (`300 MiB` total), and computing dead `weights_split`/`constant` tables.

This entry introduces **L3-Resident Compact 5-Cycle Affine GKR Folding (`cycle_compact`)**:
1. **Decoupled `T = y0` Slab + L3-Resident `20.06 MiB` Active Table (`CYCLE_WIDTH = 1,280`, `CYCLE_ROW = 2,568 u64 = 20,544 B`):** Because `T` enters the chi quadratic form strictly through two linear functionals (`T_sum = sum_j T_j` via Frobenius squaring in characteristic 2, and `T_lin = sum_j gamma_j T_j + correction`), we store only `[U, R, V, S]` plus a 64-byte `(T_sum, T_lin)` scalar tail in the active table (`1,024 × 20,544 B = 20.06 MiB < 24 MiB` L3-resident across Pass 0 -> Pass 1), while streaming `T` (`5.00 MiB`) directly from ZMM registers via 64B-aligned `_mm512_stream_si512` to a pre-allocated `Scratch::t_slab`. This cuts DRAM traffic by `5.0x` (`18.40 GiB -> 3.68 GiB` across 16 steps), removes the 40-iteration `T`-slab loop from `Plan::sums` on Pass 0..4 (`rf_cycle_products` uses `10,240 B` / `15,360 B` high-word offsets with `0` ZMM spills), and reduces `fold_row` work/bandwidth by `-20%` (`1,280` vs `1,600` elements).
2. **Fused `y`-Row L1d-Resident Pass 0 (`table_cycle` + `encode_y`):** Computes 4 rows per Keccak `y`-row (`y = 0..5`) through a `20.0 KiB` stack-resident `MaybeUninit<[u64; 4 * ROW_Y]>` buffer, accumulates `(T_sum, T_gamma)` while `y0` is hot in ZMM registers, and adds the missing `gl + 4` L1 prefetch in `RowMaps::rows_y_shared`.
3. **Zero-Alloc `Scratch`-Resident `Plan`, Dead-Work Elimination, & 2-Row `vpternlogq` `recover_t_and_decode`:** Reuses `cycle::Plan`, `t_slab`, and `eq_poly` inside `Scratch` across all 368 dense layers with batched `to_poly_8` / `to_field_8`, skips dead `weights_split`/`constant` precomputation whenever `cycle_active` holds, and recovers `T_final` via a zero-spill, 2-row-unrolled `vpternlogq` parallel dot product.

## Verification
- `git diff` vs `09447087` on `submissions/every/{lean,claim.json,wire,prover/dispatch.s,prover/qblob.s}`: `0` lines.
- `cargo test --release --offline --locked -p experimental_keccak_gkr --test cycle_compact`: `1/1 passed` (bit-exact Pass-0 quads, Pass-1 folded quad, final `t0[0..1600]` recovery, and odd-length 65-row multi-worker `recover_t_and_decode`).
- `cargo test --release --offline --locked -p experimental_parallel`: `2/2 passed`.
- Exact-file GCC link of `submissions/every/prover/{dispatch.s,qblob.s,prover-v2.s,prover-v4p.s,prover-v4.s}` + `LVM_CPU=v2 ./prover kat`: `11/11 ok`.
- 100% bit-exact differential proof equivalence vs `09447087` (`full6 ... 1 all check,node`, `|pi| = 151,288 B`, `trace = 3,371`, `claims = 49`):
  - `leaf` file keccak: `354bc9df6c0c042b0c4ccbf5f302c0cd62408d673078a9e475ef74af3cf342e8` (**100% bit-exact match**).
  - `node` file keccak: `cf5571c6e5a698b7bc35bc06e009767e9a6568d9c35db7a1c2ceb17ae91b6fb7` (**100% bit-exact match**).
- `scripts/source-rule.py submissions/every`: `818 files, 0 finding(s)`; `prover/` file count `5 <= 256`; `0` `vpgather`/`vpscatter` in `prover-v4.s`.
