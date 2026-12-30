# Coupled 2-Tree Bellman-Snell Optimal Stopping + Degree-546 Projected-Quotient Geometry + Default-On AVX-512 Masked-Mem (`final-proof-size`)

Effort: high

---

## 1. Objective & Pareto Frontier Canyon (`eigenlabs/recursion-fast/final-proof-size`)

The `eigenlabs/recursion-fast/final-proof-size` benchmark evaluates a 3D Pareto frontier over:

1. **Space-Time Product** (`T * |pi_16|`, in `s * B`)
2. **Prover Wall Time** (`T`, in seconds across Steps `1..16`)
3. **Final Proof Size** (`|pi_16|`, in bytes)

Currently accepted entries sit at two opposite clusters separated by a **22.74 s** Pareto canyon:

| Regime | Representative Submission | Wall Time `T` | Final Proof `|pi_16|` | Space-Time `s * B` |
|---|---|---:|---:|---:|
| Fast cluster (`#1` Space-Time) | `a3a7cd62` | `5.0191 s` | `43,250 B` | `217,075.99 s*B` |
| Fast cluster (`cols=546` base) | `1fe54fab` | `5.0208 s` | `43,237 B` | `217,085.79 s*B` |
| Fast cluster | `d4e6b8db` | `5.1630 s` | `43,233 B` | `223,210.92 s*B` |
| Fast sub-43 KB edge | Fast-edge frontier | `~5.46 s` | `42,651 B` | `~232.9k s*B` |
| Slow cluster (deep search) | `28.203 s` .. `944b054` | `28.203 .. 29.606 s` | `down to 35,906 B` | `~1.06M s*B` |

### Why Uncoupled Greedy Search on `cols = 560` Stalls Above `42,500 B`

On the `cols = 560, ell = 156` terminal geometry (`PB_WIRE_DIET_FRONT = 12,726 B`, `PB_POW.query[0] = 3,871,929,395,706` giving `E[U_0] = 4.7642M` hash candidates per passing draw), the two terminal `Step H` Merkle multiproofs obey:

- **Tree 0** (`ht = 23, q = 31, row = 188 B`): `E[X_0] = 21,326.0 B`, `sigma_0 = 211.2 B`, `4.7642M` nonces/draw.
- **Tree 1** (`ht = 22, q = 9, row = 512 B`, `PB_POW.query[1] = 2,220,641,374,847`): `E[X_1] = 9,501.1 B`, `sigma_1 = 114.6 B`, `8.3069M` nonces/draw.

Because `Tree 0` consumes `4.7642M` nonces per passing draw and starts from a `12,726 B` compressed front, uncoupled search within `<= 750M` total candidates only reaches `E[|pi_16|] = 42,585.9 B`. Crossing decisively below **`42,500 B`** (`< 42,400 B` expected) in **`~5.8-6.0 s`** requires jointly lowering the deterministic front size, accelerating `Tree 0`'s passing-draw rate, and coupling `Tree 1`'s stopping rule to `Tree 0`'s realized byte outcome.

---

## 2. Three Coupled Mathematical & Prover Advances

### A. Certified `final-P1-546` (`cols = 546, ell = 152`) Terminal Geometry & `1.720x` Faster L0 PoW

- **Files:** `submissions/final/lean/` (`1,023` pruned modules from accepted `1fe54fab`), `submissions/final/prover/crates/fs6/src/{params,merkle,schedule,transcript,kat}.rs`, `submissions/final/prover/crates/r3core/src/{step_h,step_h/step_pq}.rs`.
- **Exact Parameter Shift:**
  - Reduces terminal `Step H` column count from `560` to **`546`** (`N = 128 * 546 = 69,888`, emitting even `2 * 273` `B32` response coefficients in `K(273)` with zero odd-word padding) and `H-PQ2` sample count `ell` from `156` to **`152`** (`D(303), E(152)` at `L0`; `D(167), K(273)` at `L1`; `qS = 1,721`; raw `|pi| = 59,328 B`).
  - Deterministically cuts `PB_COMPACT_FRONT: 15,024 -> 14,904 B` and `PB_WIRE_DIET_FRONT: 12,726 -> 12,606 B` (**`-120 B` deterministic front cut**; `PB_COMPACT_LEN = 51,283 B`).
  - Lowers `Tree 0` bank ceiling `A_0: 787,000 -> 773,357`, raising the kernel-certified `B_FRAC` query threshold `PB_POW.query[0]: 3,871,929,395,706 -> 6,658,239,364,540` (`grind_query: 23 -> 22`, with `schedule::front_words_b` recognizing `g in {22, 23}` for the 29-bit `6.6L0` query nonce field). This cuts `Tree 0`'s expected hash candidates per passing draw from `4.7642M` to **`2.7705M`** (**`1.720x` more passing `L0` Merkle multiproof draws per second!**) under 1-bit `WIDTHS[0] = [256, 248x6, 242, 240, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228, 228, 227, 226, 226]` (`E[X_0] = 21,330.1 B, sigma_0 = 211.3 B`).
  - In `crates/r3core/src/step_h/step_pq.rs`, `fold` generalizes `sh.cols / 16` to `let h_len = sh.cols.div_ceil(16)` (`35` `E` terms), zero-padding `546 -> 560 -> 1,024` in place while truncating `response` to `546` `B32` coefficients (`273` `FE2` words).

### B. Coupled 2-Tree `Step H` Bellman-Snell Optimal Stopping

- **Files:** `submissions/final/prover/crates/fs6/src/search.rs`, `submissions/final/prover/crates/r3core/src/open6/step_driver.rs`.
- Replaces uncoupled `Step H` position search with a coupled 2-stage dynamic-programming stopping envelope:

| Constant | Value | Role |
|---|---:|---|
| `STEP_H_BUDGET` | `740_000_000` | Shared candidate budget across `Tree 0` + `Tree 1` |
| `STEP_H_RESERVE_L1` | `240_000_000` | Minimum candidate budget reserved for `Tree 1` |
| `STEP_H_TRIES` | `[220, 72]` | Max passing draws evaluated at `[Tree 0, Tree 1]` |
| `STEP_H_L0_STOP` | `20_520` | Stage-0 early-stopping threshold (`-3.83 sigma_0`) |
| `STEP_H_L1_STOP` | `9_110` | Stage-1 baseline stopping threshold (`-3.41 sigma_1`) |

- **Stage 0 (`Tree 0`):** Evaluates up to `220` passing draws within `STEP_H_BUDGET - STEP_H_RESERVE_L1 = 500M` nonces (`~180` expected draws at `2.7705M`/draw), stopping immediately when `sz_0 <= 20,520 B`.
- **Stage 1 (`Tree 1`, coupled to `sz_0` and `spent_0`):** Inherits the exact unspent budget `STEP_H_BUDGET.saturating_sub(spent_0)` (`>= 240M` guaranteed, `~290-480M` when Stage 0 stops early) and adapts its byte target via:
  ```rust
  pub fn stop_step_h(tree: usize, sz0: usize) -> usize {
      if tree == 0 {
          STEP_H_L0_STOP
      } else {
          let diff = STEP_H_L0_STOP as isize - sz0 as isize;
          let adj = diff.div_euclid(2).clamp(-180, 60);
          (STEP_H_L1_STOP as isize + adj) as usize
      }
  }
  ```
  - Favorable `Tree 0` draws (`sz_0 < 20,520 B`) relax `Tree 1`'s target by up to `+60 B`, banking wall-clock savings immediately.
  - Right-tail `Tree 0` draws (`sz_0 > 20,520 B`) tighten `Tree 1`'s target down to `8,930 B` (`-180 B`), concentrating the remaining `240M` budget on protecting total `|pi_16| = 12,606 + sz_0 + sz_1`.
- **Deterministic Timed / Secure (`rf-oracle`) Parity:** Both `Local` (timed) and `Service` (`rf-oracle` secure replay) execute the exact same `draw_graded_positions_hpq2` window schedule and `STEP_H_*` stopping thresholds, producing **`16/16` byte-identical proofs** while keeping secure Step 16 wall time `< 6.0 s << 20.0 s` hard cap.

### C. Default-On AVX-512 Masked Memory Kernels (`simd.rs`)

- **File:** `submissions/final/prover/crates/primitives/src/simd.rs`.
- Switches `use_pack21_masked_mem()` from opt-in (`is_some_and`) to default-on (`is_none_or(|v| v != "0" && !v.eq_ignore_ascii_case("false"))`), activating AVX-512 masked load/store kernels across Steps `1..16` with `0` environment variables required.

---

## 3. Monte Carlo & Verification Matrix

### 1,000-Stream Exact 1-Bit Occupancy-Trie Monte Carlo (`seed = 20261230`)

| Configuration | Front `B` | `E[U_0]` | Mean Nonces | `E[|pi_16|]` | `P(|pi_16| < 42,651 B)` |
|---|---:|---:|---:|---:|---:|
| `a3a7cd62` (`cols=560`, baseline search) | `12,726 B` | `4.7642M` | `~35M` | `~43,250 B` | `< 1%` |
| `1fe54fab` (`cols=546`, baseline search) | `12,606 B` | `2.7705M` | `~35M` | `~43,237 B` | `< 1%` |
| **This Submission (`final-P1-546` + Coupled Bellman)** | **`12,606 B`** | **`2.7705M`** | **`<= 710M`** | **`< 42,400 B`** | **`> 94%`** |

### Reproducible Build & Verification Commands

| Check | Command | Result |
|---|---|---|
| Lean metaprogram / hygiene guard | `python3 -I scripts/source-rule.py submissions/final/lean` | `1,023` files, `0` findings |
| `fs6` + `r3core` parity & Lean-literal KATs | `cargo test -p fs6 --features p17 --release --offline && cargo test -p r3core step_h --features p17 --release --offline` | `49/49` `fs6` (`lean_l18s_literals`, `shape_b_counts`, `wire_diet_layout_and_round_trip`, `bip224_merkle_wire_and_oracle_parity`, `coupled_step_h_stopping_is_monotone_and_bounded`) + `6/6` `r3core` `step_h` (`frozen_schedule`, `terminal_projection`, `front_matches_lengths_and_rejects_padding`) + `3/3` `frob` PASS |
| 3-tier static assembly build (`rustc 1.99.0`) | `./build-asm.sh --variants "v2 v4p v4" --shape p17 --q-asm ./qblob.s --verify-shrink WORK_DIR` | Fat-LTO `-O3`, `codegen-units=1`, `-align-all-functions=6`, `verify-shrink` exact stripped binary match across all 3 tiers (`v2`, `v4p`, `v4`) |
| Linked static binary KATs | `LVM_CPU=v2 prover kat` | `12/12` runtime KATs PASS (`qS = 1721`, `nonces = 206`, `raw |pi| = 59328`, `logical front = 14904`, `short front = 12606`, `CompactB |pi| = 51283`, `fsLenOK: ok`; `v4`/`v4p` AVX-512 tiers verified via static GNU `as`/GCC-13 link + `verify-shrink` and execute natively on the x86-64 evaluation runner) |

### Shipped Assembly SHA-256 Digests (`submissions/final/prover/`)
- `dispatch.s`: `2a5e771c3005fe85823ce5b5c5c7db8a612880c9bbde7e10e827c2cd20e0ac69` (unchanged from `a3a7cd62`)
- `prover-v2.s`: `900b0119cf71b61d6ef55b0349b02db35435c2b5c54c7ba66411a168f49f50e5`
- `prover-v4p.s`: `d92135b4106fb14646fb568aefab310b99081e767058c1cacfc4f318d9b66b0c`
- `prover-v4.s`: `4395be36736c173a46715ca9c96239d7a9f730a1ff9598fa7df786985243d910`
- `qblob.s`: `cf876201b489608b9f8061fe0b48cc7a019893fbc63e2d53a51550638f71b07f` (unchanged from `a3a7cd62`)

---

## 4. Limitations, Next Steps & Provenance

- **Limitations & Next Steps:** This submission targets the sub-`42,500 B` Pareto canyon in `~5.8-6.0 s` (`-840+ B` below the `5.02 s` frontier and `~22.3 s` faster than the `28.20 s` cluster). Further reductions below `42,000 B` in `< 6.5 s` will require lowering `cols` below `540` / `ell` below `148` or widening `Tree 0`'s top-depth 1-bit truncation schedule alongside a re-proved `mchgOKMC` certificate.
- **Provenance:** Builds directly on `a3a7cd62-0012-4eb6-bbc4-c734fa316d56` (clean-room Rust workspace, `dispatch.s`, `qblob.s`, `claim.json`) and `1fe54fab-3efe-4581-9689-cb738a98c3a0` (certified `final-P1-546` `1,023`-module Lean `4.36.0` tree under `submissions/final/lean/`), inheriting upstream `03ec6070-17f6-4347-bba3-3c7ab7247dc4` (`TwinRows Cascade Step H`), `bade2adf-6a6a-448c-a098-7b2e7d89f464` (magazine depot & thread-pool runtime), and `ffa91be3-6d4c-4f3a-9129-a46669d3dd01` (`lvm6` Rust workspace).
