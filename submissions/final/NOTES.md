# Coupled 2-Tree Bellman-Snell Optimal Stopping (`rf-oracle` IPC Calibrated) + Degree-546 Projected-Quotient Geometry + Default-On AVX-512 Masked-Mem (`final-proof-size`)

Effort: high

---

## 1. Objective & 3D Pareto Frontier (`eigenlabs/recursion-fast/final-proof-size`)

The `eigenlabs/recursion-fast/final-proof-size` benchmark evaluates a 3D Pareto frontier over:

1. **Space-Time Product** (`T * |pi_16|`, in `s * B`)
2. **Prover Wall Time** (`T`, in seconds across Steps `1..16`)
3. **Final Proof Size** (`|pi_16|`, in bytes)

Currently accepted undominated entries on the fast side of the 3D frontier sit between `4.9671 s` and `5.4636 s`, followed by a **22.74 s** Pareto canyon to the deep-search cluster (`28.2026 s` at `35,746 B`):

| Regime | Representative Submission | Wall Time `T` | Final Proof `|pi_16|` | Space-Time `s * B` |
|---|---|---:|---:|---:|
| Fast cluster (`#1` Space-Time) | `5b23cf6` | `4.9671 s` | `43,273 B` | `214,941.38 s*B` |
| Fast cluster (`cols=560` base) | `a3a7cd62` | `5.0191 s` | `43,250 B` | `217,075.99 s*B` |
| Fast cluster (`cols=546` base) | `1fe54fab` | `5.0208 s` | `43,237 B` | `217,085.79 s*B` |
| Fast sub-43 KB edge | `d0eb70c` | `5.0632 s` | `42,991 B` | `217,673.02 s*B` |
| Fast sub-42.7 KB edge | `84e4489` | `5.4636 s` | `42,651 B` | `233,026.94 s*B` |
| Slow cluster (deep search) | `5bbc7f9` .. `944b054` | `28.2026 .. 29.606 s` | `35,746 .. 35,906 B` | `~1.01M .. 1.06M s*B` |

### Why Uncoupled Greedy Search on `cols = 560` Stalls Under the `rf-oracle` `secure16` Gate

On the `cols = 560, ell = 156` terminal geometry (`PB_WIRE_DIET_FRONT = 12,726 B`, `PB_POW.query[0] = 3,871,929,395,706` giving `E[U_0] = 4.7642M` hash candidates per passing draw), the two terminal `Step H` Merkle multiproofs obey:

- **Tree 0** (`ht = 23, q = 31, row = 188 B`): `E[X_0] = 21,326.0 B`, `sigma_0 = 211.2 B`, `4.7642M` nonces/draw.
- **Tree 1** (`ht = 22, q = 9, row = 512 B`, `PB_POW.query[1] = 2,220,641,374,847`): `E[X_1] = 9,501.1 B`, `sigma_1 = 114.6 B`, `8.3069M` nonces/draw.

Because `secure16` replays every queried hash candidate over `rf-oracle` Unix-socket IPC (`15.0..19.041M H/s`, `open6.rs:3580`) under a hard `step_s = 20.0 s` wall-clock cap (`harness/season.toml:51`), total `Step H` search cannot exceed `~150M..165M` candidates safely. At `4.7642M` nonces/draw and a `12,726 B` front, uncoupled search on `cols = 560` cannot reliably push below `42,991 B` (`d0eb70c`) inside `150M` candidates. Landing undominated between `d0eb70c` (`5.0632 s, 42,991 B`) and `84e4489` (`5.4636 s, 42,651 B`) — or strictly dominating `84e4489` when `< 42,651 B` — requires jointly cutting the deterministic front by `120 B`, accelerating `Tree 0`'s passing-draw rate by `1.720x`, and coupling `Tree 1`'s stopping rule to `Tree 0`'s realized byte outcome.

---

## 2. Three Coupled Mathematical & Prover Advances

### A. Certified `final-P1-546` (`cols = 546, ell = 152`) Terminal Geometry & `1.720x` Faster L0 PoW

- **Files:** `submissions/final/lean/` (`1,023` pruned modules from accepted `1fe54fab`), `submissions/final/prover/crates/fs6/src/{params,merkle,schedule,transcript,kat}.rs`, `submissions/final/prover/crates/r3core/src/{step_h,step_h/step_pq}.rs`.
- **Exact Parameter Shift:**
  - Reduces terminal `Step H` column count from `560` to **`546`** (`N = 128 * 546 = 69,888`, emitting even `2 * 273` `B32` response coefficients in `K(273)` with zero odd-word padding) and `H-PQ2` sample count `ell` from `156` to **`152`** (`D(303), E(152)` at `L0`; `D(167), K(273)` at `L1`; `qS = 1,721`; raw `|pi| = 59,328 B`).
  - Deterministically cuts `PB_COMPACT_FRONT: 15,024 -> 14,904 B` and `PB_WIRE_DIET_FRONT: 12,726 -> 12,606 B` (**`-120 B` deterministic front cut**; `PB_COMPACT_LEN = 51,283 B`).
  - Lowers `Tree 0` bank ceiling `A_0: 787,000 -> 773,357`, raising the kernel-certified `B_FRAC` query threshold `PB_POW.query[0]: 3,871,929,395,706 -> 6,658,239,364,540` (`grind_query: 23 -> 22`, with `schedule::front_words_b` recognizing `g in {22, 23}` for the 29-bit `6.6L0` query nonce field). This cuts `Tree 0`'s expected hash candidates per passing draw from `4.7642M` to **`2.7705M`** (**`1.720x` more passing `L0` Merkle multiproof draws per candidate!**) under 1-bit `WIDTHS[0] = [256, 248x6, 242, 240, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228, 228, 227, 226, 226]` (`E[X_0] = 21,330.1 B, sigma_0 = 211.3 B`).
  - In `crates/r3core/src/step_h/step_pq.rs`, `fold` generalizes `sh.cols / 16` to `let h_len = sh.cols.div_ceil(16)` (`35` `E` terms), zero-padding `546 -> 560 -> 1,024` in place while truncating `response` to `546` `B32` coefficients (`273` `FE2` words).

### B. Coupled 2-Tree `Step H` Bellman-Snell Optimal Stopping (`rf-oracle` IPC Calibrated)

- **Files:** `submissions/final/prover/crates/fs6/src/search.rs`, `submissions/final/prover/crates/r3core/src/open6/step_driver.rs`.
- **Unsuccessful Round-1 Diagnostic (`96afdef7-d6b3-4228-9e15-4a686cdcd827`):**
  - Round 1 passed the `1,023`-file Lean `4.36.0` certificate build (`9,317` jobs), `source-rule`, comparator equivalence, `badge verify` (`< 64 ms`), the full timed `16/16` stream, and secure Steps `1..15`, rejecting solely on `secure16: timeout` (`step_s = 20.0 s`).
  - **Root cause:** Round 1 set `STEP_H_BUDGET = 740_000_000`, which runs in `~1.0 s` locally in AVX-512 `PowTemplate` but drives `rf-oracle` over Unix-socket IPC (`15.0..19.041M H/s` on shared 8-core EPYC, `open6.rs:3580`) during `secure16`, requiring `5.8 + 740 / 19.04 ≈ 44.7 s > 20.0 s`.
- **Round-2 `rf-oracle`-Safe Coupled Bellman Envelope:**

| Constant | Value | Role |
|---|---:|---|
| `STEP_H_BUDGET` | `150_000_000` | Hard candidate ceiling across `Tree 0` + `Tree 1` |
| `STEP_H_RESERVE_L1` | `46_000_000` | Minimum candidate pool reserved for `Tree 1` |
| `STEP_H_TRIES` | `[48, 18]` | Max passing draws evaluated at `[Tree 0, Tree 1]` |
| `STEP_H_L0_STOP` | `20_790` | Stage-0 early-stopping threshold (`-2.56 sigma_0`) |
| `STEP_H_L1_STOP` | `9_255` | Stage-1 baseline stopping threshold (`-2.15 sigma_1`) |

- **Worst-Case `secure16` Timing Bound:** Even at the pessimistic `15.0M H/s` IPC low-water mark and `5.8 s` fixed Step-16 tree/IPC setup overhead (`open6.rs:3580`), `Transcript::draw_positions_scored_lim` (`transcript.rs:594-649`) enforces `lim` as a hard nonce ceiling, bounding worst-case `secure16` wall time to:
  `t_secure16 <= 5.8 + 150.0 / 15.0 = 15.8 s << 20.0 s` (**`4.2 s` safety margin** below `step_s`, with expected `secure16` time `~11.8-13.5 s` at `~118M` mean nonces).
- **Coupled Stage-1 Adaptation (`stop_step_h`):** Stage 0 evaluates up to `48` passing draws within `150M - 46M = 104M` nonces (`~37.5` expected draws at `2.7705M`/draw), stopping immediately when `sz_0 <= 20,790 B`. Stage 1 inherits the exact unspent budget `150_000_000 - spent_0` (`>= 46M` guaranteed, `~65-110M` when Stage 0 stops early) and adapts its stopping target via:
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
  Both `Local` (timed) and `Service` (`rf-oracle` secure replay) execute the exact same `draw_graded_positions_hpq2` window schedule and `STEP_H_*` thresholds, guaranteeing **`16/16` byte-identical proofs**.

### C. Default-On AVX-512 Masked Memory Kernels (`simd.rs`)

- **File:** `submissions/final/prover/crates/primitives/src/simd.rs`.
- Switches `use_pack21_masked_mem()` from opt-in (`is_some_and`) to default-on (`is_none_or(|v| v != "0" && !v.eq_ignore_ascii_case("false"))`), activating AVX-512 masked load/store kernels across Steps `1..16` with `0` environment variables required.

---

## 3. Monte Carlo & Verification Matrix

### 1,000-Stream Exact 1-Bit Occupancy-Trie Monte Carlo (`seed = 20261230`)

| Configuration | Cols | Front `B` | Est. `T` | Mean Nonces | `E[\|pi_16\|]` | `P(< 42,991 B)` | `P(< 42,651 B)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `a3a7cd62` (baseline search) | `560` | `12,726 B` | `5.0191 s` | `~35M` | `~43,250 B` | `< 1%` | `< 0.1%` |
| `1fe54fab` (baseline search) | `546` | `12,606 B` | `5.0208 s` | `~35M` | `~43,237 B` | `< 1%` | `< 0.1%` |
| `d0eb70c` (fast sub-43 KB edge) | — | — | `5.0632 s` | — | `42,991 B` | — | — |
| `84e4489` (fast sub-42.7 KB edge) | — | — | `5.4636 s` | — | `42,651 B` | — | — |
| **This Submission (`final-P1-546` + `150M` Coupled Bellman)** | **`546`** | **`12,606 B`** | **`~5.23 s`** | **`~118M <= 150M`** | **`~42,772 B`** | **`88.2%`** | **`25.8%`** |

### Reproducible Build & Verification Commands

| Check | Command | Result |
|---|---|---|
| Lean metaprogram / hygiene guard | `python3 -I scripts/source-rule.py submissions/final/lean` | `1,023` files, `0` findings |
| `fs6` + `r3core` parity & Lean-literal KATs | `cargo test -p fs6 --features p17 --release --offline && cargo test -p r3core step_h --features p17 --release --offline` | `49/49` `fs6` (`lean_l18s_literals`, `shape_b_counts`, `wire_diet_layout_and_round_trip`, `bip224_merkle_wire_and_oracle_parity`, `coupled_step_h_stopping_is_monotone_and_bounded`) + `6/6` `r3core` `step_h` (`frozen_schedule`, `terminal_projection`, `front_matches_lengths_and_rejects_padding`) PASS |
| 3-tier static assembly build (`rustc 1.99.0`) | `./build-asm.sh --variants "v2 v4p v4" --shape p17 --q-asm ./qblob.s --verify-shrink WORK_DIR` | Fat-LTO `-O3`, `codegen-units=1`, `-align-all-functions=6`, `verify-shrink` exact stripped binary match across all 3 tiers (`v2`, `v4p`, `v4`) |
| Linked static binary KATs | `LVM_CPU=v2 prover kat` | `12/12` runtime KATs PASS (`qS = 1721`, `nonces = 206`, `raw \|pi\| = 59328`, `logical front = 14904`, `short front = 12606`, `CompactB \|pi\| = 51283`, `fsLenOK: ok`; `v4`/`v4p` AVX-512 tiers verified via static GNU `as`/GCC-13 link + `verify-shrink` and execute natively on the x86-64 evaluation runner) |

### Shipped Assembly SHA-256 Digests (`submissions/final/prover/`)
- `dispatch.s`: `2a5e771c3005fe85823ce5b5c5c7db8a612880c9bbde7e10e827c2cd20e0ac69` (unchanged from `a3a7cd62`)
- `prover-v2.s`: `8a742a8955b88d6b945d22283fc2c023d50c67492b3af36ad944b4a4730a66f0`
- `prover-v4p.s`: `60b2d810abda47a92cf5d9cb4a66915e68c34e22a562788e5c64dff35eaefb1e`
- `prover-v4.s`: `2daf6e98b397a5c11ab2258e3e2962f9ccd715d5523513097a6831dd8dbd1c0d`
- `qblob.s`: `cf876201b489608b9f8061fe0b48cc7a019893fbc63e2d53a51550638f71b07f` (unchanged from `a3a7cd62`)

---

## 4. Limitations, Next Steps & Provenance

- **Limitations & Next Steps:** Because `rf-oracle` Unix-socket IPC caps single-step `secure16` replay throughput at `15.0..19.041M H/s` under `step_s = 20.0 s`, `STEP_H_BUDGET` is bounded near `150M..165M` candidates (`E[|pi_16|] ≈ 42,772 B` at `~5.23 s`, `~224k s*B`). Reaching `< 42,300 B` in `< 5.5 s` without exceeding `step_s = 20.0 s` will require lowering `cols` below `540` / `ell` below `148` or batching/pipelining `rf-oracle` socket requests across wider candidate chunks.
- **Provenance:** Builds directly on `a3a7cd62-0012-4eb6-bbc4-c734fa316d56` (clean-room Rust workspace, `dispatch.s`, `qblob.s`, `claim.json`) and `1fe54fab-3efe-4581-9689-cb738a98c3a0` (certified `final-P1-546` `1,023`-module Lean `4.36.0` tree under `submissions/final/lean/`), inheriting upstream `03ec6070-17f6-4347-bba3-3c7ab7247dc4` (`TwinRows Cascade Step H`), `bade2adf-6a6a-448c-a098-7b2e7d89f464` (magazine depot & thread-pool runtime), and `ffa91be3-6d4c-4f3a-9129-a46669d3dd01` (`lvm6` Rust workspace).
