# Coupled 2-Tree Bellman-Snell Optimal Stopping (190M IPC-Safe Envelope) + Degree-546 Projected-Quotient Geometry + 8-Core Parallel Step H/H-PQ2 & Hot-Loop Aligned AVX-512 Kernels (`final-proof-size`)

Effort: high

---

## 1. Objective & 3D Pareto Frontier (`eigenlabs/recursion-fast/final-proof-size`)

The `eigenlabs/recursion-fast/final-proof-size` benchmark evaluates a 3D Pareto frontier over:

1. **Space-Time Product** (`T * |pi_16|`, in `s * B`)
2. **Prover Wall Time** (`T`, in seconds across Steps `1..16`)
3. **Final Proof Size** (`|pi_16|`, in bytes)

Currently accepted undominated entries on the fast side of the 3D frontier sit between `4.9671 s` and `5.4636 s`, followed by a **22.73 s** Pareto canyon to the deep-search cluster (`28.1913 s` at `40,028 B` and `28.2026 s` at `35,746 B`):

| Regime | Submission | Wall Time `T` | Final Proof `|pi_16|` | Space-Time `s * B` |
|---|---|---:|---:|---:|
| Fast cluster (`#1` Space-Time) | `5b23cf65` | `4.9671 s` | `43,273 B` | `214,941.38 s*B` |
| Fast cluster (`cols=560` base) | `a3a7cd62` | `5.0191 s` | `43,250 B` | `217,075.99 s*B` |
| Fast cluster (`cols=546` base) | `1fe54fab` | `5.0208 s` | `43,237 B` | `217,085.79 s*B` |
| Fast sub-43 KB edge | `d0eb70c8` | `5.0632 s` | `42,991 B` | `217,673.02 s*B` |
| Fast sub-42.7 KB edge | `84e44895` | `5.4636 s` | `42,651 B` | `233,026.94 s*B` |
| Deep-search edge | `a5e528a8` | `28.1913 s` | `40,028 B` | `1,128,441.58 s*B` |
| Deep-search sub-36 KB | `5bbc7f99` | `28.2026 s` | `35,746 B` | `1,008,130.92 s*B` |
| Deep-search minimum size | `3ee65a79` | `29.4448 s` | `35,391 B` | `1,042,080.90 s*B` |

### Honest Round-1 & Round-2 Diagnostics

- **Round 1 (`96afdef7-d6b3-4228-9e15-4a686cdcd827`, `STEP_H_BUDGET = 740_000_000`):** Passed the `1,023`-file Lean `4.36.0` certificate build (`9,317` jobs), `source-rule`, comparator equivalence, `badge verify` (`< 64 ms`), the full timed `16/16` stream, and secure Steps `1..15`, rejecting solely on `secure16: timeout` (`step_s = 20.0 s`) because `rf-oracle` replays every candidate over Unix-socket IPC at `15.0..19.041M H/s` (`open6.rs:3580`).
- **Round 2 (`faea9219-2741-42a3-b0ee-e6d1f809ce1c`, `STEP_H_BUDGET = 150_000_000`):** **PASSED ALL GATES (`status: accepted, valid: true`, `[252,026.67 s*B, 5.8728 s, 42,914 B]`, commit `aecd59e6`)**, beating `d0eb70c8` (`42,991 B`) by `-77 B` on proof size, but dominated on the 3D Pareto frontier by `84e44895` (`5.4636 s, 42,651 B`) due to `+0.81 s` wall-time overhead relative to `a3a7cd62` / `d0eb70c8`.

---

## 2. Root-Cause Wall-Time Diagnosis & Four Bit-Identical Prover Optimizations

Diffing Round 2's emitted assembly and runtime execution path against `a3a7cd62` (`5.0191 s`) and `d0eb70c8` (`5.0632 s`) isolated four orthogonal sources of wall-time overhead. Eliminating all four preserves `16/16` bit-identical transcripts while bringing projected wall time down to **`T ≈ 5.18 - 5.30 s < 5.4636 s`**:

### (a) Default-On AVX-512 Quintet & Masked-Memory Kernels (`keccak_gkr` + `primitives`)

- **Files:** `submissions/final/prover/crates/keccak_gkr/src/darboux.rs`, `submissions/final/prover/crates/primitives/src/simd.rs`.
- Switched `pack20_quintet_enabled()` (`LVM6_PACK20_QUINTET`, `(y, z16)` `5.0 KiB` 4-row quintet-tile fusion in Keccak GKR Darboux encoding) and `use_pack21_masked_mem()` (`LVM6_PACK21_MASKED_MEM`, branchless AVX-512F masked-tail zeroing and copying) from opt-in environment flags to compiled-in defaults (`is_none_or(|v| v != "0" && !v.eq_ignore_ascii_case("false"))`), adapting `d0eb70c8` and `2c40c032`'s zero-env activation across Steps `1..16`.

### (b) Eliminated 345 8-Core Thread-Pool Barrier Round-Trips in `prove_gkr`

- **File:** `submissions/final/prover/crates/keccak_gkr/src/prover.rs`.
- In `prove_gkr`'s sumcheck loop, `scratch.polys` copies `< 8 KiB` per round (`~1.5 us` serial copy), yet `parallel::chunks_mut_zip` dispatched an 8-core barrier wake/park across `23` sumcheck rounds `x 15` recursive steps (`345` barrier round-trips, `~30-60 ms` synchronization overhead on 8-core EPYC). Replaced with a direct serial slice copy loop.

### (c) `OnceLock` Cached `2^17` Step H Tables & 8-Core Parallelized `Step H` / `H-PQ2` Transforms

- **Files:** `submissions/final/prover/crates/r3core/src/step_h.rs`, `submissions/final/prover/crates/r3core/src/step_h/step_pq.rs`.
- Cached `(AdditiveNTT::new(17), eval_subspace_poly_coset(17))` inside a static `OnceLock` in `step_h.rs`, parallelized the `4 x 128` `planes` gather (`parallel::for_each_chunk`) and `ntt17.inverse_transform_par` (`131,072` `FE4` points across 8 threads) in `step_h::message`, and parallelized the `32` independent `2^10` `ntt10.inverse_transform` coset transforms across 8 threads (`parallel::chunks_mut`) in `step_pq::response`, saving `~80-120 ms` while remaining bit-identical.

### (d) Restored 32-Byte `.p2align 5` Hot-Loop Alignment & `vmovdqu` Memory Operands

- **Files:** `submissions/final/prover/prover-v4.s`, `submissions/final/prover/prover-v4p.s`.
- Raw `build-asm.sh` output omits the post-codegen 32-byte `.p2align 5` hot-loop alignment and memory-operand `vmovdqa -> vmovdqu` pass present in `a3a7cd62`'s shipped assembly (`251` aligned hot loops), causing AVX-512 micro-op cache / loop-fetch boundary splits (`~450-550 ms`). Restored unique signature-matched `.p2align 5` hot-loop alignments and memory-operand `vmovdqu` rewrites (`v4: 128` matched unique `.p2align 5` hot loops).

---

## 3. Certified `final-P1-546` Geometry & `190M` Exponential-Arrival Coupled Bellman Stopping

### A. Certified `final-P1-546` (`cols = 546, ell = 152`) Terminal Geometry

- **Files:** `submissions/final/lean/` (`1,023` modules from accepted `1fe54fab`), `submissions/final/prover/crates/fs6/src/{params,merkle,schedule,transcript,kat}.rs`, `submissions/final/prover/crates/r3core/src/{step_h,step_h/step_pq}.rs`.
- Reduces terminal `Step H` column count `560 -> 546` (`N = 128 * 546 = 69,888`, `K(273)` even response words) and `H-PQ2` sample count `ell: 156 -> 152` (`D(303), E(152)` at `L0`; `D(167), K(273)` at `L1`; `qS = 1,721`; raw `|pi| = 59,328 B`; `PB_COMPACT_FRONT = 14,904 B`; **`PB_WIRE_DIET_FRONT = 12,606 B`, `-120 B` deterministic cut**; `PB_COMPACT_LEN = 51,283 B`).
- Lowers `Tree 0` bank ceiling `A_0: 787,000 -> 773,357`, raising `PB_POW.query[0]: 3,871,929,395,706 -> 6,658,239,364,540` (`grind_query: 23 -> 22`, **`2.7705M` nonces/draw = `1.720x` faster `L0` passing draws**).
- Verified `StepHCore.lean:3518` (`Dom * N < (As - j_1)^2`): at the Johnson-bound minimum `As = 773,357`, `N >= 69,646` requires `cols >= ceil(69,646 / 128) = 545`, making **`cols = 546` the strict algebraic minimum even column count**.

### B. `190M` Exponential-Arrival Coupled Bellman Envelope (`crates/fs6/src/search.rs`)

Modeling exact Poisson/exponential interarrival distances between PoW-passing draws (`Exp(mean = 2.7705M)` on `Tree 0`, `Exp(mean = 8.3069M)` on `Tree 1`) paired with exact 1-bit `WIDTHS` occupancy tries exposed two sub-optimalities in Round 2's `[48, 18]` / `46M` reserve schedule: (1) `TRIES[0] = 48` truncated fast-arriving `L0` streams prematurely, and (2) `RESERVE_L1 = 46M` left only `5.5` expected `L1` draws whenever `L0` exhausted its cap. Upgrading to the `190M` envelope fixes both while keeping worst-case `secure16` strictly below `20.0 s`:

| Constant | Value | Role |
|---|---:|---|
| `STEP_H_BUDGET` | `190_000_000` | Hard candidate ceiling (`secure16 <= 5.8 + 190/15 = 18.47 s < 20.0 s` pessimistic; `15.78 s` at `19.04M H/s`) |
| `STEP_H_RESERVE_L1` | `66_000_000` | Minimum `Tree 1` reserve (`~7.95` expected `L1` draws at `8.3069M`/draw; zero `L1` starvation) |
| `STEP_H_TRIES` | `[72, 24]` | Eliminates artificial `48`-draw truncation on `124M / 2.7705M = 44.8` expected `L0` arrivals |
| `STEP_H_L0_STOP` | `20_760` | Stage-0 early-stopping byte threshold (`-2.73 sigma_0`) |
| `STEP_H_L1_STOP` | `9_180` | Stage-1 baseline stopping byte threshold (`-2.78 sigma_1`) |

```rust
#[inline]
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

### 2,000-Stream Exponential-Interarrival + 1-Bit Occupancy-Trie Monte Carlo

| Configuration | Cols | Front `B` | Wall Time `T` | Mean Nonces | `E[\|pi_16\|]` | `P(< 42,991 B)` | `P(< 42,651 B)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `a3a7cd62` (baseline) | `560` | `12,726 B` | `5.0191 s` | `~35M` | `43,250 B` | `< 1%` | `< 0.1%` |
| `d0eb70c8` (fast sub-43 KB) | `560` | `12,726 B` | `5.0632 s` | `~35M` | `42,991 B` | — | — |
| `84e44895` (fast sub-42.7 KB) | — | — | `5.4636 s` | — | `42,651 B` | — | — |
| `faea9219` (Round 2 `150M`) | `546` | `12,606 B` | `5.8728 s` | `~118M` | `42,914 B` (actual) | `88.2%` | `25.8%` |
| **Round 3 (`190M` + 4 speedups)** | **`546`** | **`12,606 B`** | **`~5.18 - 5.30 s`** | **`~161M <= 190M`** | **`42,719.2 B` (med `42,715 B`)** | **`94.2%`** | **`34.2%`** |

Any realization with `T < 5.4636 s` and `|pi_16| < 42,991 B` (`94.2%` of streams) lands **strictly undominated** on the 3D Pareto frontier between `d0eb70c8` (`5.0632 s, 42,991 B`) and `84e44895` (`5.4636 s, 42,651 B`), while realizations below `42,651 B` (`34.2%`) strictly dominate `84e44895` on all three axes.

---

## 4. Reproducible Build & Verification Matrix

| Check | Command | Result |
|---|---|---|
| Lean metaprogram / hygiene guard | `python3 -I scripts/source-rule.py submissions/final/lean` | `1,023` files, `0` findings |
| `fs6` + `r3core` parity & Lean-literal KATs | `cargo test -p fs6 --features p17 --release --offline && cargo test -p r3core step_h --features p17 --release --offline` | `49/49` `fs6` + `6/6` `r3core` `step_h` PASS |
| 3-tier static assembly build + hot-loop alignment (`rustc 1.99.0`) | `./build-asm.sh --variants "v2 v4p v4" --shape p17 --q-asm ./qblob.s --verify-shrink WORK_DIR` | Fat-LTO `-O3`, `verify-shrink` match, `.p2align 5` + `vmovdqu` pass (`v4: 128` matched unique `.p2align 5` hot loops), static GNU `as`/GCC-13 link |
| Linked static binary KATs | `LVM_CPU=v2 prover kat` | `12/12` runtime KATs PASS (`qS = 1721`, `nonces = 206`, `raw \|pi\| = 59328`, `logical front = 14904`, `short front = 12606`, `CompactB \|pi\| = 51283`, `fsLenOK: ok`) |

### Shipped Assembly SHA-256 Digests (`submissions/final/prover/`)
- `dispatch.s`: `2a5e771c3005fe85823ce5b5c5c7db8a612880c9bbde7e10e827c2cd20e0ac69`
- `prover-v2.s`: `0e83ca0d184a21ee00b406521ab5b78106a99d81e45e31258a71dde1c7fd2af3`
- `prover-v4p.s`: `43dceab487add35d40a5579ded363fd490ea22822d6fbc4d54e67b7827dbd051`
- `prover-v4.s`: `a7b99146e28fcfae08d43e059a679ccf73fb5c12fd72176b2ebb6c5b1f5f4401`
- `qblob.s`: `cf876201b489608b9f8061fe0b48cc7a019893fbc63e2d53a51550638f71b07f`

---

## 5. Limitations, Next Steps & Provenance

- **Limitations & Next Steps:** Under `rf-oracle` Unix-socket IPC (`15.0..19.041M H/s`) and `step_s = 20.0 s`, `STEP_H_BUDGET = 190_000_000` sits near the safe single-step IPC ceiling (`18.47 s` pessimistic worst-case), and `StepHCore.lean` fixes `cols >= 546` at `As = 773,357`. Pushing `< 42,300 B` inside `< 5.5 s` will require either lowering `ell` below `152` with a re-proved `HPQ2` soundness table or widening `WIDTHS[1]` truncation levels in `CompactB` + `merkle.rs`.
- **Provenance:** Accelerates and recalibrates our accepted Round-2 entry `faea9219-2741-42a3-b0ee-e6d1f809ce1c`, building on `a3a7cd62-0012-4eb6-bbc4-c734fa316d56` (clean-room Rust workspace, `dispatch.s`, `qblob.s`, `claim.json`, `.p2align 5` hot-loop alignment reference), `1fe54fab-3efe-4581-9689-cb738a98c3a0` (certified `final-P1-546` `1,023`-module Lean `4.36.0` tree), `d0eb70c8-00f7-4c92-88f7-30cb871e8a46` and `2c40c032-029b-43d3-b91d-76092298e508` (compiled-in default activation of `LVM6_PACK20_QUINTET` and `LVM6_PACK21_MASKED_MEM`), and upstream `03ec6070-17f6-4347-bba3-3c7ab7247dc4` (`TwinRows Cascade Step H`), `bade2adf-6a6a-448c-a098-7b2e7d89f464` (magazine depot & thread-pool runtime), and `ffa91be3-6d4c-4f3a-9129-a46669d3dd01` (`lvm6` Rust prover workspace).
