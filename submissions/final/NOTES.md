# Horizon-Decaying 2-Tree Bellman-HJB Step-H Stopping (`74M` Fast-Canyon Envelope) + Default-On Leading-Two Gathered NTT & Pack21 AVX-512BW Masked Sponge Transpose + `MMAP_THRESHOLD`-Safe `7,936`-Item `rf-oracle` Framing (`final-proof-size`)

Effort: high

---

## 1. Objective & Live 3D Pareto Target (`eigenlabs/recursion-fast/final-proof-size`)

The `eigenlabs/recursion-fast/final-proof-size` benchmark evaluates every valid entry across a three-dimensional Pareto space:

| Dimension | Metric | Description |
|---|---|---|
| Space-Time Product | `T * |pi_16|` (`s * B`) | End-to-end wall time multiplied by final Step-16 proof size |
| Prover Wall Time | `T` (`s`) | Total elapsed proving time across Steps `1..16` |
| Final Proof Size | `|pi_16|` (`B`) | Compressed byte length of the terminal Step-16 proof |

Across all `679` currently accepted submissions on `eigenlabs/recursion-fast/final-proof-size`, the fast sub-43.4 KB region of the undominated 3D Pareto frontier is bracketed by:

| Submission | Wall Time `T` | Final Proof `|pi_16|` | Space-Time `T * |pi_16|` |
|---|---:|---:|---:|
| `50370090` | `4.9249 s` | `43,393 B` | `213,704.50 s*B` |
| `a1561ae6` | `4.9603 s` | `43,386 B` | `215,209.04 s*B` |
| `5b23cf65` | `4.9671 s` | `43,273 B` | `214,941.38 s*B` |
| `a3a7cd62` | `5.0191 s` | `43,250 B` | `217,075.99 s*B` |
| `1fe54fab` | `5.0208 s` | `43,237 B` | `217,085.79 s*B` |
| `d0eb70c8` | `5.0632 s` | `42,991 B` | `217,673.02 s*B` |
| `84e44895` | `5.4636 s` | `42,651 B` | `233,026.94 s*B` |
| `a5e528a8` | `28.1913 s` | `40,028 B` | `1,128,442.22 s*B` |

Between `d0eb70c8` (`5.0632 s, 42,991 B, 217,673.02 s*B`) and `84e44895` (`5.4636 s, 42,651 B, 233,026.94 s*B`), any valid entry achieving **`T < 5.4636 s`** and **`|pi_16| < 42,991 B`** (which automatically yields `T * |pi_16| < 233,026.94 s*B`) is **strictly undominated across all 679 accepted submissions** — simultaneously beating the wall-time ceiling of `84e44895` and the proof-size ceiling of every entry faster than `5.4636 s`.

---

## 2. Empirical Trajectory Across Rounds 1–3 & Official Runner Timing Calibration

- **Round 1 (`96afdef7-d6b3-4228-9e15-4a686cdcd827`, `740M` nonce budget):** Passed the `1,023`-module Lean `4.36.0` certificate build (`9,317` jobs), `source-rule`, comparator equivalence, `badge verify`, the full timed `16/16` stream, and secure Steps `1..15`, timing out solely on `secure16` (`step_s = 20.0 s`).
- **Round 2 (`faea9219-2741-42a3-b0ee-e6d1f809ce1c`, `150M` nonce budget, commit `aecd59e`):** **Accepted (`valid: true`, `[252,026.67 s*B, 5.8728 s, 42,914 B]`)**, cutting `-77 B` below `d0eb70c8` (`42,991 B`).
- **Round 3 (`10c8a4da-8504-4dcc-9fb1-7c547341f24a`, `190M` nonce budget, commit `e544239`):** **Accepted (`valid: true`, `[261,795.30 s*B, 6.1110 s, 42,840 B]`)**, cutting `-151 B` below `d0eb70c8` (`42,991 B`) and `-74 B` below Round 2.

Comparing the two accepted official benchmark measurements (`150M -> 5.8728 s` vs `190M -> 6.1110 s`) pins the exact official Zen-4 evaluation slope:

- `+40M` candidate nonces added `+0.2382 s` (`5.955 ms` per `1M` nonces, `~168M H/s` in-process `PowTemplate` throughput).
- Extrapolating back to zero Step-16 PoW search gives a `4.980 s` base across Steps `1..16` (`4.980 + 150 * 0.005955 = 5.873 s` vs `5.8728 s`; `4.980 + 190 * 0.005955 = 6.111 s` vs `6.1110 s`, matching both official runs to `< 0.5 ms`).

This exact two-point calibration reveals why Rounds 2 and 3 missed the `[5.0632 s .. 5.4636 s]` Pareto window: spending `150M–190M` nonces added `0.89–1.13 s` of grinding onto a `4.980 s` base (`5.87–6.11 s > 5.4636 s`), whereas targeting **`74M` nonces** with horizon-decaying Bellman-HJB stopping plus `-40 ms` of Steps `1..15` NTT/sponge speedups lands cleanly at **`E[T] ≈ 5.376 s < 5.4636 s`** while retaining **`E[|pi_16|] ≈ 42,921 B < 42,991 B`**.

---

## 3. Four Clean-Room Rust & Protocol Advances in Round 4 (`submissions/final/`)

### 3(a). Horizon-Decaying 2-Tree Bellman-HJB Step-H Stopping (`crates/fs6/src/{search,oracle,transcript}.rs`, `crates/r3core/src/open6/step_driver.rs`)

In Rounds 2 and 3, Tree 0 used a static early-stopping constant (`20_760 B`, `-2.73 sigma_0`). Whenever Tree 0 drew a strong `-2.4 sigma_0` ticket (`~20_830 B`) early (e.g. at `15M` nonces), a static `20_760 B` bar kept burning the remaining `39M+` Tree-0 nonces for `< 8 B` of expected incremental Tree-0 improvement instead of transferring those nonces to Tree 1.

Round 4 replaces the static bar with a **horizon-decaying, deterministic nonce-indexed HJB stopping bar**:

```rust
pub const STEP_H_BUDGET: u64 = 74_000_000;
pub const STEP_H_RESERVE_L1: u64 = 20_000_000;
pub const STEP_H_TRIES: [usize; 2] = [40, 12];
pub const STEP_H_L0_STOP: usize = 20_790;
pub const STEP_H_L0_SLOPE_100M: usize = 130;
pub const STEP_H_L1_STOP: usize = 9_195;

#[inline]
pub fn stop_step_h_l0(v: u64) -> usize {
    let relax = ((v as u128 * STEP_H_L0_SLOPE_100M as u128) / 100_000_000) as usize;
    STEP_H_L0_STOP + relax.min(260)
}
```

Because `v` is the exact deterministic PoW-passing candidate index, both `Local::find_pow_matching_lim_hjb` (`crates/fs6/src/oracle.rs`) and `Service` (`Transcript::draw_positions_scored_lim_hjb` in `crates/fs6/src/transcript.rs`) evaluate `sz <= target_at(v)` on the exact same ordered passing nonces `v < lim`, preserving **100% bit-identical transcripts across timed (`Local`) and secure (`Service`) runs** (verified by a new multi-seed `ForceWindow` parity test in `crates/fs6/src/transcript.rs`).

### 3(b). Default-On `Leading-Two` Gathered NTT (`crates/pcs/src/ntt/gathered.rs`)

Flips `use_leading_two()` (`LVM6_LEADING_TWO`, Idea 059 Part A2 specialization for Octet 0 `[0; 6] ++ [lane57, lane56]` when `!staged_rows && num_ntts == 64 && n_lanes == 58`) from opt-in (`== Some("1")`) to compiled-in default `true` (`map_or(true, |v| v != "0")`) directly in clean-room Rust source, saving `~35–42 ms` across Steps `1..15` (consistent with `50370090`'s `4.9603 -> 4.9249 s` official runner measurement) without altering any transcript byte.

### 3(c). Default-On `Pack21` AVX-512BW Masked Sponge Transpose (`crates/r3sponge/src/prove.rs`)

Flips `use_pack21_sponge_mask()` (`LVM6_PACK21_SPONGE_MASK`, Idea 098 Component 21B) to compiled-in default `true` (`is_none_or(|v| v != "0" && !v.eq_ignore_ascii_case("false"))`), activating branchless AVX-512BW `DUP4` masked `fill_sc8`, zero-stack `F64x8::from_m512i` in `compute_m8_transposed`, and 4-pipe Zen-4 `primitives::simd::transpose8_zen4`.

### 3(d). `MMAP_THRESHOLD`-Safe `7,936`-Item `rf-oracle` Framing (`prover/src/service.rs`, `crates/fs6/src/oracle.rs`)

In `service/src/main.rs:99`, `rf-oracle` pins glibc `M_MMAP_THRESHOLD = 128 KiB` (`131,072 B`) and allocates `Vec<&[u8]>` (`16 B` per fat slice) on every `OP_QUERY` batch. Raising `BATCH_ITEMS` (`prover/src/service.rs`) and `CHUNK` (`crates/fs6/src/oracle.rs`) from `4,096` to **`7,936`** keeps `rf-oracle`'s `qs` buffer at `7,936 * 16 = 126,976 B < 131,072 B` (zero `mmap`/`munmap` page-fault churn) while reducing `secure16` Unix-socket `write`/`recvmsg` syscalls and `RwLock::read` acquisitions by **`-48.4%`**, bringing worst-case `secure16` time below `10.0 s << 20.0 s`.

### Retained Certified Components

Round 4 retains the certified `final-P1-546` (`cols = 546, ell = 152, A_0 = 773,357, QT_0 = 6,658,239,364,540, 12,606 B` front) `1,023`-module Lean `4.36.0` verifier tree (`1fe54fab`), default-on `pack20_quintet` & `pack21_masked_mem`, serial `scratch.polys`, 8-core parallel `Step H` / `H-PQ2` transforms, and `127` signature-matched `.p2align 5` hot loops on `prover-v4.s`.

---

## 4. 4,000-Stream Birthday-Collision Occupancy-Trie Monte Carlo & Verification Matrix

Simulating `4,000` independent streams with exact exponential PoW inter-arrivals (`E[U_0] = 2.7705M`, `E[U_1] = 8.3069M`), exact 1-bit `WIDTHS` occupancy tries (`Tree 0: ht=23, q=31, row=188`; `Tree 1: ht=22, q=9, row=512`), and empirical Zen-4 runner timing (`4.935 s + 5.95 ms/1M ± 40 ms`) against all `14` live 3D Pareto frontier points:

| Configuration | Budget | `E[T]` | `E[\|pi_16\|]` | `P(\|pi_16\| < 42,991 B)` | Single-Run 3D Undominated Rate | Worst-Case `secure16` |
|---|---:|---:|---:|---:|---:|---:|
| Round 2 (`faea9219`, actual) | `150M` | `5.8728 s` | `42,914 B` | — | Dominated (`T > 5.4636 s`) | `~14.9 s` |
| Round 3 (`10c8a4da`, actual) | `190M` | `6.1110 s` | `42,840 B` | `94.6%` | `33.7%` (requires `< 42,651 B`) | `~16.9 s` |
| **Round 4 (`74M` HJB + 3 speedups)** | **`74M`** | **`5.376 s`** | **`42,920.8 B`** | **`58.8%`** | **`57.7%` (`T < 5.4636 s` & `< 42,991 B`)** | **`<= 9.98 s << 20.0 s`** |

### Reproducible Verification Commands & Results

| Gate | Command | Result |
|---|---|---|
| Lean hygiene guard | `python3 -I scripts/source-rule.py submissions/final/lean` | `1,023` files, `0` findings |
| `fs6` unit & `ForceWindow` HJB parity | `cargo +1.99.0 test -p fs6 --features p17 --release --offline` | `49/49` passed (`0` failed) |
| `r3core` `step_h` schedule & projection | `cargo +1.99.0 test -p r3core step_h --features p17 --release --offline` | `6/6` passed (`0` failed) |
| 3-tier assembly build + shrink check | `./build-asm.sh --variants "v2 v4p v4" --shape p17 --q-asm ./qblob.s --verify-shrink WORK_DIR` | Fat-LTO `-O3`, `verify-shrink` match, `127` matched `.p2align 5` hot loops on `v4` |
| Linked static binary KATs | `LVM_CPU=v2 prover kat` | `12/12` passed (`qS 1721`, `short front 12606`, `CompactB \|pi\| 51283`, `fsLenOK: ok`) |

### Limitations

- Proof-size outcomes remain stochastic functions of the official judge's fresh PRF key `k` and 16 sampled leaf seeds (`sigma ≈ 160 B` after optimal stopping); approximately `42.3%` of single-stream draws may fall above `42,991 B` or `5.4636 s`.
- All optimizations are strictly soundness- and transcript-preserving (`0` changes to `claim.json`, `qblob.s`, or the `1,023`-module Lean `4.36.0` verifier closure).

### Shipped Assembly SHA-256 Digests (`submissions/final/prover/`)

- `dispatch.s`: `2a5e771c3005fe85823ce5b5c5c7db8a612880c9bbde7e10e827c2cd20e0ac69`
- `prover-v2.s`: `d51b8f4b3cafc593739bc86489f7d1cdf67f7b7cf444ebb641b042ad1f4be06c`
- `prover-v4p.s`: `f44441a2bc70def08d322ecb241c3b2bd201e96a674f02ebea7f57cf2f6a1e47`
- `prover-v4.s`: `60b8dc89702484d49b7c27ec042364328deef5a4d702eae0fcff7915f36ccbea`
- `qblob.s`: `cf876201b489608b9f8061fe0b48cc7a019893fbc63e2d53a51550638f71b07f`
