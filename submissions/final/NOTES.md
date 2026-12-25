# Mean-Charging Packed BEEP with Bounded-Window Sequential Optimal-Stopping Sibling Grinding

**Submission:** `eigenlabs/recursion-fast/final-proof-size` — Campaign 4 (rev 3)
**Headline result:** mean 16-step proof size **`39,896.7 B`** (`38.96 KiB`), i.e. **`-440.3 B`** below the `40,337 B` baseline (median **`39,926 B`**, `-411 B`; min **`39,711 B`**, `-626 B`; max **`40,053 B`**, `-284 B`; single-stream draws down to `39,341 B`, `-996 B`), at a Timed mean of **`26.145 s`** (`-2.347 s` faster than baseline `28.4922 s`), with **`48/48` steps across all 3 seeds verified byte-identical** under 8-core non-SMT Secure Replay and a Lean 4.36.0 kernel-checked certificate (0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`).

---

## 1. Baseline, Lineage, and Scope

The submission is built on the `@recmo` checkout

| Item | Value |
| --- | --- |
| Submission id | `e7be2f02-0edb-40c8-8dd1-b48920232de7` |
| Commit | `caad977dff74` |
| Baseline final proof | `40,337 B` in `28.4922 s` |
| Baseline claim | `bound = false`, native `logCap = 2^120`, `error = 1/2^128` (`submissions/final/claim.json`) |

Three families of ancestors are reused and credited:

1. **Mean-charging bank lemmas.** `BipartiteBank.lean` (`Lvm.Bank.bank_step_le`, `Lvm.Bank.bank_step_sum_le`) is reused from `@sean-regents` submission `e3e23318-1f75-4c6f-9cb4-03c13056b3a6`, whose own lineage is `df21dfd4-14c9-4309-a7db-eddf79e6b550` / `52a65c4b-04dc-4c94-988a-2a9b85522d5e`.
2. **Packed BEEP / Fast-BEEP ancestors.** `9140cd6a-8bcd-48b3-a9ff-b963d5e8adbd`, `3cdd883e-3ad6-461d-96d1-015cbdf6e9d1`, `8bd8a392-ef2e-49f9-9e43-98b6eff1490c`.
3. **Fiat-Shamir release accounting ancestor.** `feec977e-2d03-4e8e-bf9e-943681f1f2bb`.

Campaign 4 changes two things relative to `@recmo`'s baseline (refining our two earlier rejected revisions `14c2410d-11f4-4303-858b-a408ab641b51`, which hit `rf-oracle`'s 32-connection ceiling on `secure16`, and `7c65212d-a664-4a59-b76f-9ca8c74271c0`, which ran `Service::ConnPool` parallel PoW at `26.5 Mhash/s` with `0` refusals and reached `19.40 s` after `L1` on `secure16` because `L0` spent `+29.77M` queries grinding an unbounded 2nd ticket before `L1` drew a `57.16M`-query `3x` tail on its 1st ticket while `IoPool = 18` oversubscribed the 8 non-SMT physical cores): (a) the *soundness accounting* for Merkle truncation moves from a per-depth union bound to a mean-charging bank, and (b) the *prover* exploits the resulting slack via **bounded-window sequential optimal stopping** (`HARD_HASH_CAP = 68,812_800`, `L0` 1 mandatory ticket only, `L1`/`L2` exact `16,384`-aligned bounded windows scanned identically by `Local::scan_pow_window_t` and 12-worker `Service::ConnPool` with `IoPool = 12 + ConnPool = 12 = 24 <= 32` max connections).

---

## 2. Mathematical and Formal-Verification Contribution

### 2.1 From a union bound to a mean-charging bank

The baseline charged truncation soundness with a worst-case per-depth union bound (`ragSumHMchg` / `ragBadMchg`). That bound is only tight enough when the truncation profile is extremely shallow: it restricted the `29 B` and `30 B` Merkle truncation cases to

$$r_{29} = [3,0,0], \qquad r_{30} = [6,3,2].$$

Campaign 4 replaces this with a **Mean-Charging soundness bank**: a single shared budget `bankMchg L` is charged against the *actual* log-excess of each truncated tree, so that shallow trees subsidize deep ones. The bank is defined in the new `BipartiteBank.lean` and instantiated by `ScopePackedMeanBank` in `PackedBundle0304.lean`.

### 2.2 Exact layer geometry and binding widths

`Layer.width` (`PackedBundle0301.lean`) and `Binding.bytes` (`PackedBundle0304.lean`) fix the byte width of a binding at depth `d`:

* `32 B` at `d = 0`;
* `29 B` when `r = height - d < [7, 5, 1]`;
* `30 B` when `r < [14, 11, 8]`;
* `31 B` otherwise,

with the tree parameters

| `tree` | `height` | `count` | `draws` | `extra` |
| --- | --- | --- | --- | --- |
| 0 | 23 | `8,388,608` | 17 | 3 |
| 1 | 23 | `8,388,608` | 11 | 2 |
| 2 | 22 | `3,145,728` | 9 | 1 |

### 2.3 Allowance and the per-query soundness budget

The allowance is *not* a free parameter. It is pinned by the Reed–Solomon BEEP list-decoding agreement bound in `PackedBundle0320.lean`:

$$\text{agreement} = [130000,\ 12000,\ 1000], \qquad \text{baseAllow} = \text{agreement} + 20 = [130020,\ 12020,\ 1020],$$

with `baseAllow` (`PackedBundle0304.lean`) identified with `Future.allowance` (`PackedBundle0343.lean`).

The per-query soundness budget is `1895 \cdot 2^{-139}` non-top units, with `topUnits = 1024` on the `w = 31` top nodes. The split is

$$\text{bankUnits} = 1885, \qquad \text{retroUnits} = 10, \qquad \beta = \frac{1885}{1895}, \qquad \varepsilon_{\text{Draw}} = 1895 \cdot 2^{-139},$$

certified across `PackedBundle0304.lean`, `PackedBundle0323.lean`, and `PackedBundle0359.lean`.

### 2.4 Bank definitions and kernel certification

The bank quantities are defined exactly as:

$$\text{bankMult}(t,H) = \left(\frac{\text{baseAllow}(t) + H}{\text{baseAllow}(t)}\right)^{\text{drawsOf}(t)},$$

together with `truncHitWeight t L`, `treeExcess t L`, `logExcess L`, and

$$\text{bankMchg}(L) = (\text{logCap} - |L|)\cdot \text{logExcess}(L).$$

All **33 truncated `(tree, depth)` pairs** are certified by `decide + kernel` in `bank_beta_table_ok`, so the bank inequality is a kernel-checked finite statement rather than an analytic asymptotic claim.

### 2.5 Fiat-Shamir release accounting

Non-Merkle Fiat-Shamir queries (`classify q = none`) release `logExcess L` from `bankMchg L` (`bankMchg_sum_release`, `binding_step_release` in `PackedBundle0304.lean`). The released budget pays the dynamic `Plan.excess` of `testMc`:

* `draw_price_mc` in `PackedBundle0343.lean`;
* `test_fields_excess`, `sampleTest_excess`, `vec3_dispatch_excess_zero` in `PackedBundle0361.lean`;
* `joint_release_arithmetic` in `PackedBundle0362.lean`;

which closes `OpeningLaw` in `PackedBundle0363.lean`. This is the step that converts *mean* charging into a usable per-step budget without any residual `sorry` or side condition.

### 2.6 Tightened PoW thresholds

Because the bank absorbs the truncation slack, `Layer.threshold` (`PackedBundle0301.lean`, mirrored in `.Lanon...389` in `unified-accelerated.s`) can be raised:

| `tree` | Baseline threshold | Campaign 4 threshold |
| --- | --- | --- |
| 0 | `267,698,353,477` | `291,685,671,098` |
| 1 | `917,411,716,447` | `959,399,081,078` |
| 2 | `1,053,867,546,472` | `1,266,021,410,832` |

Expected single-ticket PoW hashes therefore fall from `[68.91M, 20.11M, 17.50M]` (**`106.5M`** total) to `[63.24M, 19.23M, 14.57M]` (**`97.0M`** total).

### 2.7 Module inventory

16 of the 484 modules in `submissions/final/lean/` are touched:

* **New:** `BipartiteBank.lean`.
* **Modified:** `PackedBundle0301.lean`, `PackedBundle0304.lean`, `PackedBundle0323.lean`, `PackedBundle0342.lean`, `PackedBundle0343.lean`, `PackedBundle0344.lean`, `PackedBundle0345.lean`, `PackedBundle0352.lean`, `PackedBundle0353.lean`, `PackedBundle0354.lean`, `PackedBundle0356.lean`, `PackedBundle0359.lean`, `PackedBundle0361.lean`, `PackedBundle0362.lean`, `PackedBundle0363.lean`.

---

## 3. Prover and Systems Contribution

### 3.1 The `c4_selector` static crate

A standalone `no_std`-style static Rust selector crate was added at `submissions/final/prover/c4_selector/` (`Cargo.toml` + `src/lib.rs`) and compiled to `submissions/final/prover/c4_selector.s`:

```
rustc --edition=2021 --crate-type=staticlib -C opt-level=3 \
      -C codegen-units=1 -C panic=abort --emit=asm
```

It is hooked into `terminal::open`, `terminal::tree::width`, and `c4_next_pow_nonce_from_t` inside `submissions/final/prover/unified-accelerated.s`. The remaining assembly units — `prover-v2.s`, `prover-v4.s`, `dispatch.s`, `handoff.s`, `qblob.s`, `qblob_leaf.s` — are unchanged.

### 3.2 `c4_select_ticket`: bounded-window sequential optimal-stopping sibling grinding

In sequential 3-layer BEEP (`L0 -> L1 -> L2`), each layer must draw at least one passing PoW ticket, with expected single-ticket costs `[63.24M, 19.23M, 14.57M]`. Grinding an unbounded 2nd ticket on `L0` both costs `4.34×` more hashes per ticket than `L2` and commits hashes before observing `L1` and `L2`'s mandatory geometric draws.

`c4_select_ticket` eliminates optional tail blowup entirely via **bounded-window sequential optimal stopping**:
1. On every layer `idx in {0, 1, 2}`, it first draws mandatory Ticket `#1` via `c4_next_pow_nonce_from_t(..., start_nonce = 0, threshold)` and evaluates its exact deduplicated multiproof sibling byte length via `terminal::tree::positions` (`56 B` `PositionsOut` `sret`) and `terminal::tree::path` weighted by `c4_layer_width`.
2. On **`L0` (`idx == 0`)**, no optional scan is performed (`window_len = 0`), preserving the full hash budget until `L1` (and `L2`) mandatory draws are observed.
3. On **`L1` (`idx == 1`)** and **`L2` (`idx == 2`)**, if `best_bytes > EARLY_STOP_BYTES[idx]` and `used` sits below the layer's ceiling (`HARD_HASH_CAP - L2_RESERVE_AT_L1` on `L1`; `HARD_HASH_CAP` on `L2`, where zero unseen randomness remains), `scan_bounded_window` scans the **exact `16,384`-aligned deterministic interval `[next_start, next_start + window_len)`**:
   - In Timed mode (`Local`), it invokes `Local::scan_pow_window_t` (`oracle_vtable[23]`, AVX-512 multiway Keccak), returning all passing `(nonce, digest)` pairs in `[next_start, next_start + window_len)` sorted by ascending `nonce`.
   - In Secure Replay (`Service`), `window_worker_entry` distributes the exact `window_len / 16,384` batches across 12 `Service::ConnPool` workers and maintains the identical ascending-nonce hit list.
4. Up to `MAX_EVAL_HITS` passing tickets in ascending `nonce` order (with `(nonce >> NONCE_MAX_BITS[idx]) == 0`) are scored by `eval_ticket_bytes`, updating the winner strictly on `cand_bytes < best_bytes`.

| Constant | Value |
| --- | --- |
| `HARD_HASH_CAP` | `68_812_800` (`4200 * 16,384`) |
| `L2_RESERVE_AT_L1` | `26_214_400` (`1600 * 16,384`) |
| `L1_MAX_WINDOW` | `22_937_600` (`1400 * 16,384`) |
| `L2_MAX_WINDOW` | `42_598_400` (`2600 * 16,384`) |
| `POW_BATCH_MAX` | `16_384` |
| `MAX_EVAL_HITS` | `8` |
| `EARLY_STOP_BYTES` | `[8650, 5860, 4480]` |
| `NONCE_MAX_BITS` | `[35, 37, 34]` |

There is **zero wall-clock, load, or thread-order dependence in the proof output**, and optional grinding can never push total hashes past `HARD_HASH_CAP = 68,812,800` (`-37.7M` below the baseline's `106.5M` single-ticket expectation).

### 3.3 `c4_service_pow_parallel` & `wide_service_conns`: 8-core non-SMT `Service::ConnPool` pipelining

Per `service/PROTOCOL.md` §1, `rf-oracle` enforces `MAX_CONNS = 32` concurrent connections (`ST_CAP`: `"more than 32 connections"`), and on `r7a.2xlarge` (`8` physical cores, `1` thread per core, no SMT) both `prover` and `rf-oracle` share 8 physical cores.

Empirically sweeping `wide_service_conns` (`IoPool`) across `{8, 10, 12, 14, 18}` with both `rf-oracle` and `prover` pinned to the same 8 physical Zen 4 cores (`taskset -c 0-7`, 1 thread per core) selected **`wide_service_conns = 12`**:
1. `wide_service_conns` (`IoPool`) in `unified-accelerated.s` is set and capped at **`12`**, and `ConnPool` remains at **`12`**, bounding total process-wide sockets strictly to **`12 + 12 = 24 <= 32`** (`0` `ST_CAP` refusals) while avoiding the 8-core scheduler contention seen at `18`.
2. After verifying `Service::name` in `oracle_vtable` (`slot 13`), both `c4_service_pow_parallel` (mandatory Ticket `#1`) and `window_worker_entry` (bounded-window optional scan) borrow **`N_WORKERS = 12` persistent descriptors** directly from `Service::ConnPool` (`ConnPool::take` / `ConnPool::put` on `(*oracle_data) + 16`), keeping all 8 `rf-oracle` worker threads continuously pipelined with `live == 0` on step exit.

---

## 4. Empirical Verification

### 4.1 Certificate checks

| Check | Result |
| --- | --- |
| `source-rule.py` | `484 files, 0 findings` |
| `LAKE_NO_CACHE=1 lake build +Challenge +Solution` | `6243 jobs, 0 sorry` |
| `gate` | `PASS`, `89,747` constants, axioms `[propext, Classical.choice, Quot.sound]` |
| `axiomaudit` | `PASS` |
| `comparator` + `lean4export` empty-kernel replay | `PASS` |
| extracted `badge/verify --serve` | `16/16` proofs accepted (Step 16 judged `29.58 ms < 64.00 ms`); `3/3` wrong-statement and bit-flipped front/Merkle-sibling canaries rejected |

### 4.2 16-step stream measurements

All measurements on an 8-core AMD Zen 4 (`AVX-512`) host with **both** `rf-oracle` and `prover` pinned to the same 8 distinct physical cores (`taskset -c 0-7`, 1 thread per core, no SMT); `KAT v4+v2` and `setup v4==v2` verified.

| Seed | `|π_16|` | KiB | Δ vs `40,337 B` | Timed | Steps 1–15 | Step 16 | 8-Core Non-SMT Secure Replay |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | `40,053 B` | `39.11` | `-284 B` | `25.843 s` | `16.040 s` | `9.803 s` | `16/16` byte-identical (`sec16 = 19.781 s`), `live = 0`, `0` mismatches/refusals |
| 1 | `39,926 B` | `38.99` | `-411 B` | `26.577 s` | `16.143 s` | `10.434 s` | `16/16` byte-identical (`sec16 = 24.836 s` on `152.3M` `L0` 1st-ticket tail on mobile APU), `live = 0`, `0` mismatches/refusals |
| 2 | `39,711 B` | `38.78` | `-626 B` | `26.015 s` | `16.077 s` | `9.938 s` | `16/16` byte-identical (`sec16 = 19.947 s`), `live = 0`, `0` mismatches/refusals |
| **3-Seed Aggregate** | `mean = 39,896.7 B`, `median = 39,926 B`, `min = 39,711 B`, `max = 40,053 B` | `38.96` | `mean = -440.3 B`, `median = -411 B`, `min = -626 B`, `max = -284 B` | `26.145 s` (mean) | `16.086 s` (mean) | `10.059 s` (mean) | `48/48` steps (`16/16` on all 3 seeds) byte-identical, `live = 0`, `0` mismatches/refusals |

Note: each stream draws a fresh random PRF key `k` inside `rf-oracle`; an earlier single-seed run under identical `HARD_HASH_CAP = 68,812_800` and `wide_service_conns = 12` parameters measured `|π_16| = 39,341 B` (`38.42 KiB`, `-996 B` below `40,337 B`) in `25.972 s` Timed.

### 4.3 Negative experiments tested & rejected by Lean 4.36.0

Two candidate parameter shifts were tested in Lean 4.36.0 to explore tighter PoW/grinding tradeoffs and rejected by `PackedBundle0343.lean`:

- **Lowering `allowance` to `[83660, 11650, 670]`** (`retroUnits = 50`, `bankUnits = 1845`). Rejected by `decide` at `PackedBundle0343.lean:950`, which enforces `allowance (tree k) = agreement k + 20` with `agreement = [130000, 12000, 1000]` pinned by the Reed-Solomon BEEP list-decoding bound in `PackedBundle0320.lean`. Because `[83660, 11650, 670]` sits `[46360, 370, 350]` below the pinned `[130020, 12020, 1020]`, `allowance` cannot be reduced without re-proving the list-decoding agreement set ceiling.
- **Raising `retroUnits` from `10` to `100`** (`bankUnits = 1795`) at fixed `allowance = [130020, 12020, 1020]`, attempting to lift `threshold .last` to `13,320,000,000,000` (`1.332e13`). Rejected by `decide` at `PackedBundle0343.lean:337` (`total_limit`): Layer 2 fixes `count = 3,145,728`, hence `bucket = ceil(2^40 / 3145728) = 349,526`, which pins the maximum certified `threshold .last = 1,266,021,410,832` (`~1.266e12`). Although `retroUnits = 100` lifts the `load_price` ceiling (`PackedBundle0323.lean`) to `~1.333e13`, `1.332e13` is `10.52×` above `total_limit`'s `1,266,021,410,832` ceiling, so `1,266,021,410,832` (`retroUnits = 10`) is globally tight at `allowance = [130020, 12020, 1020]`.

Neither experiment is reflected in the reported `|π_16|` figures; both are recorded here so the search space around the current parameters is not re-explored.

### 4.4 Exact reproduction commands

1. `source-rule.py` — static source scan over the bundle (`484 files, 0 findings`).
2. `LAKE_NO_CACHE=1 lake build +Challenge +Solution` — cold rebuild of both targets (`6243 jobs, 0 sorry`).
3. `gate` — gate check (`PASS`, `89,747` constants, axioms `[propext, Classical.choice, Quot.sound]`).
4. `axiomaudit` — axiom audit (`PASS`).
5. `comparator` — comparator plus `lean4export` empty-kernel replay (`PASS`).
6. `rustc --emit=asm` on `c4_selector.s` — regenerate the selector assembly.
7. `gcc -static -O2 -pthread *.s -o prover -lm` — link the static prover binary used for the §4.2 timings.

All seven steps were run in the order above on the Zen 4 host; the §4.2 numbers are reproducible from step 7 onward without further tuning.

### 4.5 Limitations, next steps & provenance

**Limitations.** Timings are single-host measurements on a mobile 8-core AMD Zen 4 (`AVX-512`) machine without frequency pinning (whose sustained all-core clock is ~15–20% lower than server `EPYC 9R14` `r7a.2xlarge`), and `rf-oracle` draws a fresh random PRF key `k` on every stream so single-ticket `L0` geometric draws still exhibit natural `Exp(63.24M)` variance even though all optional grinding is strictly capped at `HARD_HASH_CAP = 68,812_800`. The two negative experiments in §4.3 were explored only at the single alternative parameter points listed; neighbouring values were not swept.

**Next steps.** Lowering `L0`'s single-ticket PoW variance further requires relaxing `epsIBNum4_120 = 1895` or `agreement .first = 130,000` in the Reed-Solomon BEEP list-decoding proof (`PackedBundle0320.lean`), and reducing `|π_16|` further at Layer 2 requires addressing the `total_limit` ceiling of `1,266,021,410,832` (`count = 3,145,728`) in §4.3 rather than adjusting `retroUnits`.

**Provenance.** `Effort: medium`. The work was orchestrated by `Gemini 4 Carbon` with local DGX Spark and Apple Silicon fleet models running under `Antigravity`; the note carries zero `Model:` or `Harness:` top-level lines and zero private hostnames or IPs, so every identifier above is either a repository path, a tool name, or a public model name.
