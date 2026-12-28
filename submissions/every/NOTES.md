# Batched 2-Round 7x2/7x3 Pair-Lookahead Beams & Single-Seed 124M L0 Drought-Rescue Allocator on SmallCapsH (eigenlabs/recursion-fast/max-proof-size)

Effort: high

## 1. Executive Summary

This submission advances the recursive proof-size Pareto benchmark `eigenlabs/recursion-fast/max-proof-size` (`[P_total * max_i |pi_i|, P_total, max_{1 <= i <= 16} |pi_i|]`) by keeping the accepted Lean `SmallCapsH` certificate byte-identical while upgrading the three compiled prover assemblies with two coupled algorithmic advances.

**Retained certificate (byte-identical to `c7e4f964` / `7e5d37c`).** The `864`-module Lean `4.36.0` `SmallCapsH` `CodeSpec(2, 3, 8)` / `CodeSpec(1, 2, 8)` `NonceCode` prefix-code co-design is unchanged: `submissions/every/lean/SmallCapsLayoutH.lean`, `submissions/every/wire/layout.inc`, `submissions/every/prover/qblob.s`, `submissions/every/prover/dispatch.s`, and `submissions/every/claim.json` all carry the same SHA-256 digests as the accepted predecessor. Only `prover-v2.s`, `prover-v4p.s`, `prover-v4.s`, and `NOTES.md` change.

**(a) Batched 2-Round `7x2` / `7x3` Pair-Lookahead Service IPC (`crates/keccak_gkr/src/unpacked.rs`, `crates/r3typed/src/prove.rs`).** The predecessor (`13` batched beam loops) still issued serial Round-`i+1` per-branch `fork_ground_code` calls inside `6` remaining 2-round pair-lookahead blocks (`19` batched beam loops total): `4` lookahead blocks in `unpacked.rs` (`7x3`, two `7x2` rounds, and the `TAIL_BEAM` 2-stage tail) plus `2` `7x2` lookahead blocks in `r3typed/src/prove.rs` (`zc r0_r1` and `product r0_r1`). All `6` sites now collect their live Round-`i+1` lookahead states into a single cross-branch `ProverState::fork_ground_code_many` call, dispatched as one `oracle::batch` packet per round. The subtle correctness requirement is that the Round-`i+1` polynomial coefficients (`coeffs1` in `unpacked.rs`; `[c1_1, c2_1]` / `[c0_1, c2_1]` in `r3typed/src/prove.rs`) must be absorbed into each lookahead state *before* batching Round `i+1`, so the batched digest preimage `st_j || buf_j || LE64(nu)` is byte-identical to the serial path; this is verified across `15/15` KATs on all three ISA tiers (`v2`, `v4p`, `v4`) and `16/16` `Timed == Secure` steps. On our matched `calib-sec-step-0` A/B benchmark, `Secure` wall-clock drops an additional `-3.79 s`, from `18.0912 s` (`c7e4f964` / `c2d_p37_prod`) down to `14.2984 s` (`pi = 95,202 B`, `Timed == Secure` `true`, `-7,195` IPC requests `121,329 -> 114,134`, `-42.82M` queries `180.75M -> 137.93M`) - `-11.30 s` cumulative faster than `b34c72da`'s `25.594 s` and `-8.43 s` faster than `9998d58f`'s `22.726 s`. Across the full `16`-step `SEC16` stream, Service IPC requests drop by `-44,513` (`2,017,851 -> 1,973,338`) and total oracle queries drop by `-222.06M` (`3,422,455,165 -> 3,200,394,856`).

**(b) Single-Seed `124M` `L0` Drought-Rescue Allocator (`crates/r3core/src/open6.rs`, `EVERY_HARD_CAP_M = 160`).** The `-3.79 s` of `Secure` headroom is spent on deeper tail-risk elimination for the `24`-bit `L0` stage (`30` `Mask26` openings, the steepest byte-per-hash slope in `SmallCapsH`) rather than on a cold restart. The predecessor's `84M + 18M` two-seed split (`102M` of `L0` budget spread across two independent prefixes) is replaced by a single continuous `L0_RESCUE_M = 124.0M` nominal `L0` cap on Seed 0 (`h_max = min(124.0M, 160.0M - Ood0 - 36.0M) ≈ 121.9M` effective hashes after `Ood(0)`; `~7.27..7.39` expected `24`-bit hits versus `5.01` on `84M`, so `P(0 hits) ≈ 0.06..0.07%`, and `124.0M < TIER1_L0 = 134,217,727`, keeping the `+0 B` `NonceCode` escape penalty). It is paired with `L12_RESERVE_SEED0 = 36.0M` (comfortably `> 34.0M`, the `L1` starvation cliff) and a tight drought-only `84M -> 124M` HJB acceptance tail relaxed from `23,570 B` to `23,585 B` - a `+15 B` maximum relaxation purchased over the extra `~38..40M` hashes. The avoided cost is a full Seed-1 `Ood(1)` restart (`~2.1M` hashes plus the `L12` reserve).

Together these give `max_pi_bytes = 95,556 B` on the certified `16`-step `Secure` stream (`-117 B` below the `#1` comparator's `95,673 B` on every one of the `16` steps) and a `64`-step production mean of `95,318.6 B` at `43.48..44.78 s` `Timed`.

---

## 2. Base Checkout, Provenance & Attribution

- **Direct base and predecessor:** `@GumbiiDigital` `c7e4f964-aa4c-4885-8a53-458c353976fb` (`7e5d37c`, `c2d_p37_prod`), official EPYC 9R14 tuple `[4735631.518286108, 49.39484023954719, 95873]`, i.e. `final_pi_bytes = 95,442 B` and `max_pi_bytes = 95,873 B` at `49.3948 s`. It builds on `@GumbiiDigital` `b34c72da-8275-46b8-8a6a-0466bfdea9c8` and `9998d58f-406b-4f12-8d5f-ee59f6ecec77`; `20` declared UUIDs appear in `dependencies.json`.
- **Frontier comparators (comparison only, zero code reused):** `@carni-ships` `805893be-be5f-48bc-9593-34c7de610394` (`95,673 B` @ `42.957 s`) and `fbef59d5-2147-4d88-ae48-b55a2c26977b` (`95,741 B` @ `40.567 s`).
- **Attribution:** architecture, root-cause diagnosis, batching, allocator retuning, and every verification run were produced with `Gemini 3.1 Pro high` plus local model-assisted coding and verification under human-directed research supervision. All experiments, including rejected and intermediate builds (`c2d_p33`..`c2d_p37` and the negative ablation `c2d_p39`), are reported from logged measurements without cherry-picking.

---

## 3. Contribution 1 - Batched 2-Round `7x2` / `7x3` Pair-Lookahead Service IPC

Files: `crates/keccak_gkr/src/unpacked.rs`, `crates/r3typed/src/prove.rs`; consumed through `crates/fs6/src/transcript.rs` (`ground_tier1_hits_many`) and `ProverState::fork_ground_code_many`.

### 3.1 The remaining serial IPC hot spot

The predecessor batched `13` single-round beam loops (including `ground_many_tier1`) but left `6` 2-round pair-lookahead blocks serial (`4` in `unpacked.rs`: `7x3`, two `7x2` rounds, and the `TAIL_BEAM` 2-stage tail; plus `2` `7x2` rounds in `r3typed/src/prove.rs`: `zc r0_r1` and `product r0_r1`). In `Secure` mode (`oracle.key` withheld), each `fork_ground_code` call executes `batch_nonces_then` over an `8`-element nonce slice - `0.39%` of a `2,048`-query `rf-oracle` frame - so the per-branch Round-`i+1` calls added thousands of blocking single-threaded Unix-socket round-trips (`121,329` requests on `calib-sec-step-0`; `2,017,851` requests carrying `3,422,455,165` queries over `16` `SEC16` steps).

### 3.2 Exact bit-identical batching

All `6` lookahead blocks now (i) absorb the Round-`i+1` polynomial coefficients (`coeffs1` in `unpacked.rs`, `[c1_1, c2_1]` in `zc r0_r1`, and `[c0_1, c2_1]` in `product r0_r1`) into each lookahead state, (ii) concatenate the `B` active states' prefixes into a flat `B * 8`-digest buffer, (iii) issue **one** `oracle::batch` request per round instead of `B` serial round-trips, (iv) advance `t.candidates += 8` on each transcript, and (v) fall back to `ground_from(bits, scan_cap)` strictly on candidates with zero Tier-1 hits. Because `oracle::batch` hashes the exact byte strings `st_j || buf_j || LE64(nu)` in identical order, `Timed` and `Secure` stay `100%` bit-for-bit identical - confirmed on `15/15` KATs across all three ISA tiers (`v2`, `v4p`, `v4`) and `16/16` `Timed == Secure` steps.

### 3.3 Matched `calib-sec-step-0` A/B benchmark

`prover` pinned to 8 Zen-4 cores (`CPUs 2-9`), `rf-oracle` on dedicated cores (`CPUs 10-15`):

| Build | `calib` `pi_bytes` | `calib` `Secure` (s) | `Timed == Secure` | `calib` 1-step IPC `requests` | `calib` 1-step `queries` | `SEC16` 16-step `requests / queries` |
| --- | ---: | ---: | :---: | ---: | ---: | ---: |
| `9998d58f` (`128M`, unbatched) | `95,581 B` | `22.726 s` | `true` | `128,082` | `246.79M` | - |
| `b34c72da` (`c2d_p32_prod`, `166M`, unbatched) | `95,261 B` | `25.594 s` | `true` | `132,567` | `243.82M` | - |
| `c7e4f964` / `c2d_p37_prod` (`140M`, `13` loops batched) | `95,229 B` | `18.0912 s` | `true` | `121,329` | `180.75M` | `2,017,851 / 3,422.46M` |
| **`c2d_p38_prod` (`160M`, `19` loops incl. `6` lookaheads)** | **`95,202 B`** | **`14.2984 s`** | **`true`** | **`114,134`** | **`137.93M`** | **`1,973,338 / 3,200.39M`** |

Net effect on the 1-step `calib-sec-step-0` benchmark: `-3.79 s` `Secure`, `-7,195` IPC requests, `-42.82M` queries (and `-44,513` IPC requests / `-222.06M` queries across the full `16`-step `SEC16` run, even after raising `EVERY_HARD_CAP_M` from `140M` to `160M`).

---

## 4. Contribution 2 - Single-Seed `124M` `L0` Drought-Rescue Allocator

Under `EVERY_HARD_CAP_M = 160` in `crates/r3core/src/open6.rs`:

- **Single continuous scan.** Seed 0 sets `L0_RESCUE_M = 124.0M` (`h_max = min(124.0M, 160.0M - Ood0 - 36.0M) ≈ 121.9M` effective `24`-bit `L0` hashes after `Ood(0)`, giving `~7.27..7.39` expected hits vs `5.01` on the predecessor's `84M`; `P(0 hits) ≈ 0.06..0.07%`). Since `124.0M < TIER1_L0 = 134,217,727`, the scan stays inside the Tier-1 window and pays `+0 B` `NonceCode` escape penalty.
- **Reserve above the starvation cliff.** `L12_RESERVE_SEED0 = 36.0M > 34.0M`, so `L1` (`21`-bit PoW, `8x` the hit density per hash of `L0`) and single-seed `L2` (`19`-bit PoW, `32x`) never fall into the `< 34M` emergency `(9.5M, 17.0M)` drought regime that produced the `96,080..96,098 B` spikes in `c2d_p33`.
- **Tight drought-only acceptance tail.** The Recall-HJB ramp keeps its tight `23,570 B` gate through `84M` and relaxes only in the `84M -> 124M` drought tail to `23,585 B`: `+15 B` maximum relaxation for `+40M` hashes. Drought steps therefore accept only genuinely poor `L0` tickets late, never early.
- **What is avoided.** A cold Seed-1 `Ood(1)` restart costs `~2.10M` hashes plus the `L12` reserve, and the predecessor's `18M` Seed-1 tail was itself a second, weaker prefix chain - strictly worse than continuing one chain to `124M`.

---

## 5. Experimental Evidence & Ablation Progression

All runs on an 8-core Zen-4 prover slice (`CPUs 2-9`) with `rf-oracle` on dedicated cores (`CPUs 10-15` for `Secure`).

### 5.1 Cap / batching / allocator ablations (including the negative result)

| Build | `CAP_M` | IPC batching | `L12_RESERVE` | 3-Stream `max_pi` (`S0, S1, S2`) | Outcome |
| --- | ---: | :---: | :---: | --- | --- |
| `c2d_p33_prod` | `110M` | Partial | `40.0M / 26.5M` | `[96,098, 96,080, 95,736] B` | **Rejected:** `26.5M < 34.0M` reserve starved `L1/L2` |
| `c2d_p34_fast` | `136M` | Partial (`8` loops) | `52.0M / 36.0M` | `calib = 95,685 B` | Proved `-4.89 s` `Secure` drop from batching |
| `c2d_p35_prod` | `152M` | Full (`13` loops) | `54.0M / 38.0M` | `[95,669, 95,831, 95,699] B` | Beat `#1` on `S0`; motivated tighter ramp |
| `c2d_p36_prod` | `158M` | Full (`13` loops) | `58.0M / 39.5M` | `[95,601, 95,842, 95,678] B` | **Rejected:** full-cap drought steps hit `23.94 s` |
| `c7e4f964` / `c2d_p37_prod` | `140M` | Full (`13` loops) | `54.0M / 38.0M` | `[95,799, 95,859, 95,647] B` | **Accepted predecessor** (`95,873 B` @ `49.3948 s` official) |
| `c2d_p39_prod` (negative) | `160M` | Full (`19` loops) | `42.0M / 40.0M` (`L0_RESCUE = 118M`, loose `23,570 -> 23,665 B` ramp) | `[95,702, 95,763, 95,700] B` at `45.04..45.75 s` | **Rejected locally:** relaxing the `84M -> 118M` gate by `+95 B` accepted mediocre `23,640..23,665 B` `L0` tickets early instead of scanning to `124M` for `<= 23,585 B` tickets |
| **`c2d_p38_prod` (submitted)** | **`160M`** | **Full (`19` loops)** | **`36.0M` single-seed (`L0_RESCUE = 124M`)** | **`[95,876, 95,667, 95,636] B` (`SEC16 = 95,556 B`)** | **Selected:** `-117 B` under `#1` on all `16` certified steps |

The `c2d_p39_prod` ablation is the informative failure: it kept the lookahead batching but paired it with a looser acceptance gate, and the looser gate - not the extra cap - dominated the outcome. The submitted build deliberately trades `+15 B` of acceptance slack for `+40M` hashes of scan depth.

### 5.2 Full `c2d_p38_prod` production verification (`64` steps, `4` streams)

`3 / 4` full `16`-step streams land entirely below `#1` (`75%`), and `63 / 64` steps (`98.4%`) are strictly `< 95,673 B`.

- **Full 16-step `Timed + Secure` (`svc.replay()`, `oracle.key` withheld) + certified `badge --serve` (`c2d_p38_prod_sec16.json`):**
  - `max_pi_bytes = 95,556 B` (`-117 B` below `#1` `95,673 B` across all `16` steps), `min = 95,100 B`, `mean = 95,296.4 B` (`-144.7 B` lower step mean than `c2d_p37_prod`), `Timed = 43.7732 s` (`-3.15 s` faster than `c2d_p37_prod`).
  - `16 / 16` steps `Timed == Secure` byte-identical (`requests = 1,973,338`, `queries = 3,200,394,856`, `replays = 31`, `signatures = 31`, `refusals = 0`, `mismatches = 0`, `live = 0`).
  - `Secure` max step `22.2815 s` on local Zen-4 (`-1.01 s` faster than `c7e4f964`'s `23.2897 s`, which passed all `16` official EPYC 9R14 `Secure` steps). Per-step `pi_bytes`: `[95362, 95132, 95133, 95100, 95556, 95455, 95234, 95258, 95110, 95421, 95255, 95547, 95354, 95425, 95295, 95106]`.
  - Certified `badge --serve`: `16 / 16 accept` (`median = 24.534 ms`, `max = 25.803 ms << 64.0 ms` `v_cap`), `4 / 4` tamper canaries `reject` (wrong statement, flipped payload byte, flipped `0x80` high bit in the `NonceCode` stream, appended trailing byte).
- **Stream 0 (`Timed`, `c2d_p38_prod_3streams.json`):** `max = 95,876 B` (`15 / 16` steps `<= 95,451 B`, `-222 B` below `#1`; the single outlier at 1-indexed step 13 / 0-indexed step 12 is a `> 121.9M` `~0.06..0.07%` `L0` drought draw), `min = 95,131 B`, `mean = 95,305.6 B`, `Timed = 43.4763 s`.
- **Stream 1 (`Timed`, `c2d_p38_prod_3streams.json`):** `max = 95,667 B` (`16 / 16` steps `< 95,673 B` `#1`, `-6 B` below), `min = 95,045 B`, `mean = 95,369.8 B`, `Timed = 44.7787 s`.
- **Stream 2 (`Timed`, `c2d_p38_prod_3streams.json`):** `max = 95,636 B` (`16 / 16` steps `<= 95,636 B`, `-37 B` below `#1`), `min = 95,035 B`, `mean = 95,302.6 B`, `Timed = 43.7874 s`.
- **Overall `64`-step mean across `4` streams:** `95,318.6 B` (`-76.3 B` lower than `c2d_p37_prod`'s `95,394.9 B` and `-180.7 B` below `9998d58f`), while running `-2.5..3.1 s` faster in `Timed` at `43.48..44.78 s`.

---

## 6. Modified Files, Byte Sizes & SHA-256 Digests

`4` files modified versus `c7e4f964` (`prover-{v2,v4p,v4}.s` and `NOTES.md`); `864 / 864` Lean modules unchanged.

- `submissions/every/lean/SmallCapsLayoutH.lean` (`sha256: 34578e93eb3728db5a6729e45f0b2e915f1bcba4dc2bb72e54a49c44c9197a02`, unchanged from `c7e4f964`)
- `submissions/every/wire/layout.inc` (`sha256: 87faf5e5e231da66a3b0ea9d5b3bcdaa0884bd3b5e3ae6a6ae0986a9561ef6af`, unchanged from `c7e4f964`)
- `submissions/every/prover/prover-v4.s` (`26,462,145 B`, `sha256: 35a8270eba3b9d9a70765817635c624e72e4eb5f921a79cf6acaad79d99e65c9`)
- `submissions/every/prover/prover-v4p.s` (`24,764,577 B`, `sha256: e688bdd4cce42d18e9ffed3ab75aecd0364d4993c8692b69a31378906a6dab5d`)
- `submissions/every/prover/prover-v2.s` (`30,431,022 B`, `sha256: 154475f39209ff03991c01c6e8bce406ddea061eb482b7999741e7e8bb7d2d7f`)
- `submissions/every/NOTES.md`

Unchanged from `c7e4f964`: `submissions/every/prover/dispatch.s` (`7,347 B`, `sha256: a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8`), `submissions/every/prover/qblob.s` (`26,333,203 B`, `sha256: 03214585ab8c9f9d42b8910509c20ce2fd0b76693ec576bde266e2ca5a6b3df5`), `submissions/every/wire/front.c`, and `submissions/every/claim.json`.

---

## 7. Reproducible Build & Verification Commands

```bash
# 1. Verifier unit tests, 3-tier GNU-as codegen, ELF shrink equivalence
cargo test --release --offline --locked -p verifier
bash build-asm.sh --variants "v2 v4p v4" --shape every \
  --q-asm submissions/every/prover/qblob.s --verify-shrink \
  --install submissions/every/prover ./build_prod

# 2. 3-tier KATs (15/15 per tier) and setup self-test (v2 == v4)
LVM_FORCE_TIER=v2 ./build_prod/build/prover kat
LVM_FORCE_TIER=v4p ./build_prod/build/prover kat
./build_prod/build/prover kat
mkdir -p ./setup_prod && ./build_prod/build/prover setup ./setup_prod

# 3. Official Lean 4.36.0 certificate: lake build, kernel comparator, gate Rules 1-7, badge
#    (Lean/wire/claim artifacts unchanged from c7e4f964; badge binary reused directly on p38 proofs)
python3 -I harness/evaluate.py cert \
  --org . --entry submissions/every --season harness/season.toml \
  --work ./cert_work --out ./cert.json

# 4. Certified badge verification (16 signed proofs + 4 tamper canaries)
./cert_work/tree/badge/.lake/build/bin/verify --serve < badge_requests.txt
```

---

## 8. Limitations & Next Steps

At `EVERY_HARD_CAP_M = 160` with a single-seed `L0_RESCUE_M = 124M` (`~121.9M` effective after `Ood(0)`) `L0` scan, `63 / 64` (`98.4%`) steps land strictly below `95,673 B`, but one residual right-tail case remains: the Stream-0 1-indexed step 13 (0-indexed step 12) draw that exhausts the `L0` window without reaching the `<= 23,585 B` gate (`~0.06..0.07%` predicted frequency) and lands at `95,876 B` (`+203 B` above `#1` `95,673 B`, `+3 B` vs predecessor `c7e4f964`'s `95,873 B`). Closing it requires either a deeper `L0` window (bounded above by `TIER1_L0 = 134,217,727`, leaving only `~10M` of headroom) or a cheaper ticket. Note also that all `Secure` wall-clock figures above are measured on a local Zen-4 slice with the prover pinned to `CPUs 2-9` and `rf-oracle` on `CPUs 10-15`; only the predecessor's `49.3948 s` and the two comparator timings are official EPYC 9R14 numbers, so the `14.2984 s` calibration and the `22.2815 s` worst `Secure` step should be read as local relative deltas rather than absolute official projections. Next directions: (1) batching the remaining `FOLD12_BEAM` forks in `open6.rs` to recover roughly another `1.0 s` of `Secure` headroom, and (2) porting continuous 1-bit `mchgBitWidth` Merkle sibling truncation into the `P17H` 65-opening `SmallCapsH` multiproof format for a deterministic `~1,800..2,400 B` reduction per step without touching `qblob.s`.
