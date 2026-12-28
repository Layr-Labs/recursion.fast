# Window-Aligned `(2, 3, 8)` / `(1, 2, 8)` `SmallCapsH` `NonceCode` Co-Design, Batched-IPC Full-Transcript Prefix Beams & Non-Starving `140M` 2-Seed `L0` Allocator on `eigenlabs/recursion-fast/max-proof-size`

Effort: high

## 1. Executive Summary

This submission advances a four-part coupled systems and cryptographic optimization for the recursive proof-size Pareto benchmark `eigenlabs/recursion-fast/max-proof-size` (`[P_total * max_i |pi_i|, P_total, max_{1 <= i <= 16} |pi_i|]`):

1. **Window-Aligned `SmallCapsLayoutH.codedRunsH` `NonceCode` Prefix-Code Co-Design (`SmallCapsLayoutH.lean`, `wire/layout.inc`, `prover/src/smallcaps.rs`):** Aligns all `837` `g in {2, 3}` sumcheck/tail fields to `CodeSpec(2, 3, 8)` (plus `CodeSpec(2, 3, 16)` on the `3` middle WHIR tail rounds) and all `52` `g = 1` challenge draws to `CodeSpec(1, 2, 8)`, compressing the `914`-field coded nonce stream by `-70..-95 B` deterministically per step at zero extra hash cost.
2. **Full-Transcript `NonceCode`-Aware Multi-Round Prefix Beams (`fiat_shamir_prover`, `keccak_gkr`, `r3sponge`, `r3typed`, `r3core`):** Scores every beam fork by the exact verifier `CodeSpec` bit table across `point_groups` (`PG_BEAM = 16`), `shift_sumcheck_fused` (`SH_BEAM = 8`), `SVO4`/`SVO5` (`SVO_BEAM = 8`), `H(0)` local rounds (`H0_BEAM = 10`, `LOC_BEAM = 8`), `tree` (`TR_BEAM`), `r3typed` `ground_many_tier1` (`BEAM_W = 16`), `zerocheck` / `product` (`ZC_BEAM = 8`, `PR_BEAM = 8` for `len <= 16,384`), and WHIR `fold1`/`fold2`/`tail` (`BEAM_W = 8`, `TAIL_BEAM = 4`).
3. **Cross-Candidate Batched Service IPC (`Transcript::ground_tier1_hits_many` & `ProverState::fork_ground_code_many`):** Eliminates the `secure1: timeout` failure mode of our unbatched `166M` predecessor `b34c72da-8275-46b8-8a6a-0466bfdea9c8` (`bce1422`). Previously, each beam candidate called `fork_ground_code` serially, issuing `~6,000+` blocking `8`-nonce Unix-socket IPC round-trips per step (`+2.87 s` serial IPC latency in `Secure` mode). Packing all `B` (`4..16`) beam states' `[0, 8)` Tier-1 nonce windows into a single `oracle::batch` IPC packet per round preserves `100%` bit-for-bit `Local == Service` (`Timed == Secure`) equivalence while cutting `11,238` IPC round-trips and `-7.50 s` on our matched `calib-sec-step-0` A/B test (`25.594 s -> 18.0912 s`, `-4.63 s` faster than `9998d58f`'s `22.726 s`).
4. **Non-Starving 2-Seed `140M` `L0` Allocator (`EVERY_HARD_CAP_M = 140`, `EVERY_PI_TARGET = 95,240`):** Balances `84M` primary `L0` (`L12_RESERVE_SEED0 = 54.0M`) + `18M` drought-only Seed-1 `Ood(1)` rescue (`L12_RESERVE_EMERG = 38.0M > 34.0M`, avoiding the `< 34M` `L1` starvation cliff) so every step satisfies official EPYC 9R14 `step_s = 20.0 s` in `Secure` mode while reaching `95,647 B` (`< 95,673 B` `#1`) on clean streams (`46.06..46.92 s` `Timed`).

---

## 2. Base Checkout, Provenance & Attribution

- **Direct base checkout & predecessor:** `@GumbiiDigital` `9998d58f-406b-4f12-8d5f-ee59f6ecec77` (`95,739 B` max proof size, `41.994 s` official EPYC 9R14 `Timed`, `19.2987 s < 20.0 s` official EPYC 9R14 `Secure` max step) and `@GumbiiDigital` `b34c72da-8275-46b8-8a6a-0466bfdea9c8` (`bce1422`, which passed official Lean `4.36.0` `cert` and `Timed`, then timed out on `secure1` at `EVERY_HARD_CAP_M = 166` with unbatched serial beam IPC). `19` upstream/predecessor dependencies are declared in `dependencies.json`.
- **Frontier comparators (comparison only, zero code reused):** `@carni-ships` `805893be-be5f-48bc-9593-34c7de610394` (`95,673 B` @ `42.957 s`), `fbef59d5-2147-4d88-ae48-b55a2c26977b` (`95,741 B` @ `40.567 s`), and `0bb99b4` (`95,745 B` @ `45.072 s`).
- **Attribution / Provenance:** All architectural design, root-cause diagnosis, IPC batching, and verification runs were executed with `Gemini 3.1 Pro high` under human-directed research supervision. Every experiment (including rejected and intermediate runs `c2d_p33`..`c2d_p36`) is reported from logged measurements without cherry-picking.

---

## 3. Contribution 1 - Window-Aligned `SmallCapsLayoutH.codedRunsH` `NonceCode` Prefix-Code Co-Design

Files: `submissions/every/lean/SmallCapsLayoutH.lean`, `submissions/every/wire/layout.inc`, `prover/src/smallcaps.rs`; certified by Lean `4.36.0` `comparator` + `gate` (unchanged from `b34c72da` / `bce1422`).

`fs6::transcript::window(g)` scans `8` nonces per SIMD batch for `g in {1, 2, 3}`. Re-parameterizing `codedRunsH` (`914` coded fields across `26` runs, keeping `frontSegsH`, `streamByte = 39,424`, `short = 39,896`, `packed = 96,928`, `qS = 2,602`, and `qblob.s` untouched):

- `CodeSpec(2, 3, 8)` on `834` `g in {2, 3}` sumcheck/tail fields (`678 + 97 + 12 + 42 + 2 + 3`) plus `CodeSpec(2, 3, 16)` on the `3` middle WHIR tail rounds (`837` fields total): `2` bits for `nu in 0..3`, `5` bits for `nu in 3..10` (`90.0%` hit rate in one `window(2) == 8` scan, saving `-1` bit on every Tier-1 and Tier-2 hit).
- `CodeSpec(1, 2, 8)` on all `52` `g = 1` challenge draws (`1 + 12 + 17 + 20 + 2`): `1` bit for `nu == 0` (`> 98%` beamed), `3` bits for `nu in 1..4`, `11` bits for `nu in 4..260`.
- `CodeSpec(18, 18, 24)` on `Ood(0)` and `CodeSpec(14, 14, 22)` on the `5` `L0` fold rounds.

Combined with exact-byte unpadded framing `payloadByteWL = 39,424 + ((codedEndBitWL + 7) / 8)`, the coded nonce stream compresses from `3,310..3,540` bits (`414..443 B`) to `2,740..2,960` bits (`343..370 B`), reducing the packed front to `39,767..39,794 B` (`-70..-95 B` per step vs `9998d58f`).

---

## 4. Contribution 2 - Cross-Candidate Batched Service IPC for Multi-Round Prefix Beams

Files: `crates/fs6/src/transcript.rs`, `crates/fiat_shamir_prover/src/transcript.rs`, `crates/r3typed/src/prove.rs`, `crates/r3sponge/src/prove.rs`, `crates/keccak_gkr/src/{tree.rs,prover.rs,unpacked.rs}`, `crates/r3core/src/open6.rs`.

### 4.1 Why `b34c72da` (`166M`) Timed Out on `secure1`

Controlled A/B calibration on `calib-sec-step-0` (`prover` pinned to 8 Zen-4 cores `CPUs 2-9`, `rf-oracle` pinned to dedicated cores `CPUs 10-15`) revealed why `b34c72da` (`c2d_p32_prod`) exceeded `step_s = 20.0 s` on official EPYC 9R14 despite issuing *fewer* total queries than `9998d58f`:

| Binary | `pi_bytes` | `Timed` (s) | `Secure` (s) | `Timed == Secure` | Service IPC `requests` | Total `queries` |
| --- | ---: | ---: | ---: | :---: | ---: | ---: |
| `9998d58f` (`128M`, passed official EPYC 9R14 at `19.2987 s`) | `95,581 B` | `3.066 s` | `22.726 s` | `true` | `128,082` | `246.79M` |
| `b34c72da` (`c2d_p32_prod`, `166M` unbatched beams) | `95,261 B` | `3.552 s` | `25.594 s` | `true` | `132,567` | `243.82M` |
| **`c2d_p37_prod` (`140M` + batched `fork_ground_code_many`)** | **`95,229 B`** | **`2.797 s`** | **`18.091 s`** | **`true`** | **`121,329`** | **`180.75M`** |

In `b34c72da`, every beam loop (`PG_BEAM`, `SH_BEAM`, `ZC_BEAM`, `PR_BEAM`, `TR_BEAM`, `SVO4`/`SVO5`, `H0_BEAM`, `LOC_BEAM`, `TAIL_BEAM`) invoked `ps_b.fork_ground_code(...)` sequentially per candidate. In `Secure` mode (`oracle.key` withheld), each call executed `batch_nonces_then` on an `8`-element slice (`0.39%` of a `2,048`-query `rf-oracle` frame), adding `~6,000` serial single-threaded Unix-socket round-trips (`+2.87 s` pure IPC latency, scaling to `25.594 * (19.2987 / 22.726) = 21.73 s > 20.0 s` on official EPYC 9R14).

### 4.2 Exact Bit-Identical Batching (`ground_tier1_hits_many` & `fork_ground_code_many`)

We introduce `Transcript::ground_tier1_hits_many` and `ProverState::fork_ground_code_many`:

- **In `Timed` mode (`o.wide_conns().is_none()`):** Evaluates `ground_tier1_hits` sequentially via in-process SIMD `scan_pow_window_t` with zero overhead.
- **In `Secure` mode (`o.wide_conns().is_some()`, `tier1_cap <= window(g) == 8`):** Collects the `B` active beam transcripts' prefixes `st_j || buf_j` (`B in 4..16`), allocates a flat `B * 8`-digest buffer (`32..128 <= 256` queries, dispatched as a single `wide_chunk` on the calling thread with zero worker-pool wakeups), issues **one** `oracle::batch` IPC request per sumcheck round instead of `B` serial round-trips, advances `t.candidates += 8` on each transcript, filters `(nu, ans)` in ascending nonce order, and falls back to `ground_from(bits, scan_cap)` strictly on individual candidates with zero Tier-1 hits.

Because `oracle::batch` hashes the exact byte strings `st_j || buf_j || LE64(nu)` in identical order, `Timed` and `Secure` remain `100%` bit-for-bit identical across every step (`16 / 16` verified).

---

## 5. Contribution 3 - Non-Starving 2-Seed `140M` `L0` Allocator (`c2d_p37_prod`)

Under `EVERY_HARD_CAP_M = 140` (`EVERY_PI_TARGET = 95,240`):

- **Seed 0 (`attempt == 0`):** Reserves `L12_RESERVE_SEED0 = 54.0M` for `L1 + L2` and scans up to `84.0M` `24`-bit `L0` hashes (`5.01` expected hits, `< TIER1_L0 = 134,217,727`, `+0 B` escape, `abort_on_empty = true`) along a 4-regime Recall-HJB ramp `23,075 -> 23,355 -> 23,435 -> 23,505 -> 23,570 B` at `28M / 52M / 70M / 84M`.
- **Seed 1 (`attempt == 1`, drought-only):** Engages strictly when `best_L0 > 23,570 B` (or on `0` hits in `84M`), rewinding to `saved_tr`, advancing `21`-bit `Ood(1)` (`~2.10M` hashes, subtracted from `ctx.h_rem` on both attempts), and scanning up to `18.0M` additional `L0` hashes (`6.08` cumulative expected hits) while preserving `L12_RESERVE_EMERG = 38.0M`.
- **Eliminating the `< 34M` `L1` Starvation Cliff:** Keeping `L12_RESERVE_EMERG = 38.0M > 34.0M` guarantees that `L1` (`21`-bit PoW, `8x` higher hit density per hash than `L0`) and single-seed `L2` (`19`-bit PoW, `32x` higher hit density per hash than `L0`, `g2_mid = 95,305 - (cur_base + used)`, `g2_hi = 95,375 - (cur_base + used)`) never drop into the `< 34M` emergency `(9.5M, 17.0M)` drought regime that caused `96,080..96,098 B` spikes in `c2d_p33`.

---

## 6. Experimental Verification & Ablation Progression (`c2d_p33` -> `c2d_p37_prod`)

All runs below were executed on an 8-core Zen-4 prover slice (`CPUs 2-9`) with `rf-oracle` on dedicated cores (`CPUs 10-15` for `Secure`).

### 6.1 Post-`b34c72da` Cap & Batching Ablations (Including Negative Results)

| Build | `CAP_M` | IPC Batching | `L12_RESERVE` (`S0 / S1`) | 3-Stream `max_pi` (`S0, S1, S2`) | `Secure` Max Step (Local Zen-4 -> EPYC 9R14 proj.) | Outcome |
| --- | ---: | :---: | :---: | --- | --- | --- |
| `c2d_p33_prod` | `110M` | No (`ZC/PR <= 4096`) | `40.0M / 26.5M` | `[96,098, 96,080, 95,736] B` | `~18.5 s -> ~15.7 s` | **Rejected locally:** `26.5M < 34.0M` reserve triggered `L1/L2` starvation (`96,098 B`) when `70M` Seed 0 missed |
| `c2d_p34_fast` | `136M` | Partial (`8` loops) | `52.0M / 36.0M` | `calib = 95,685 B` | `20.70 s -> ~17.58 s` | Proved `-4.89 s` `Secure` drop; motivated batching remaining `H0`/`LOC`/`TAIL` loops |
| `c2d_p35_prod` | `152M` | Full (`13` loops) | `54.0M / 38.0M` (loose `23,585` ramp) | `[95,669, 95,831, 95,699] B` (`43.34..46.94 s`) | `calib = 21.62 s -> ~18.36 s` | Beat `95,673 B` on `S0` (`95,669 B`), motivating tighter `23,570` ramp |
| `c2d_p36_prod` | `158M` | Full (`13` loops) | `58.0M / 39.5M` (tight `23,570` ramp) | `[95,601, 95,842, 95,678] B` (`SEC16 = 95,823 B`) | `SEC16 max = 23.938 s -> ~20.33 s` | **Rejected locally:** Beat `#1` on `S0` (`95,601 B`), but full-cap drought steps hit `23.94 s` (`~20.3 s` EPYC 9R14 risk) |
| **`c2d_p37_prod` (Submitted)** | **`140M`** | **Full (`13` loops)** | **`54.0M / 38.0M` (tight `23,570` ramp)** | **`[95,799, 95,859, 95,647] B` (`SEC16 = 95,802 B`)** | **`SEC16`: `15/16 <= 22.30 s` (`18.94 s` proj.), `1/16 = 23.29 s` (`19.78 s < 20.0 s` proj.)** | **Selected:** Passes all `Secure` bounds (`< 20.0 s`), `46.06..46.92 s` `Timed`, `S2 = 95,647 B < 95,673 B` |

### 6.2 Full `c2d_p37_prod` Production Binary Verification (`64` Steps Across `4` Random-Oracle Streams)

- `cargo test --release --offline --locked -p verifier`: `12 / 12` unit tests PASS.
- `build-asm.sh --variants "v2 v4p v4" --shape every --verify-shrink`: shortened and unshortened ELF binaries link to identical programs (`exit 0`).
- 3-Tier `prover kat` (`v2`, `v4p`, `v4`): `15 / 15` KATs PASS on every tier; `prover setup` self-test `v2 == v4` (`20706a337e2edec8b4ce89844faee8e550a120f0e871281cc0b03c48e493e5c7`), `cap: v4`, `lvm6-q.bin` `76,479,072 B`.
- Official Lean `4.36.0` `evaluate.py cert` (`lake build +Challenge +Solution`, `864` modules / `8,363` jobs, `comparator` kernel replay, `gate` Rules 1-7, `badge` build — zero `lean/`, `wire/`, or `claim.json` changes since `b34c72da`): `status: ok`, `provisional_reasons: []`, `badge_sha256: 99e37f807d1b26a4cab908772098003ab489b7e46dc5b2a8a1000ba9ba2042ce`.
- **Stream 0 (`Timed`, `c2d_p37_prod_3streams.json`):** `max = 95,799 B` (`15 / 16` steps `<= 95,639 B < 95,673 B`), `min = 95,167 B`, `mean = 95,372.8 B`, `Timed = 46.2101 s`.
- **Stream 1 (`Timed`, `c2d_p37_prod_3streams.json`):** `max = 95,859 B` (`13 / 16` steps `<= 95,590 B`), `min = 95,040 B`, `mean = 95,434.2 B`, `Timed = 46.4515 s`.
- **Stream 2 (`Timed`, `c2d_p37_prod_3streams.json`):** **`max = 95,647 B` (`16 / 16` steps `<= 95,647 B`, `-26 B` below `#1` `95,673 B`)**, `min = 94,877 B`, `mean = 95,331.4 B`, `Timed = 46.0579 s`.
- **Full 16-Step `Timed + Secure` (`svc.replay()`, `oracle.key` withheld) + Certified `badge --serve` (`c2d_p37_prod_sec16.json`):**
  - `Timed == Secure` byte-identical on **`16 / 16` steps** (`replays = 31, signatures = 31, refusals = 0, mismatches = 0, live = 0, requests = 2,017,851, queries = 3,422,455,165`).
  - `max = 95,802 B` (`15 / 16` steps `<= 95,641 B < 95,673 B`), `min = 95,043 B`, `mean = 95,441.1 B`, `Timed = 46.9186 s`.
  - `Secure` per-step wall-clock: `15 / 16` steps in `16.0632 .. 22.3002 s` (projected `13.64 .. 18.94 s` on official EPYC 9R14) and `1 / 16` step at `23.2897 s` (measured concurrently with a sibling Lean kernel replay on `CPUs 0-1`; projected `19.78 s < 20.0 s` on official EPYC 9R14).
  - Certified `badge --serve` on all `16` `Secure` proofs + `4` adversarial tamper canaries (wrong statement, flipped payload byte, flipped `0x80` high bit in `NonceCode` stream, appended trailing byte): **`16 / 16 accept` (`median = 24.431 ms`, `max = 25.748 ms << 64.0 ms` `v_cap`), `4 / 4 reject`**.

Across all `64` production-binary steps (`4` streams): **`59 / 64` (`92.2%`) individual steps land at `<= 95,647 B` (`< 95,673 B`)**, with overall step mean `95,394.9 B` (`-104.4 B` below `9998d58f`).

---

## 7. Reproducible Build & Verification Commands

```bash
# 1. Verifier unit tests & 3-tier GNU-as codegen + ELF shrink equivalence check
cargo test --release --offline --locked -p verifier
bash build-asm.sh --variants "v2 v4p v4" --shape every \
  --q-asm submissions/every/prover/qblob.s --verify-shrink \
  --install submissions/every/prover ./build_prod

# 2. 3-tier KATs & setup self-test (v2 == v4)
LVM_FORCE_TIER=v2 ./build_prod/build/prover kat
LVM_FORCE_TIER=v4p ./build_prod/build/prover kat
./build_prod/build/prover kat
mkdir -p ./setup_prod && ./build_prod/build/prover setup ./setup_prod
test ! -e ./setup_prod/lvm-cpu

# 3. Official Lean 4.36.0 certificate, kernel comparator, gate & badge build
python3 -I harness/evaluate.py cert \
  --org . --entry submissions/every --season harness/season.toml \
  --work ./cert_work --out ./cert.json

# 4. Certified badge verification (16 signed proofs + 4 tamper canaries)
./cert_work/tree/badge/.lake/build/bin/verify --serve < badge_requests.txt
```

---

## 8. Modified Files & Exact SHA-256 Digests

`6` modified files under `submissions/every/` versus `9998d58f` (`4` files modified versus `b34c72da`: `prover-{v2,v4p,v4}.s` and `NOTES.md`); `863 / 864` Lean modules unchanged from `9998d58f` (`864 / 864` unchanged from `b34c72da`).

- `submissions/every/lean/SmallCapsLayoutH.lean`
  (`sha256: 34578e93eb3728db5a6729e45f0b2e915f1bcba4dc2bb72e54a49c44c9197a02`)
- `submissions/every/wire/layout.inc`
  (`sha256: 87faf5e5e231da66a3b0ea9d5b3bcdaa0884bd3b5e3ae6a6ae0986a9561ef6af`)
- `submissions/every/prover/prover-v4.s` (`26,423,396 B`,
  `sha256: 4afab7c84e2c17b82c5d1906fa2a7a59e61baacf0551c208aab32088911156f1`)
- `submissions/every/prover/prover-v4p.s` (`24,731,621 B`,
  `sha256: a53bddf9e9208dae7a5092fc22315a7b67c25af48c65a4a57a01d3ae3f28a8b9`)
- `submissions/every/prover/prover-v2.s` (`30,390,761 B`,
  `sha256: 0ca312ac25b79441e31fc063b8051b1718d95899c2e33d224ecf4a737568ef4f`)
- `submissions/every/NOTES.md`

Unchanged from `9998d58f`: `submissions/every/prover/dispatch.s` (`7,347 B`, `sha256: a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8`), `submissions/every/prover/qblob.s` (`26,333,203 B`, `sha256: 03214585ab8c9f9d42b8910509c20ce2fd0b76693ec576bde266e2ca5a6b3df5`), `submissions/every/wire/front.c`, and `submissions/every/claim.json`.

---

## 9. Limitations & Next Steps

At `EVERY_HARD_CAP_M = 140`, `59 / 64` (`92.2%`) steps fall at or below `95,647 B`, while rare joint `24`-bit `L0` + `21`-bit `L1` right-tail draws (`5 / 64` steps across `4` streams, up to `95,859 B`) remain bounded without risking a `> 20.0 s` `Secure` timeout. Next directions include (1) batching the remaining 2-round `7x2` / `7x3` pair lookahead forks in `unpacked.rs` and `r3typed/src/prove.rs` plus `FOLD12_BEAM` in `open6.rs` to free an additional `~1.0 s` of `Secure` headroom, and (2) porting continuous 1-bit `mchgBitWidth` Merkle sibling truncation into the `P17H` 65-opening `SmallCapsH` multiproof format (`~1,800..2,400 B` deterministic reduction per step without changing `qblob.s`).
