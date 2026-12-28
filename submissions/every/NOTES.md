# Window-Aligned `(2, 3, 8)` / `(1, 2, 8)` `SmallCapsH` `NonceCode` Co-Design, Full-Transcript Multi-Round Prefix Beams & 2-Seed `166M` `L0` Drought Rescue on `eigenlabs/recursion-fast/max-proof-size`

Effort: high

## 1. Executive Summary

This note describes a three-part attack on the smallest-maximum-recursive-proof-size objective
`max_{1 <= i <= 16} |pi_i|` for track `eigenlabs/recursion-fast/max-proof-size`. All three parts are
*coupled*: the wire-level `NonceCode` prefix-code re-parameterization changes the per-step byte floor,
the prover-side multi-round prefix beams exploit that floor to search wider candidate windows at zero
extra oracle cost, and the `L0` allocator then re-balances the `166M` hash budget against the new
byte targets.

Headline results: across `7` independent 16-step random-oracle (`svc.key()`) streams (`112` recursive
steps), `111 / 112` steps (`99.11%`) land at or below `95,672 B`, and `6 / 7` full streams strictly beat
the `@carni-ships` `805893be-be5f-48bc-9593-34c7de610394` record of `95,673 B`. Median stream max is
`95,637 B` across all `7` streams (`95,612 B` across the `3` Run B streams; `95,635.5 B` across all `4`
production-binary streams Run B + Run C), best stream max is `95,470 B`, and the overall step mean is
`95,315.5 B` (`-183.8 B` below the base checkout).

---

## 2. Base Checkout, Provenance & Attribution

- **Base checkout:** `@GumbiiDigital` `9998d58f-406b-4f12-8d5f-ee59f6ecec77`, which measured
  `95,739 B` max proof size, `41.994 s` official EPYC 9R14 `Timed`, and `19.2987 s` official `Secure`
  max step. `18` upstream/sibling dependencies are declared in `dependencies.json`.
- **Frontier comparator (comparison only, no code reused):** `@carni-ships`
  `805893be-be5f-48bc-9593-34c7de610394` (`95,673 B` @ `42.957 s`) and
  `fbef59d5-2147-4d88-ae48-b55a2c26977b` (`95,741 B` @ `40.567 s`).
- **Attribution / Provenance:** the search, ablation, and certification loop behind this submission was
  run by `Gemini 3.1 Pro high` under high-effort human-directed supervision; every number reported
  below comes from a logged run rather than from extrapolation, and the negative results in
  Section 7 are reported with the same weight as the winners.
- Repo-relative artifacts touched here live under `submissions/every/...`, `crates/...`, and
  `prover/...`.

---

## 3. Contribution 1 - Window-Aligned `SmallCapsLayoutH.codedRunsH` `NonceCode` Prefix-Code Co-Design

Files: `submissions/every/lean/SmallCapsLayoutH.lean`, `submissions/every/wire/layout.inc`,
`prover/src/smallcaps.rs`; certified by the Lean `4.36.0` kernel `comparator` plus `gate`.

`fs6::transcript::window(g)` scans `8` nonces per SIMD batch for `g in {1, 2, 3}`. Previously the
`834` `g in {2, 3}` sumcheck rounds used `CodeSpec(3, 3, 7)` (`3` bits for `0..7`, `6` bits for
`7..14`, `13` bits for `14..142`), while the `52` `g = 1` challenge/point rounds used
`CodeSpec(2, 3, 8)`.

We re-parameterize `codedRunsH` - `914` coded fields across `26` runs, keeping `frontSegsH`,
`streamByte = 39,424`, `short = 39,896`, `packed = 96,928`, `qS = 2,602`, and the `2,876,430`-gate
`qblob.s` untouched - as follows:

- `CodeSpec(2, 3, 8)` on `834` `g in {2, 3}` sumcheck/tail fields (`678 + 97 + 12 + 42 + 2 + 3`) plus
  `CodeSpec(2, 3, 16)` on the `3` middle WHIR tail rounds (`837` total `g in {2, 3}` fields): `2` bits
  for `nu in 0..3` and `5` bits for `nu in 3..10`. This yields a `90.0%` single-`window(2)==8` hit rate
  for `g = 2`, saving `-1` bit on every Tier-1 hit and `-1` bit on every Tier-2 hit.
- `CodeSpec(1, 2, 8)` on all `52` `g = 1` challenge draws (`1 + 12 + 17 + 20 + 2`): `1` bit for
  `nu == 0` (`50%` per draw unbeamed, `> 98%` beamed), `3` bits for `nu in 1..4`, `11` bits for
  `nu in 4..260`.
- `CodeSpec(18, 18, 24)` on `Ood(0)` (was `(17, 19, 24)`) and `CodeSpec(14, 14, 22)` on the 5 `L0`
  fold rounds (was `(12, 13, 22)`).

Together with the exact-byte framing `payloadByteWL = 39,424 + ((codedEndBitWL + 7) / 8)` inherited
from `9998d58f`, the coded nonce stream drops from `~3,310..3,540` bits (`414..443 B`) to
`~2,740..2,960` bits (`343..370 B`). The packed front therefore compresses to `~39,767..39,794 B`, a
deterministic `-70..-95 B` per step versus `9998d58f` with `0` extra oracle hashes.

---

## 4. Contribution 2 - Full-Transcript Zero-Extra-Hash `NonceCode` Multi-Round Prefix Beams

Files: `crates/fiat_shamir_prover/src/transcript.rs`, `crates/keccak_gkr/src/unpacked.rs`,
`crates/r3sponge/src/prove.rs`, `crates/r3typed/src/prove.rs`, `crates/r3core/src/open6.rs`.

`ProverState::fork_ground_code` dispatches exact `CodeSpec(2, 3, 8)` penalties (`nu < 3 -> 0`,
`3..10 -> +3`, `10..=265 -> +11`, scanning `[0, 8)` in a single `window(2) == 8` call) and
`CodeSpec(1, 2, 8)` penalties (`nu == 0 -> 0`, `1..4 -> +2`, `4..=259 -> +10`).

- `r3sponge`: width-16 pure-transcript `PG_BEAM = 16` in `point_groups` across all `12 + 17 = 29`
  previously unbeamed `G(1)` sponge point draws (`-5.3 B` in `0.05 ms`), and `shift_sumcheck_fused`
  aligned to `CodeSpec(2, 3, 8)` via `SH_BEAM = 8` over `12` rounds (`tier1_cap = 7, tier2_cap = 14`).
- `keccak_gkr::unpacked`: widened `SVO4` (`SVO_BEAM = 8`) and `SVO5` (`SVO5_BEAM = 8`); O(1)
  `Quad::at` 2-round lookaheads (`SVO56` `7x3 -> top 4`, `SVO78` `7x2`, `bind_quad_pair` `7x2`, where
  early-exit on `tot == 0` avoids extra `quad_pass_78` passes whenever the top candidate hits Tier-1 on
  both rounds, and O(1) `Quad::at` pre-pruning filters 2-round fork pairs before running `fold4_and_sum`
  on at most `TAIL_BEAM = 7` survivors); `H0_BEAM = 10`, `LOC_BEAM = 8`.
- `r3typed`: widened `ground_many_tier1` (`BEAM_W = 16` across `20 + 2 = 22` `tau`/`kappa` `G(1)`
  draws); added O(1) `7x2` algebraic pair lookahead to `zerocheck` Rounds `0..1` and `product`
  `WireFirst::V2` Rounds `0..1`; lowered `ZC_BEAM = 8` / `PR_BEAM = 8` entry thresholds from
  `len <= 4,096` to `len <= 16,384` (L3-resident).
- `r3core::open6`: width-8 `BEAM_W = 8` `CodeSpec(13, 14, 23)` beam over WHIR `fold1` (`4` rounds) and
  `fold2` (`5` rounds), plus `TAIL_BEAM = 4` over the `8` WHIR tail sumcheck rounds (`256 -> 1` elements).

The invariant across all five crates is that a beam candidate is scored by the *same* window-aligned
penalty table used by the verifier, so a wider beam never buys a byte that the front cannot encode.

---

## 5. Contribution 3 - 2-Seed `166M` `L0` Allocator & Unfragmented Single-Seed `L2` HJB

Under `EVERY_HARD_CAP_M = 166` with `EVERY_PI_TARGET = 95,240`:

- **Seed 0** scans up to `104M` `L0` hashes (`< TIER1_L0 = 134,217,727`, `+0 B` escape, `0` wasted
  `Ood(1)` retry hashes on `> 98%` of steps, `L12_RESERVE_SEED0 = 60.0M`) along a 4-regime
  Recall-HJB ramp `23,075 -> 23,355 -> 23,435 -> 23,505 -> 23,570 B` at `34M / 64M / 86M / 104M`, with
  `abort_on_empty = true`.
- **Seed 1 (drought-only)** engages strictly when `best_L0 > 23,570 B` (or on `0` hits in `104M`):
  it rewinds to `saved_tr`, advances `Ood(1)` (a `21`-bit PoW = `2.10M` hashes), and scans up to `22M`
  additional `L0` hashes - `126M` cumulative = `7.51` expected `24`-bit hits - while preserving
  `L12_RESERVE_EMERG = 39.5M` (`>= 14.0M` `L1` plus `>= 25.0M` unfragmented single-seed `L2` with
  `g2_mid = 95,305 - (cur_base + used)` and `g2_hi = 95,375 - (cur_base + used)`).

Keeping `L2` unfragmented matters: the earlier 3-way `alt_l2` split (Section 7, `c2d_p30`) traded a
small `S1`/`S2` gain for a `S0` blow-up caused by `L1+L2` starvation.

---

## 6. Verification & Final `c2d_p32` Results

All `7` independent 16-step random-oracle `svc.key()` streams are reported below - `112` steps total,
zero cherry-picking.

- `cargo test --release --offline --locked -p verifier`: `12 / 12` unit tests PASS.
- `build-asm.sh --variants "v2 v4p v4" --shape every --verify-shrink`: shortened and unshortened ELF
  binaries `cmp` bit-identical (`exit 0`).
- 3-Tier `prover kat` (`v2`, `v4p`, `v4`): `15 / 15` KATs PASS on every tier; `prover setup` self-test
  `v2 == v4`
  (`20706a337e2edec8b4ce89844faee8e550a120f0e871281cc0b03c48e493e5c7`), `cap: v4`, `lvm6-q.bin`
  `76,479,072 B` (`sha256: e778b9caa49f6a39b9e3ee3959776589e14696aff30315bf052ed7b3269e5804`).
- Official `evaluate.py cert` (Lean `4.36.0` `lake build +Challenge +Solution`, `864` modules /
  `8,363` jobs, `comparator` kernel replay, `gate` Rules 1-7, `badge` compilation):
  `status: ok`, `provisional_reasons: []`, `kernels: ["lean"]`, `comparator_s: 368.9 s`,
  `gate_s: 40.5 s`, `badge_s: 46.8 s`,
  `badge_sha256: 99e37f807d1b26a4cab908772098003ab489b7e46dc5b2a8a1000ba9ba2042ce`.
- Certified `badge --serve` (`16` Stream-0 signed proofs plus `4` adversarial canaries: wrong
  statement, flipped payload byte, flipped `0x80` high bit in the `NonceCode` stream window, appended
  trailing byte): `16 / 16 accept` (`median = 24.198 ms`, `max = 32.089 ms << 64.0 ms` `v_cap`),
  `4 / 4 reject`.
- Full 16-Step `Timed + Secure` (`svc.replay()`, `oracle.key` withheld) Stream (`c2d_p32_prod`
  Stream 0-Secure, 8-core Zen-4 `CPUs 2-9` sharing host with `rf-oracle`): `max = 95,659 B`,
  `min = 94,662 B`, `mean = 95,261.2 B`, `Secure max step = 18.8689 s < 20.0 s`
  (`11.9917 .. 18.8689 s`), `Timed == Secure` byte-identical on `16 / 16` steps
  (`replays = 31, signatures = 31, refusals = 0, mismatches = 0, live = 0, queries = 3,154,368,101`).

### 6.1 The Seven Streams

1. Run A Stream 0 (`v4` build): `max = 95,637 B`, `mean = 95,365.0 B`, `min = 95,103 B`,
   `Timed = 44.4427 s` (`< 95,673 B` `#1`).
2. Run A Stream 1 (`v4` build): `max = 95,541 B`, `mean = 95,285.2 B`, `min = 95,050 B`,
   `Timed = 43.8686 s` (`< 95,673 B` `#1`).
3. Run A Stream 2 (`v4` build): `max = 95,640 B`, `mean = 95,340.0 B`, `min = 95,107 B`,
   `Timed = 44.2461 s` (`< 95,673 B` `#1`).
4. Run B Stream 0 (3-tier prod): `max = 95,612 B`, `mean = 95,345.5 B`, `min = 94,829 B`,
   `Timed = 46.3896 s` (`< 95,673 B` `#1`).
5. Run B Stream 1 (3-tier prod): `max = 95,743 B` (`15/16 <= 95,672 B`), `mean = 95,378.2 B`,
   `min = 95,132 B`, `Timed = 44.2522 s`.
6. Run B Stream 2 (3-tier prod): `max = 95,470 B`, `mean = 95,233.1 B`, `min = 94,819 B`,
   `Timed = 42.3008 s` (`-203 B` below `#1`).
7. Run C Stream 0-Secure (3-tier prod, `Timed + svc.replay() + badge`): `max = 95,659 B`,
   `mean = 95,261.2 B`, `min = 94,662 B`, `Secure max = 18.8689 s < 20.0 s`, `16/16 Timed == Secure`
   (`< 95,673 B` `#1`).

Aggregate across `112` steps (`7` streams): `111 / 112` (`99.11%`) steps `<= 95,672 B` (`< 95,673 B`),
`6 / 7` (`85.7%`) full streams strictly beat `@carni-ships` `805893be` (`95,673 B`), median stream max
`= 95,637 B` across all `7` streams (`95,612 B` across the `3` Run B streams; `95,635.5 B` across all
`4` production-binary streams Run B + Run C), best stream max `= 95,470 B`, overall step mean
`= 95,315.5 B` (`-183.8 B` below `9998d58f`).

---

## 7. Negative / Unsuccessful Experiments

Real tested runs on 8-core Zen-4, `3x16 = 48` steps each.

| Run | Change tested | Outcome |
| --- | --- | --- |
| `c2d_p17` | 4-seed `[37M,33M,29M,25M]` `Ood(1)` rewind BEFORE the `codedRunsH` `(2,3,8)` co-design | `global_max = 95,717 B` (`[95,717, 95,661, 95,620]`) |
| `c2d_p25` | `CodeSpec(1, 2, 8)` applied to `g = 2` rounds | overflowed the `3,776`-bit `STREAM_BYTES` at `3,945` bits (`P(nu=0) = 1/4` gave only `1.0` hit per `[0, 4)` scan and `31.6%` `+8`-bit escapes), causing `196,904 B` fallbacks; rejected in favour of the `window(2)==8`-matched `CodeSpec(2, 3, 8)` |
| `c2d_p26` | `CodeSpec(2, 3, 8)` + 2-seed `L2` split, 4-seed `L0` | `global_max = 95,792 B` (`[95,792, 95,653, 95,717]`, mean `~95,333 B`, `0` fallbacks) |
| `c2d_p27` | `[21M, 15M]` 2-seed `L1` split | `L1` Seed-0 cap at `21M` + `4.2M` `Ood(2)` overhead hurt drought steps (`> 95,800 B`); rejected |
| `c2d_p28` | `CodeSpec(2, 2, 8)` ablation | `Stream 1 = 95,567 B`, `min = 94,714 B`, but the front was `+35..55 B` larger than `(2, 3, 8)` and 1 4-seed drought hit `95,952 B`; rejected |
| `c2d_p29` | restored `(2, 3, 8)` + 5th emergency `L0` seed, loose `accept_cap = 23,495` | eliminated all `95,800+` spikes -> `global_max = 95,705 B` (`[95,705, 95,675, 95,575]`, `46/48 <= 95,591 B`) |
| `c2d_p30` | added `point_groups` `PG_BEAM=16`, `unpacked`/`r3typed` beams, but `Attempt 4` fired at `best_L0 > 23,520 B` leaving `31M` for a 3-way split `L2` | `S1 max = 95,414 B` (mean `95,289.7 B`), `S2 max = 95,574 B` (mean `95,273.4 B`), `S0 max = 95,810 B` from `31M` `L1+L2` starvation |
| `c2d_p31` | removed the 3-way `alt_l2` split, `[46M,40M,34M,16M]` `L0` at `172M`, `PI_TARGET = 95,140` | `47 / 48 <= 95,551 B` (`S1 = 95,528 B`, `S2 = 95,551 B`), 1 `95,785 B` step (`13.6M` Attempt 3) and `45.06 s` `Timed` |

The `c2d_p31 -> c2d_p32` transition replaced the 4-seed `[46M, 40M, 34M, 16M]` (`172M`, `EVERY_PI_TARGET = 95,140`) schedule with the 2-seed `104M` primary + `22M` drought-only (`best_L0 > 23,570 B`) `L0` allocator under `EVERY_HARD_CAP_M = 166` and `EVERY_PI_TARGET = 95,240`, eliminating `Ood(1)` retry waste on `> 98%` of steps while guaranteeing `>= 39.5M` (`>= 14.0M` `L1` + `>= 25.0M` single-seed `L2`) on drought steps.

### 7.1 Reproducible Build & Verification Commands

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

# 4. Certified badge verification (16 signed proofs + tamper canaries)
./cert_work/tree/badge/.lake/build/bin/verify --serve < badge_requests.txt
```

---

## 8. Modified Files & Exact SHA-256 Digests

`6` modified files under `submissions/every/` versus `9998d58f`; `863 / 864` Lean modules unchanged.

- `submissions/every/lean/SmallCapsLayoutH.lean`
  (`sha256: 34578e93eb3728db5a6729e45f0b2e915f1bcba4dc2bb72e54a49c44c9197a02`)
- `submissions/every/wire/layout.inc`
  (`sha256: 87faf5e5e231da66a3b0ea9d5b3bcdaa0884bd3b5e3ae6a6ae0986a9561ef6af`)
- `submissions/every/prover/prover-v4.s` (`26,330,226 B`,
  `sha256: de831e60a72a5729d48fde6e6b4e90ea9588c64dc07abe8b9eaba1d144aaecad`)
- `submissions/every/prover/prover-v4p.s` (`24,636,250 B`,
  `sha256: 16072a166b7a3eb872d205e4580cda18b2129118bbd148c4f9242b997d807b9d`)
- `submissions/every/prover/prover-v2.s` (`30,293,774 B`,
  `sha256: 79d7d4470af1c01dbbb3ad6235075832ff8b86a1287498821436ac76c2115423`)
- `submissions/every/NOTES.md`

Unchanged from `9998d58f`: `863 / 864` Lean modules, `submissions/every/prover/dispatch.s` (`7,347 B`,
`sha256: a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8`),
`submissions/every/prover/qblob.s` (`26,333,203 B`,
`sha256: 03214585ab8c9f9d42b8910509c20ce2fd0b76693ec576bde266e2ca5a6b3df5`),
`submissions/every/wire/front.c`, and `submissions/every/claim.json`.

---

## 9. Limitations & Next Steps

The `95,743 B` step in Run B Stream 1 (`1 / 112` steps above `95,672 B`) reflects residual `24`-bit `L0` + `21`-bit `L1` joint right-tail variance under random oracle keys `svc.key()`; it is reported in full rather than discarded. Local `evaluate.py cert` (`Lean 4.36.0` `comparator` + `gate` + `badge`) and `Timed + Secure` (`svc.replay()`) runs were executed on an 8-core AMD Zen-4 Linux host (`CPUs 2-9`, sharing the host with `rf-oracle`), whereas official two-host EPYC 9R14 (`recursion-amd-zen4-r7a`) scoring runs remotely on Yukon. Next directions include porting continuous 1-bit `mchgBitWidth` Merkle sibling truncation from `final-proof-size` into the `P17H` 65-opening `SmallCapsH` multiproof format (`~1,800..2,400 B` further deterministic reduction per step without modifying the `2,876,430`-gate `qblob.s` circuit).
