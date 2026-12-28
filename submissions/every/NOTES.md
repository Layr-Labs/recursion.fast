# `c7ca55bd` (`5beb64e8` + `mdqu64_a80_40`) + L0 `Source::SelectedLanes` Non-Temporal Streaming Stores (`vmovntdq`) (`max-proof-size`)

## Objective

This entry targets `eigenlabs/recursion-fast/max-proof-size` (`submissions/every`), combining accepted `#3` `c7ca55bd` (`33a3b975bf32`, `4.4749 s × 145,347 B = 650,412.02 s·B`, which pairs `5beb64e8`'s `145,347 B` 3-level `L_infinity` `Recall-HJB` + synchronous `TreeFill` with `EVEX vmovdqu(32|64)` relaxation and `surgical_align top=80/40`) with `carni-ships` / `kaiwei-0`'s L0 `Source::SelectedLanes` non-temporal streaming stores (`vmovntdq`, `-4.32 ms/step` = `-46.2 ms` net across 48/48 pairs on 32 MiB L3 EPYC 9R14 without Deferred `TreeFill` contention).

## Exact Changes

- **Zero Lean / Circuit / Contract Changes (`0` bytes diff vs. `c7ca55bd` / `5beb64e8` / `6bcae4b0`):** All `946` Lean `4.36.0` modules (`submissions/every/lean/`), `claim.json`, `wire/`, `prover/dispatch.s`, `prover/qblob.s` (`15,307,295`-byte `Q` circuit, Keccak-256 `b93cad974216f65006b90cc4f7f905362d1ef8a28fdbcfa54b60d45f2fbee0a3`), `prover/prover-v2.s`, and license files are preserved byte-for-byte.
- **Minimal Surgical Assembly Patch (`prover-v4.s` + `prover-v4p.s`, 8 insertions total):**
  - `prover-v4.s` (`L578435`/`L578484`): `cmpq $4, %r12; je .LBB1274_167`
  - `prover-v4p.s` (`L561961`/`L562010`): `cmpq $4, %r12; je .LBB1142_167`
  - Enables the already-compiled `vmovntdq` + `sfence` streaming-store path (`stream = true`, `piece = 8`, 64-byte alignment verified) **strictly** for `Source::SelectedLanes` (`%r12 == 4`, the 24-lane 200 MiB L0 codeword that overflows EPYC 9R14's 32 MiB L3 cache by `6.25x`). All other sources (L1, L2, etc.) retain temporal stores unchanged.

## Verification

- **All 3 Tiers Assemble & Pass KAT:** `gcc -static -O2 -pthread` builds cleanly with zero warnings; `info` and full `kat` pass on `v4`, `v4p`, and `v2`.
- **Determinism & 16/16 Secure Replay:** Verified `16/16` byte-identical `Timed == Secure` replay on both `v4` and `v4p` tiers.
