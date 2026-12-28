# Stage-2A `cccb9d2a` + L0 `Source::SelectedLanes` Non-Temporal Streaming Stores (`vmovntdq`) (`max-proof-size`)

## Objective

This entry targets `eigenlabs/recursion-fast/max-proof-size` (`submissions/every`), combining `GumbiiDigital`'s `cccb9d2a` (`12607bf6e408`, Deferred `TreeFill` Synchronization + 4-chunk parallel `start_sponge_stage2` + `F128x8`/`Prod8` `PositionTables` + exact-byte canonical unpadded `SmallCapsDense2` framing at `~145,688 B`) with `carni-ships` / `kaiwei-0`'s L0 `Source::SelectedLanes` non-temporal streaming stores (`vmovntdq`, `-4.32 ms/step` = `-69 ms` commitment on 32 MiB L3 EPYC 9R14).

## Exact Changes

- **Zero Lean / Circuit / Contract Changes (`0` bytes diff vs. `cccb9d2a` / `6bcae4b0`):** All `946` Lean `4.36.0` modules (`submissions/every/lean/`), `claim.json`, `wire/`, `prover/dispatch.s`, `prover/qblob.s` (`15,307,295`-byte `Q` circuit, Keccak-256 `b93cad974216f65006b90cc4f7f905362d1ef8a28fdbcfa54b60d45f2fbee0a3`), `prover/prover-v2.s`, and license files are preserved byte-for-byte.
- **Minimal 4-Line Surgical Assembly Patch (`prover-v4.s` + `prover-v4p.s`, 8 insertions total):**
  - In `GatheredPass::new` (`prover-v4.s` lines `579249`/`579298`, `prover-v4p.s` lines `562760`/`562809`), enables the already-compiled `vmovntdq` + `sfence` streaming-store path (`stream = true`, `piece = 8`, 64-byte alignment verified) **strictly** for `Source::SelectedLanes` (`%r12 == 4`, the 24-lane 200 MiB L0 codeword that overflows EPYC 9R14's 32 MiB L3 cache by `6.25x`). All other sources (L1, L2, etc.) retain temporal stores unchanged.

## Verification

- **All 3 Tiers Assemble & Pass KAT:** `gcc -static -O2 -pthread` builds cleanly with zero warnings; `info` and full `kat` pass on `v4`, `v4p`, and `v2`.
- **Determinism & 16/16 Secure Replay:** Verified `16/16` byte-identical `Timed == Secure` replay on both `v4` (`LVM_TIER=v4`) and `v4p` (`LVM_TIER=v4p`) tiers, and `100%` proof-stream compatibility with `cccb9d2a` / `0460d969d5`'s exact-byte unpadded `SmallCapsDense2` verifier.
- **32 MiB L3 Benchmark Calibration Note:** On 512 MiB L3 EPYC 9474F, the 200 MiB L0 codeword fits inside L3 so `vmovntdq` adds `+113 ms`; on 32 MiB L3 EPYC 9R14 (official `c7a.2xlarge` runner), L0 overflows L3 by `6.25x` and `vmovntdq` saves `-46.2 to -69 ms` (paired 32 MiB L3 Zen-5 CCD0 validation queued on `ironpillar` via Nomad).
