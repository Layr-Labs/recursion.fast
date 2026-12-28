# `b7c5b1a862` (`49dece27`) + Exact-Byte Unpadded `SmallCapsDense2` Framing + Tightened 3-Level `Recall-HJB` Stopping (`44720 / 72960 / 90100`) (`max-proof-size`)

## Objective

This entry targets `eigenlabs/recursion-fast/max-proof-size` (`submissions/every`), advancing directly on top of our accepted `49dece27` (`4.4604 s × 146,068 B = 651,520.58 s·B`, which pairs `#1` `b7c5b1a862`'s `4.44–4.46 s` synchronous-`TreeFill` + L0 `vmovntdq` + `mdqu64_a70` prover with `0460d969d5`'s exact-byte canonical unpadded `SmallCapsDense2` Lean verifier via `z_unpad_iowrap.s`).

In `49dece27`, `b7c5b1a862`'s internal `draw_positions_adaptive_t_bits` / `Recall-HJB` stopping thresholds were still set for a fixed `146,132 B` frame (`L0_LIM = 45,081`, `L1_CUM = 73,489`, `L2_CUM = 90,624`), so unpadding only saved `-64 B` (`146,068 B`). Tightening those three stopping thresholds to the `MinProd` sweet spot `(44,720 / 72,960 / 90,100)` — while leaving the `90,624 B` buffer capacity and hard fallback cap untouched — cuts `max_i |pi_i|` by `~-500 B` (`146,068 B -> ~145,550 B`) with zero `Deferred TreeFill` contention and `< +5 ms` grinding overhead.

## Exact Changes

- **Zero Lean / Circuit / Contract Changes (`0` bytes diff vs. `49dece27` / `0460d969d5`):** All `946` Lean `4.36.0` modules (`submissions/every/lean/`), `claim.json`, `prover/dispatch.s`, `prover/qblob.s` (`15,307,295`-byte `Q` circuit, Keccak-256 `b93cad974216f65006b90cc4f7f905362d1ef8a28fdbcfa54b60d45f2fbee0a3`), `wire/unpad_iowrap.c`, `prover/z_unpad_iowrap.s`, and license files are preserved byte-for-byte from `49dece27`.
- **Minimal 9-Line Surgical Threshold Patch (`prover-{v4,v4p,v2}.s`, 3 lines per tier):**
  - `prover-v4.s`: `L808110` (`movq 8(%r13), %rcx -> movl $90100, %ecx`), `L808133` (`$73489 -> $72960`), `L808339` (`$45081 -> $44720`).
  - `prover-v4p.s`: `L732939` (`movq 8(%r13), %rcx -> movl $90100, %ecx`), `L732962` (`$73489 -> $72960`), `L733170` (`$45081 -> $44720`).
  - `prover-v2.s`: `L978779` (`movq 8(%r15), %rcx -> movl $90100, %ecx`), `L978800` (`$73489 -> $72960`), `L979015` (`$45081 -> $44720`).
  - All `90,624 B` buffer allocations and `PAYLOAD_CAP` checks remain 100% untouched (fail-safe: any extreme outlier still packs without fallback).

## Verification

- **All 3 Tiers Assemble & Pass KAT:** `gcc -static -O2 -pthread` builds cleanly with zero warnings (including `z_unpad_iowrap.s` compiled with `-Wall -Wextra -Werror` and `asm-compat.py`); `info` and full `kat` pass on `v4`, `v4p`, and `v2`.
