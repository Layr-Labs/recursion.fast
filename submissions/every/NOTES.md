# Every-Step SmallCapsH (`rate0 = 7`, 79 Openings) with Lagrangian-Optimal Multi-Level Opening Search (`119,936 B`)

This `submissions/every` entry builds directly on accepted submission `31a04787-f520-4a36-99b8-e712c725f0f1` (commit `7130617dd63aaf59d3a2bd99577ce7a7c9cdba32`, `120,960 B` packed proof on every step `1 .. 16`) and reduces the packed proof size by **`1,024 B` (`1.00 KiB`)** down to **`119,936 B` (`117.125 KiB`)** on all 16 recursive steps.

## Changes Relative to `31a04787` (`120,960 B` -> `119,936 B`)

- **Unchanged:** `claim.json` (`error = 2^-128`, `completeness_error = 0`, `qV = 16,384`, `fuel_base = 2^48`, `fuel_per_word = 8,192`), `prover/dispatch.s`, `prover/qblob.s`, `NOTICE`, all licenses, `wire/`, and `861 / 865` Lean 4.36 modules (including the entire `H(0)` verification circuit, `rate0 = 7` Additive-NTT WHIR schedule `Rs = [7, 9, 12]`, `hts = [24, 22, 21]`, `logCaps = [5, 4, 3]`, `ws = [32, 26, 21]`, 252-bit truncated Merkle labels, and the `60,640 B` escape-coded `SmallCapsH` front with `464 B` coded-nonce stream).
- **Opening payload cap tightened (`60,320 B` -> `59,296 B`, `-1,024 B`):**
  - `packed := 60,640 + 59,296 = 119,936 B` (fallback tape unchanged at `213,720 B`).
  - Rebalanced multi-level opening thresholds via marginal hash-cost Lagrange optimization across `queryGrind = [19, 18, 16]` (`524,288 / 262,144 / 65,536` hashes/try):
    - `L0_lim`: `24,780 B` -> `24,508 B`
    - `L1_cum`: `44,720 B` -> `44,032 B`
    - `payloadCap`: `60,320 B` -> `59,296 B`
  - Elevated multi-try search ceilings `max_tries`: `[16, 16, 64]` -> `[256, 384, 1536]` (`0 / 50,000` simulated 16-step stream fallbacks; well below the 32-bit escape ceiling of `codedRunsH` `[8208, 16400, 65552]`).
- **Exact files modified (7 total):**
  - Lean (4 files, 13 numeric literal updates only): `lean/SmallCapsLayoutH.lean`, `lean/SmallCapsCertPfH.lean`, `lean/SmallCapsFrontH.lean`, `lean/SmallCapsIrOkH.lean`.
  - Assembly (3 files, exact immediate updates in `pack_front` and the opening-search loop): `prover/prover-v2.s`, `prover/prover-v4p.s`, `prover/prover-v4.s`.

## Rebuilding the Static Prover Binary

```sh
gcc -static -O2 -pthread \
  prover/dispatch.s prover/prover-v2.s prover/prover-v4p.s prover/prover-v4.s prover/qblob.s \
  -lm -o prover
./prover kat
```
