# Every-Step SmallCapsH (`rate0 = 7`, 79 Openings) with `L2Recover`-Calibrated Lagrangian Opening Search (`119,168 B`)

This `submissions/every` entry builds directly on accepted submission `31a04787-f520-4a36-99b8-e712c725f0f1` (commit `7130617dd63aaf59d3a2bd99577ce7a7c9cdba32`, `120,960 B`) and extends our accepted `aaca83a7-6797-47ea-9004-b22c0e3459a7` (`119,936 B`) Lagrangian multi-level WHIR opening optimization with exact `L2Recover` (`240 B/row`) modeling, setting `packed = 119,168 B` (`payloadCap = 58,528 B`, `-1,792 B (-1.750 KiB) vs `31a04787` / -448 B vs `3c2fa35d``) on every recursive step `1 .. 16`.

## Exact Changes Relative to `31a04787` (`120,960 B` -> `119,168 B`)

- **Unchanged:** `claim.json`, `prover/dispatch.s`, `prover/qblob.s`, `NOTICE`, licenses, `wire/`, and `861 / 865` Lean 4.36.0 modules (`H(0)` circuit, `rate0 = 7` WHIR schedule `Rs = [7, 9, 12]`, `hts = [24, 22, 21]`, `logCaps = [5, 4, 3]`, `ws = [32, 26, 21]`, 252-bit Merkle labels, `L2Recover` `240 B/row`, and `60,640 B` `SmallCapsH` front with `464 B` coded-nonce stream).
- **Opening budget & thresholds:** `L0_lim = 24,376 B`, `L1_cum = 43,768 B`, `payloadCap = 58,528 B`, `max_tries = [1024, 2048, 12288]`, `packed = 60,640 + 58,528 = 119,168 B` (fallback tape unchanged at `213,720 B`).
- **Modified files (7 total):** 4 Lean modules (`SmallCapsLayoutH.lean`, `SmallCapsCertPfH.lean`, `SmallCapsFrontH.lean`, `SmallCapsIrOkH.lean`, 13 numeric literal updates only) and 3 prover assembly tiers (`prover/prover-v2.s`, `prover/prover-v4p.s`, `prover/prover-v4.s`).

## Rebuilding the Static Prover Binary

```sh
gcc -static -O2 -pthread \
  prover/dispatch.s prover/prover-v2.s prover/prover-v4p.s prover/prover-v4.s prover/qblob.s \
  -lm -o prover
./prover kat
```
