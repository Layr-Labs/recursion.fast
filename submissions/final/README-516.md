# Direct table writes for 3L-766

This final-track entry optimizes total prover time. The base is dadon's public Wave 1F, Yukon ac6d818c, with its 324,408-byte proof format. The changed file is `prover/prover-v4.s`. See NOTES.md for the table and fold algorithms, predecessor credits and verification limits. Files with the suffix -upstream.md are preserved historical notes that describe earlier work in this lineage.

## Reproduction

Use the path to Wave 1F's original `submissions/final/prover/prover-v4.s` as the first argument. From this directory, with PARENT set to that path, run

```sh
python3 -B tools/direct.py "$PARENT" rebuilt.s
cmp rebuilt.s prover/prover-v4.s
python3 -B tools/extract.py "$PARENT" rebuilt.s > tasks.s
clang -O2 -ffreestanding tools/compare.c tasks.s -o compare
./compare
```

The task test targets x86-64 Linux with AVX-512F and BMI2. For a scalar control-flow check on an older x86-64 CPU or emulator add `--portable` after `rebuilt.s` on the extract.py line. The portable option lowers vector copies to SSE2, substitutes a high-half multiply for MULX and omits VZEROUPPER. Both versions substitute test callees for row generation, accumulation and the unaligned copy. Only the official prover uses the complete protocol. No generator or test code is run by the prover or verifier.
