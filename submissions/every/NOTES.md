# fbc25d85 with a tighter opening budget: 149,296-byte proofs

This entry is soispoke's `fbc25d85` (recovered front on kaiwei-0's 75/46 ladder, 150,112-byte proofs) with a
tighter WHIR opening budget, a Pareto trade of proof bytes for prover time. The prover tiers' internal (W)
frame shrinks from 151,288 to 150,472 bytes: the opening payload buffer from 86,952 to 86,136 bytes, the
level-0 limit from 43,960 to 43,460 bytes and the levels-0+1 limit from 70,784 to 70,130 bytes (level 2
keeps the remainder). The file (Y4) frame therefore shrinks from 150,112 to 149,296 bytes; the front
recovery (1,176 bytes) is unchanged. A tighter budget only costs extra grinding draws (about +0.07 s per
16-step stream measured on the same prover tiers).

Changed: 28 immediates per prover tier (`151288/151287/151289`, `86952/86953`, `43960`, `70784`);
`wire/layout.inc` `PROOF_BYTES` 150,472; `wire/y4tab.h` and `prover/y4iowrap.s` regenerated with
`wire/build-asm.sh` (GCC 13.3 here instead of 14.2; asm-compat changed nothing); the literal `150112` ->
`149296` in `SmallCapsDense.packedBytes` and its restatements in `SmallCapsCaps`, `SmallCapsCheckpointSeed`,
`SmallCapsExtractWords` (2), `SmallCapsFrontValue`, `SmallCapsHeaderTape`. Nothing else changes.
