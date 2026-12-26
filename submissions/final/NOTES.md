# Sub-39 KB Recursive Verification · 1-Bit Granular Mean-Charging Merkle Bit-Packing + Separable Bellman DP Stopping + 9-Coefficient Vandermonde Recovery (`16/12/9`)

This entry builds on `7624574e-550d-46a6-937a-d02ec91a1e36` (`19,472 B` fixed front via 9-coefficient Vandermonde terminal polynomial recovery under the `q = (16, 12, 9)` opening schedule on domains `n = (13,631,488, 4,980,736, 3,407,872)`), `8be9866f-83f6-4930-b587-eef72eca807e` / `e2a865ba-eb8f-4f57-a530-bf8c730b6e78` (`vmovdqu` recursive AVX-512 prover tier), and `cc9ae0a8-6280-4789-8667-95c122957c75` (Mean-Charging packed BEEP soundness bank and `Service::ConnPool` parallel PoW scanner).

## Summary of Changes

1. **1-Bit Granular Certified Sibling Widths & Contiguous LSB-First Bit-Packing (`BipartiteMerkle`, `BipartiteIndex`, `CompactBOpen2L`, `PackedIndexKeys`, `PackedBundle0301/0303/0304/0318/0323/0339/0346/0352/0359`)**:
   - Replaces byte-quantized `29/30/31/32 B` (`232/240/248/256`-bit) Merkle sibling labels with exact 1-bit certified widths `b(t, r) in {229..244, 248, 256}` under `(bankUnits, retroUnits) = (1583, 312)` (`1583 + 312 = 1895` reserve units, `total_error <= 2^-128` at `2^120` random-oracle query cap).
   - Packs all deduplicated authentication siblings of each layer into a contiguous LSB-first bitstream of `ceil((sum b_i) / 8)` bytes with canonical zero-tail verification, saving `~190.4 B` deterministically across `~655` siblings.
2. **3-Layer Separable 1-Bit Bellman DP Ticket Selector (`prover/c4_selector.s`, `prover/unified-accelerated.s`)**:
   - Evaluates exact 1-bit subtree-deduplicated path bit sums over `524,288`-nonce fine windows (`<= 128` windows = `67,108,864` nonces/layer) across 12 worker threads borrowing `Service::ConnPool` descriptors (`IoPool = 12 + ConnPool = 12 = 24 <= 32`) with `(32768, 8 MiB)` batch framing, stopping via backward-induction Bellman thresholds `dp_thresh[3][128]`.
3. **Sparse-Wire Bit-Budget Rebalancing (`PackedExtChainSlots.lean`, `prover/unified-accelerated.s`)**:
   - Swaps the `11`-bit and `17`-bit widths between `seed .middle` (`price = 1,666`, mean `1,800.5` tries -> `17` bits = `72.8x` mean headroom) and `L0` post-open challenge (`price = 25`, mean `27` tries -> `11` bits = `75.8x` mean headroom), keeping the `384`-bit `sparseDisk` size and all offsets `>= 61,106` invariant while eliminating the `32.1%` `seed .middle >= 2,048` overflow.

## Local 3-Seed Results (`N = 131,072`, `m = 16`, 8-Core Non-SMT Timed + Secure Replay)

- **Seed 0**: `|\pi_{16}| = 38,921 B` (`38.01 KiB`, paths `[8506, 6134, 4809]`), `TIMED = 27.439 s`, `16/16` `Timed == Secure` byte-identical, `16/16` `badge/verify` `accept` (`41.85–42.40 ms` step 16) + `5/5` tamper `reject`.
- **Seed 1**: `|\pi_{16}| = 38,913 B` (`38.00 KiB`, paths `[8592, 6225, 4624]`), `TIMED = 27.555 s`, `16/16` `Timed == Secure` byte-identical.
- **Seed 2**: `|\pi_{16}| = 38,753 B` (`37.84 KiB`, paths `[8644, 6075, 4562]`), `TIMED = 27.857 s`, `16/16` `Timed == Secure` byte-identical.
- **3-Seed Median**: **`38,913 B` (`38.00 KiB`)**, **3-Seed Mean**: **`38,862.3 B` (`37.95 KiB`)**, **Mean Timed Wall-Clock**: **`27.617 s`**.
