# 95,904 B (`93.66 KiB`) Uniform Recursive Verification · Asymmetric-Grind Conditional-Rescue Joint `L_infinity` Multiproof Stopping on `P17H` `SmallCapsH`

This entry builds directly on `01a36606-eeae-431d-8259-acdd3779eb3d` (`96,312 B` `P17H` unpacked `D = 24, S = 1` + `H(0)` axis-split Keccak GKR + `WHIR 7-11-15` + `Mask26` + `L2Recover(261)` + `39,896 B` `SmallCapsH` front), `5beb64e8-617c-465a-a0e4-aaf599695980` (joint 3-level `L_infinity` Recall-Window stopping), and `6bcae4b0-217e-47fa-b84d-43cce8473632` (Stage-2A AVX-512/ZMM witness/GKR/Merkle kernels and wide-connection `Service` batching).

## Summary of Changes

1. **Certified Fixed Proof Cap Lowered by `-408 B` (`96,312 -> 95,904 B`, `56,416 -> 56,008 B` Multiproof Cap)**:
   - Updated `lean/{SmallCapsLayoutH,SmallCapsFrontH,SmallCapsIrOkH,SmallCapsCertPfH}.lean` and `wire/layout.inc` (`short = 39,896 B` unchanged, `packed = 95,904 B`, `packed - short = 56,008 B`), certified end-to-end by the Lean 4.36.0 default kernel (`comparator`, `axiomaudit`, `gate`).
2. **3-Stage Conditional-Rescue Joint `L_infinity` Recall-Window Selector (`prover-{v2,v4p,v4}.s`)**:
   - Exploits the `1 : 8 : 32` PoW ticket-density asymmetry across WHIR `7-11-15` (`g_query = [24, 21, 19]` -> `16.78M`, `2.10M`, `0.52M` hashes/ticket):
     - **Level 0 (`g = 24`)**: `23,080..23,340 B` early-exit ramp over `52M` hashes + conditional extension to `88M` hashes (`<= 23,450 B`) only on upper-tail / zero-hit draws.
     - **Level 1 (`g = 21`)**: State-conditioned threshold `g1_hi = clamp(56,008 - B0 - 15,760, 16,460, 16,680)` (`30M -> 52M` hashes when `B0 > 23,380 B`), preserving a `15,760 B` reserve floor for Level 2.
     - **Level 2 (`g = 19`)**: Immediate exit on `hard_cap = 56,008 - (B0 + B1)` (`< 3M` hashes on `~95%` of steps), with up to `68M` rescue hashes (`~130` hits, median min `15,599 B`) when needed.
3. **Stage-2A Prover Kernels & Service Framing (`prover-{v2,v4p,v4}.s`)**:
   - Cache-resident ZMM `sums_other` typed witness folding, 8-wide `F128x8` GKR round fold, 4-packet AVX-512 Merkle hashing, vectorized multi-hit `oracle::batch_rows`, and 8,192-nonce wide-connection `Service` batching (`Timed == Secure` byte-identical across all 48 steps across 3 streams).
