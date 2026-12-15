# PRD for the second compact EV544 study

## Objective

Beat the live final-track record by at least 1% with a signed 16-step workload and a final proof below 73,224 bytes. Use PR 449 as the control. Its source tree is 5e2a3929077c4c52786e3d6b593cda3ba249ec14. The 952 Lean files, claim and circuit remain unchanged. The current best public score at the time of PR 449 was 361,914.28 s·B. Compare to the current accepted standing again at each submission.

## Decisions from the independent reviews

- Keep the previous validated packages available. Reclaim space in the dedicated build directory by removing inactive Cargo caches. Preserve large inactive binaries and assembly as compressed files with a digest index. Keep the active release and harness intact.
- Test five new prover settings against the same binary in balanced runs. Require exact signed-file identity for each child and node. Use both ordinary and terminal workloads and check the two order groups. A candidate that improves consistently gets fresh paired tests. These local results on AVX2 only screen candidates.
- Examine the cost of reconstructing the eleven omitted odd layers in the AVX-512 path. Compare to full storage and test a one-pass reconstruction only after independent instruction checks. Ensure both unaligned scratch and aligned trace addresses work. AVX-512 timing requires the official workflow.

## Progress and stopping rule

- [x] Verify cleanup and the active manifest.
- [x] Measure dense NTT, eight-wide folding, quadratic chi reduction, typed matrix tiling and separated WHIR folds.
- [x] Check the independent reconstruction model including retained traces, offsets and iota.
- [x] Pull the latest competition changes after each experiment. Count five consecutive distinct failed improvements since the last demonstrated gain. Repeat promising results on held-out data before selecting a default.
- [x] Capture the PR 449 result and select the reconstructed build for submission. The official results are tracked separately with the release artifacts.

## Reproduction

Use x86-64 Linux, Python 3.11 or newer, Rust, Lean 4.36.0, bubblewrap and systemd user scopes. From the benchmark root, setup is `yukon setup --track final-proof-size`. Build all three assembly targets as in the compact entry README. Check both the emitted instructions and all signed outputs, then run the unchanged season under the paired workflow. The final score is the official total proving time multiplied by final proof bytes.

## Packed tree candidate

The previous implementation used two passes over each derived trace. Reconstruct the whole 512-instance block in one sweep. The retained trace of the previous round supplies chi and iota. Carry the five theta parities across z. Use the final parities to correct the 25 initial positions. A single spare word in the task buffer allows a 64-byte aligned slice without changing the allocation layout. In the deferred data-tree pass, the last state after chi is unused because the root has already been computed. Write the exact 24th pre-chi trace using the final rho and pi permutation. The data-tree digest routine still computes all 24 rounds.

The first check used 1,600 symbolic input positions and 64 iota bits. A second test decoded the x86-64 ELF instruction bytes. Both tests compare against the Keccak equations. The full three-pass model covers up to 16,896 reconstructions. At that count the new routine removes 101,210,112 dynamic instructions and 4,444,323,840 bytes of vector operands per tree. The round-24 specialization saves a further 3,065,344 instructions. These are static model counts. Runtime, cache misses and actual DRAM traffic must be measured separately. No new assumption enters Lean.

## Trial outcomes

We used a Ryzen 9 5950X with eight workers, AVX2, bubblewrap and fixed CPU placement. The paired screen used six seeds and a balanced sequence for each of two workloads. Each option appeared once in each position. The timing proxy adds the first leaf, 14 copies of an ordinary recursive step, the fresh leaf at the last step and the pure final fold. There are six independent seed comparisons, even when a step contributes 14 times. Positive numbers favor the candidate.

| Single change vs PR 449 | Median saving | Paired wins |
|---|---:|---:|
| Dense NTT | −0.988% | 2/6 |
| Eight-way folding | −1.714% | 2/6 |
| Darboux chi | +1.176% | 4/6 |
| 64K typed tile | −2.643% | 2/6 |
| Separate WHIR lanes | −0.282% | 3/6 |

Darboux's apparent gain depended on execution order. On eight new seeds it lost 0.561% and won three pairs. All 260 recorded signed digests across the screen and retest matched within each comparison. Keep all five settings at their defaults.

The AVX-512 reconstruction and finish are independent of the settings above. The 8,355-byte rebuild kernel matched all 104 test cases. The 3,568-byte finish matched all 1,600 positions. Together the new checks rejected 18 negative controls. Static caller checks covered packed and full storage across 512 blocks, including 45,056 block, odd-round and scratch alignment combinations. The model assumes successful allocation and non-overlapping live buffers. The development CPU does not execute AVX-512. The unchanged Lean protocol and inherited unsafe native allocation code have different assurance levels.

## Other submissions considered

PR 446 shares the compact certificate family. Its extra opening search has a small modeled effect on byte count and increases the expected query search. PR 453 reduces the proof bound further at a high reported search cost. PR 456 in the maximum-size track reported a faster tree pass from caching the end of the table and reversing the dependent folds. Test this scheduling idea on a separate AVX2 binary, checking signed-file equality throughout. Check both orders and the timings of the tree itself. A promising setting must still beat the unmodified control on fresh seeds before replacing the default.

I tested the cache policy from [PR 456](https://github.com/Layr-Labs/recursion.fast/pull/456) in a separate experimental build. Five variants cache the last 64, 96, 128, 160 or 192 of 256 table tasks and reverse the dependent folds. Each was compared with the original forward order on six new seeds. All 180 signed-file digests agreed within their groups. The estimated stream time increased by a median of 1.191%, 0.960%, 0.960%, 2.792% and 2.913%, respectively. The median tree time across three distinct tree workloads also rose in both orders at each setting. These are AVX2 measurements on this implementation. I stopped the search after those five consecutive unsuccessful variants. None of the cache experiment is part of the submitted entry.

## Release checks

The portable and AVX2 builds passed 12 known-answer tests each. Both matched the signed seed-1 files from PR 449 for the two children and the 62,365-byte terminal proof. The checkers rejected all 41 malformed cases on each of the diagnostic and development season proofs. The rebuilt entry agrees with all 1,204 file hashes from the Linux test manifest. The 952 Lean files, claim, fs6 and Q remain identical to PR 436. The development run reused the successful Lean 4.36.0 gate and badge after matching the source and verifier hashes. The protocol proof uses only propext, Classical.choice and Quot.sound.

The development harness accepted all 16 steps and all 4,194,288 Keccak outputs with an identical secure replay. Its oracle counted 32 signatures, 32 replays, zero mismatches and zero refusals. The largest signed output had 703,503 bytes. Step 16 used 294,949 bytes with a 62,449-byte proof. The final median verification time was 47.385 ms, and the largest of the 16 medians was 47.385 ms. The local timed prover used 21.917438 seconds. Only the official run measures the AVX-512 path on the target CPU.

Yukon scored PR 449 at 365,393.43 s·B with 5.880070 s and 62,141 bytes. At 2026-12-15 21:40:09 UTC, the best accepted final-track score was 361,044.22 s·B from [PR 446](https://github.com/Layr-Labs/recursion.fast/pull/446#issuecomment-7749712404). The 1% goal requires 357,433.78 s·B or less. At 62,115 bytes this permits 5.754387 s. Actual proof size varies with the fresh stream.
