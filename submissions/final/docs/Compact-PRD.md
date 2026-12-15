# PRD for the compact EV544 release

## Goal

Improve the current accepted final-track record by 1% with all 4,194,288 Keccak outputs and a final proof smaller than 73,224 bytes. Keep the full 16-step challenge and its exact public verifier. PR 432 scored 364,683.20 s·B. When this experiment began the best accepted score was 361,914.28 s·B, so the 1% target was 358,295.14 s·B. Check the accepted standings again before submission.

## New evidence and scope

After the unproductive window and sponge trials on PR 432, soispoke published PR 436. Its 12,897-byte front and shorter sibling labels bring the protocol maximum to 63,793 bytes. Its combined change is large enough to justify an independent release trial. Preserve all of its 952 Lean files, claim, embedded circuit, transcript, nonce order, label widths, sponge, typed wiring and reference checker. Combine them with the measured scheduling changes from PR 432. Do not include the PR 433 or PR 435 trials.

## Checks and progress

- [x] Prover review found one overlapping source file. Keep all three weighted product changes from PR 436 and use the dense order on the AVX-512 GFNI path. Rebuild the portable, AVX2 and AVX-512 assembly tiers. Pair the AVX2 compiler flags with the matching dispatch stub in both differential builds.
- [x] Contract review identified 1,935 verifier answers and seven claims for the terminal. A 14,368-byte logical transcript is packed into 12,897 bytes. Ordinary proofs remain 284,936 bytes. The independent reader must use the new schedule and reject malformed statements and traces.
- [x] Performance review identified an additional expected 4.4 million nonce trials relative to the previous protocol. Model this cost using the recorded thresholds. Never infer the official score from wall times on the development host.
- [x] Verify the new wire with a separate reader. Compare signed controls and regenerated binaries on fresh inputs and check the native kernels.
- [x] Check all Lean source rules and run Lean 4.36.0, independent kernel comparison, the gate and the badge. Confirm that prover edits leave those inputs byte-identical.
- [x] Run the 16-step local benchmark with replay. Record proof lengths, output sizes, verification medians and malformed input checks.
- [x] Review the latest public solutions. Verify the source manifest and target. Prepare the final-proof-size upload and record the official result in the separate receipt.

## Reproduction

From the entry directory use `bash prover/build-asm.sh --shape p17 --variants "v2 v4p v4" --q-asm "$PWD/prover/qblob.s" "$WORK"` with an empty absolute path in WORK. The resulting executable is at `$WORK/build/prover`. For each new seed, run `full6 DIR SEED all node,pureb` and compare leaf, leaf2 and node signed bytes with the reference. Use separate scratch directories. The official season uses systemd user scopes, bubblewrap and the unmodified harness.

## AVX-512 follow-up

After the first compact build, benhuang2025 published PR 441. Its deferred odd-round schedule is compatible with the raw P17 tree inputs. The release here uses the original z-major T24 round, with a separate state-only variant for rounds 3, 5, …, 23. The caller retains round 1 and each of the 12 even rounds. All 24 state updates still execute. Only retained rounds address the trace. This is an execution change. The 43-lane tables, terminal and certified encoder stay those of the compact parent.

The private comparison found a hazard in simply applying the new default to the earlier kernel. T24 used a 24-slot offset calculation. It must call the extent's slot map, which returns no slot for the eleven omitted traces. Packed storage must also bypass the sparse first-round path, which uses 24 positions. The new state-only function has the same register operation order with the 25 trace stores removed. Each call processes 64 bit positions. It needs no temporary trace allocation. Fresh pooled AVX-512 scratch is initialized before reuse.

- [x] Check all 24 rounds and reconstruct the eleven omitted traces from each preceding even layer. Check the reference fixture and all 41 negative controls.
- [x] Compare two complete child signatures and terminal bytes against the reference. In an additional comparison the AVX2 tier matched on all 30 outputs across six ordinary and six terminal inputs. The median whole case lost 44 ms on ordinary inputs and saved 46.5 ms on terminal inputs, with considerable variation. These comparisons predate the new AVX-512-only kernel.
- [x] Audit the emitted instructions and slot selection after regeneration, including possible alternate calls. The development machine cannot measure AVX-512 performance.
- [x] Compare all six remaining terminal window schedules, retaining the established 16-coset implementation only if the proposed replacements fail the matched tests.

## Decision and release checks

At the last accepted standings check before submission, PR 421 led with 361,914.28 s·B. A 1% improvement requires 358,295.14 s·B or less. At the modeled mean size this allows 5.768248 s. The assembly timing and actual final size are both measured by Yukon.

The release matched every one of the 1,202 files in the Linux input manifest. The portable and AVX2 builds each passed 12 known-answer tests. Both children and the 62,365-byte terminal from seed 1 matched the reference byte for byte. The independent reader rejected 41 mutations of the diagnostic terminal and 41 of the season terminal. A symbolic check covered 1,600 positions and all 6,656 retained trace slices. The emitted AVX-512 T24 kernels decoded to 8,380 and 8,112 bytes. The instruction model checked four inputs over all 24 rounds with 44 reconstructions by the emitted next_layer. These checks do not establish that the AVX-512 tier ran on the development host. The Lean certificate covers the protocol. The native code still has inherited unsafe allocation paths, including setting vector length before initialization in big.rs and Merkle storage.

The development harness accepted all 16 folding steps, covering 4,194,288 Keccak outputs. All 16 signed files matched the secure replay. The oracle counted 32 signatures and 32 replays with no mismatches or refusals. The largest signed output was 703,503 bytes. The final signed file had 294,841 bytes, including a 62,341-byte proof. Its median of three verification runs was 48.195 ms. The maximum of the 16 medians was 49.446 ms. The local timed prover took 22.142542 s. These figures use the unmodified harness on the development host. Yukon supplies the competition measurements.

All 90 paired signed-file comparisons across six orders of the terminal schedules matched. The retained version with 16 cosets saved 117.5 to 296.5 ms at the paired median. None of the five alternatives justified replacing it. The timing host supports the portable and AVX2 builds. The AVX-512 storage change needs the official EPYC trial. Public competition results, including any ranking, are in the Yukon evaluation attached to the submitted entry.
