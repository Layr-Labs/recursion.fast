# PRD for the EV544 cycle and commitment trials

## Scope

Minimize official wall seconds multiplied by final proof bytes in the 16-step final track. Seek a 1% gain against the latest accepted leader while staying below 73,224 bytes and the season caps. Public PR 471 scored 353,541.53 s·B at the first check. Refresh this comparison before submission. Stop after five consecutive changes that show no progress. Count a controlled comparison of a distinct code or scheduling option as an iteration. Repeat apparent timing wins on fresh inputs. Keep official scores separate from host timings and instruction counts.

## Design reviews

- Protocol review selected the intact PR 488 certificate, claim and wire protocol. Its lineage includes PR 450, PR 471 and PR 479. Preserve the 30, 22 and 17 opening counts and the padded leaf query in the prover and verifier.
- Execution review identified unused table preparation in the GKR cycle path. Test removing redundant work and using eight-lane conversions. Port PR 432's native features separately, maintaining PR 479's hash layout. Use disjoint terminal windows.
- Measurement review requires one proof protocol per byte comparison. Use PR 432's paired build and dispatch files for the AVX2 development tier. Pin binaries, isolate each process, rotate orders and require byte-identical signed results. The development CPU cannot establish AVX-512 speed.

## Progress

- [x] Read the rules and inspect PR 450, PR 432 and the latest public solutions.
- [x] Recheck the Lean certificate, verifier and source rules on the selected tree.
- [x] Build a reference and test the scheduling and cycle changes.
- [x] Check model, assembly and paired results. Document the stopping decision.
- [x] Run the selected entry in the unchanged season and check secure replay.
- [x] Select the best supported improvement for submission. The official score is recorded separately with the release.

## Reproduction

Use the benchmark checkout and a separate build directory on x86-64 Linux with Python 3.11 or newer, Lean 4.36.0, Rust, bubblewrap and systemd user scopes. Follow the benchmark setup and final-track workflow. The paired runner alone determines the score. The root of the entry is submissions/final.


## Timing comparisons and stop decision

All comparisons used one protocol on a shared Ryzen 9 5950X host. Eight AVX2 workers ran in fresh bubblewrap processes on CPUs 8–15. Lean ran on CPUs 0–7 during the experiments. The screen uses one first leaf per seed for all variants. An estimated stream uses 14 times the ordinary node plus twice the fresh leaf and one pure terminal fold. The repetitions give the ordinary timing high influence. Each seed counts as one comparison.

The first six-seed comparison of the combined port with PR 488 gave a median 2.994% saving but only three wins. An outlier in the reference affected the result. On eight fresh seeds the estimate improved by 0.972% at the median with six wins. Median savings were 226.5 ms with the candidate first and 418.5 ms with the control first. The ordinary proof improved by a median 27.5 ms while the final commitment alone lost 49.5 ms. This is a selection signal for the combined schedule. The actual target tier needs official timing.

Five additional changes were tested against the combined schedule. The control used two workers initially gathering, single-task hash claims and the original counters. Each variation appeared once in each order position across six seeds. The selection criterion was a faster commitment and overall terminal with a consistent direction in both orders and confirmation of plausible gains on new seeds. Positive savings favor the candidate.

| Change | Commit saving | Terminal saving | Commit wins | Decision |
|---|---:|---:|---:|---|
| One gathering worker | −57.5 ms | +4 ms | 3/6 | Slower commitment |
| Three gathering workers | +132 ms | +277 ms | 5/6 | Eight new pairs lost 59 ms at the terminal and reversed commitment direction by order |
| Two hash tasks per claim | −7.5 ms | +99 ms | 3/6 | Slower commitment and order reversal |
| Four hash tasks per claim | +49 ms | +125 ms | 3/6 | Commitment medians −7 and +105 ms by order |
| Counters on separate cache lines | +180.5 ms | +370 ms | 5/6 | Eight new pairs lost 32 ms on commitment and 2.5 ms at the terminal |

The five options failed to produce a repeatable improvement. Keep the unmodified PR 432 window policy and stop tuning. The screens and confirmations covered 160 processes and 256 signed files. All control comparisons were byte-identical. The diagnostic CPU build uses the PR 432 AVX2 dispatch pair with a matching AVX-512 compilation guard. The experimental selector, scalar comparison code and forced cycle path are absent from the release.

## Structural changes

The affine plan already in PR 488 has no use for the conventional split weights or constant vector when it is active. The decision now precedes that work. The transcript still gets the original weights. Convert groups of eight coordinates in the same lane, then restore cycle order. The inverse mapping uses the same grouping. Per active layer these changes omit 3,200 conventional table conversions, 1,600 splits and 1,600 products, and replace 4,800 scalar conversions with 600 eight-element calls. A diagnostic build checked 48 active layers against the scalar logic on two real trees. The independent model tested 288 gate combinations, 131,072 individual bit paths and six full transpositions.

For the padded level-1 and level-2 Merkle leaves, preserve the eight invariant capacity lanes and the last padding word between batches. The raw digest routine writes only the first five state lanes on return. Construct the eight consecutive headers by vector addition. The source checks cover all 6,291,456 position headers and 864 individual Keccak answers including edge cases. These models do not time native AVX-512 execution.

## Verification

The Linux host used Lean 4.36.0 and Rust 1.99.0. The 952 Lean files and the claim exactly match PR 488, as do fs6 and Q. The source rule returned zero findings. The comparator accepted the theorem. The gate reported PASS on 80,161 constants using propext, Classical.choice and Quot.sound. The gate log also printed the private-name collision diagnostic seen in earlier accepted entries. The harness returned status ok without provisional reasons. The inherited native code contains unsafe allocations that set vector length before initialization, including in big.rs and Merkle storage. The Lean result concerns the certified protocol. It does not prove native memory safety.

I matched all 1,203 files in the Linux build manifest. The v2 and v4p releases passed 12 known-answer checks each. For seed 1 both signed children and the 62,272-byte terminal agreed with the reference. Each of the independent reads of the diagnostic and full-season proofs rejected 45 malformed variants. The AVX2 model of the cycle plan matched the scalar logic for 48 active layers including 76,800 skip coefficients. The emitted v4 code includes 40 preparation groups, 25 skip chunks and 40 decode groups. The padded wrapper loop has 235 instructions per eight rows compared to 260 in PR 488, excluding the permutation. The independent assembly model matched 336 row digests across 21 calls and rejected six altered loops. The counts are static. The local CPU cannot measure AVX-512 performance.

The unmodified development harness accepted the full 16-step stream covering 4,194,288 Keccak-256 outputs. The secure replay reproduced all signed files byte for byte. The oracle counted 32 signatures and 32 replays with zero mismatches or refusals. The local run took 21.927251 s with a final proof of 62,714 bytes inside a signed file of 301,969 bytes. The largest signed output was 703,503 bytes. The median of three final verifications was 50.445 ms and the largest step median was 70.507 ms. Outputs 3, 10 and 14 verified correctly but exceeded the 64 ms time limit at 67.419, 70.507 and 70.271 ms respectively. The local verdict was ACCEPT for final, with the every track ineligible. The paired host supplies the official result.

At 2026-12-16 04:44:24 UTC the accepted leader was [PR 488](https://github.com/Layr-Labs/recursion.fast/pull/488#issuecomment-7758979902) at 347,898.01 s·B. A 1% improvement requires 344,419.03 s·B or less. At the modeled mean final length of 62,455.25 bytes this allows 5.514653 s. Actual length and proof search time vary across fresh streams.
