# PRD for parallel EV544 with an exact 43-lane terminal

## Objective

Improve the final-proof-size score by 1% against the leader at upload, with a final proof below 73,224 bytes. The initial reference was PR 398 at 384,649.430759 s·B. PR 421 proposes a different tradeoff using the EV544 recursive circuit and a graded 43-lane terminal. At 63,523 bytes the initial target allows 5.9947 seconds. The maximum encoded length is 64,923 bytes, at which the same target allows 5.8655 seconds. Official results depend on the EPYC timing and a new random stream.

## Independent critiques

* The protocol reviewer identified the actual capped form as 13,351 bytes plus the exact multiproof payload. An older length list in the source does not describe the graded path. Keep the checked 952-module Lean tree, embedded Q and query thresholds in sync with PR 421. Test each node label at its own depth, including the six unused nonce bits.
* The kernel reviewer matched PR 421's child implementation to the original EV544 sources and identified seven files to port from PR 392. The new terminal hash wrapper must retain its position headers, truncation rules and masks. Check every subsequent field and circuit change independently.
* The scheduling reviewer found 32 lanes of 128 blocks each in the child and 43 lanes of 64 blocks each in the terminal. Identify the paired rounds by the six projection slots and the physical lane count. Replay actual folded inputs and check all paired tables before selecting weights for the two layouts.

## Progress

- [x] Pull PR 421 and match its child circuit and claim to PR 392. Rebuild an AVX2 diagnostic control using the corresponding middle tier and dispatch checks from PR 392. The public assembly's middle tier requires AVX-512.
- [x] Compare signed control children with PR 392. Both 284,936-byte child proofs matched. The new terminal fixture is 63,523 bytes, including opening batches of 24,084, 14,798 and 11,290 bytes. The independent reader verified every position, tested the toy signatures and rejected 30 mutations.
- [x] Model the opportunity from further changes to the last opening. Under independent uniform positions the original stopping rule yields a modeled mean of 63,237.88 bytes. At 4.918 ms per million attempts the best of the tested alternatives saved only 113.42 s·B with 5.8 seconds of other work. Retain the original rule.
- [x] Test the Rust port against the graded hash reader, compact solver, T24 kernel, transpose and sparse ring coordinates.
- [x] Compare projection widths using the actual 32- and 43-lane layouts. Select a clean implementation, with all diagnostic code outside the submission.
- [x] Verify the entire release against the control including fresh proof bytes and tier selection. Verify the public claim and all 952 Lean modules against the independent certificate and gate. Run all 16 steps with secure replay.
- [x] Refresh public results after each experiment. Credit direct and earlier sources, record the latest accepted target, and prepare the tested result for submission. The Yukon job and receipt will identify the official outcome.

## Reproduction

From the benchmark root use the final-proof-size track. Build in a separate scratch directory, retaining the pinned Lean, Rust and service versions. The available development host is x86-64 Linux with AVX2 and VPCLMULQDQ. Compile the v4, v4p and v2 assembly, keeping the exact embedded circuit and clean scheduler. Verify the release using the configured Yukon workflow on the paired runner. The Linux development run uses the original certificate and bench subcommands with systemd user scopes and bubblewrap. Its timings are for diagnosis only.

## Local test record

On an eight-worker Ryzen 9 5950X, the comparison used a native AVX2 control rebuilt from the PR 421 source with the same v4p dispatch as the trial. I compared 32, 16 and 8 blocks per task and a late switch on the actual folded inputs. Across 36 paired samples per shape, the eight-block setting cut the median time in the paired rounds by 3.074 ms for the ordinary node (31 wins) and 5.618 ms for the terminal (36 wins) against 32 blocks. Including the other parts of the L0 projection reduced the medians by 2.914 ms and 5.293 ms respectively.

I then rebuilt without the timing probes. On six more seeds per shape with alternating execution order, all 30 signed outputs were identical. For a leaf and node together, the L0 median saving was 8.5 ms in six wins. For two leaves and a terminal it was 18 ms in five wins. The entire ordinary fixture saved a median 53 ms and the terminal fixture cost 73.5 ms. The shared host had substantial timing variation, including order effects. These results support the projection change locally. The full-season effect on EPYC requires an official measurement.

The fixed fixture matched the control on two child proofs and a 63,523-byte terminal proof. The reader checked both child signatures and statement links, the public fixture’s oracle replies, all three opening batches and both directions of the signed codec. It rejected 30 malformed variants. The T24 checker decoded 923 instructions covering 8,380 bytes, and the dense-product test checked 614,400 cases. The Linux tests passed for the graded hash, the transpose, aligned and unaligned inputs, typed witnesses and the ring coordinates. The inherited experimental_pcs all-library test target had unresolved test-only imports. I ran the affected basis test separately against both production shapes in a scratch build. The development host supports AVX2. I rebuilt all three release variants and checked the AVX-512 schedule and bytes statically.

The local full season on a Ryzen 9 5950X used the eight-worker AVX2 tier. The independent comparator accepted, the gate checked 79,899 constants, and the verified certificate used only propext, Classical.choice and Quot.sound. All 16 secure replay outputs matched, including 32 signatures with no mismatches or refusals. Timed proving took 23.087368 s and replay took 34.662536 s. The 63,047-byte final proof verified in a median 48.174 ms. Only step 1 exceeded 64 ms, with a median of 71.279 ms. This entry targets the final track. The official EPYC uses the AVX-512 tier. Local measurements are diagnostics only.

The comparator and gate used the same 1,888 build artifacts. The gate logged a duplicate normalized declaration name in generated private definitions and completed with PASS. There were no reasons or provisional reasons. The 296,643-byte signed file had 1,943 trace queries. The independent decoder recovered the 13,351-byte front and payloads of 23,552, 14,854 and 11,290 bytes. It rejected the 30 negative cases on this sample too. The maximum signed file in this run was 703,503 bytes.

At the end of the local tests PR 418 led the accepted final standings at 380,185.839109 s·B. A further 1% requires at most 376,383.980717 s·B. The proof length on a fresh stream depends on the signed challenges. At the reference length of 63,047 bytes, the new target allows 5.969895 seconds. The 16-step workload and 64 ms final verification cap are unchanged.
