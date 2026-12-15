# PRD for the EV544 final proof experiment

## Target

Reduce the official final-track product to at most 99% of the leading accepted product and stay below 73,224 bytes on every final output. Start from ArthurOstapenko's PR 385, Yukon 5cbea5bd-51ed-4a5b-b8dd-b50ea0d1539d, and port only compatible changes from our PR 383. Preserve the public claim, all 952 Lean modules, circuit blob, signed transcript, admissible lengths and three opening levels. A source build and independent evaluation are required before proposing a new entry. The PR 383 release remains separate.

## Review

- The geometry review found 32 authenticated words and a guarded 27-word internal layout. PR 383's 28-word stride and its child lane count do not apply. Compare the scaled Frobenius coordinates directly and parallelize only independent rows for the dimensions in this system.
- The witness review found a different typed circuit and a parallel solve. Check the actual solve, destination layout and both strict witnesses. The old documentation describes a different scheme. Follow the active configuration and the proof decoder.
- The kernel review identified the exact Keccak predecessor and a different source for the 24-round tree trace. Retain the source order and trace contract. Require an independent scalar and instruction-level check before adopting a new layout.

## Progress

- [x] Pull the public replay, identify the actual P17 final branch and check the source rule on 952 files. Six output lengths are possible, from 68,196 to 70,884 bytes. The active 13,340-byte front and 57,544-byte maximum payload determine the latter.
- [x] Run a clean isolated certificate check with the pinned comparator, gate and verifier, then recheck the claim and Lean source hashes.
- [x] Produce an independent control from the embedded public circuit. Establish byte equality for both children and the final proof. Test ring calculations, tree, typing and vector kernels individually. Keep the original logic when evidence is insufficient.
- [x] Rebuild all three assembly tiers with the matched dispatch. Run the isolated 16-step season, service replay and verification checks. Keep diagnostics distinct from official results.
- [x] Check the public solutions through PR 388, declare source dependencies and qualify the entry for the final track.

## Test record

The pinned Lean comparator accepted and the gate checked a closure of 75,228 constants with propext, Classical.choice and Quot.sound. Gate diagnostics included duplicate normalized declaration names. The gate returned PASS and the verifier build succeeded. The control and both optimized commitment layouts produced byte-identical signed files for both children and the terminal on the seed-1 fixture. The terminal had 1,999 queries and seven claims. Each of 1,199 evaluated or supporting input files matched the Linux test manifest.

The witness comparison used 24 pairs each for one and two leaves. The candidate won all pairs with median savings of 4.67 and 7.43 ms on the development machine. Native ring and masked-commitment checks succeeded. A standalone basis test passed after the inherited development test crate failed to compile unrelated fixtures. The vector checks covered 2,626 states, 1,536 raw tree cases, 923 decoded tree instructions and 614,400 dense products. End-to-end AVX-512 timing requires the official hardware.

A separate Rust development reader needed three updates to track the actual EV544 protocol. The exported lookup tables are empty, the terminal batch draws 17 values and terminal queries use the embedded subfield domain. With those changes in a scratch copy it rejected each of 32 re-signed mutations as well as codec and slack controls. The original Rust reader is historical. The official verifier comes from the certified Lean definitions and remains unchanged.

- [x] Compare opening search budgets using 100,000 paired trials and eight alternatives.
- [x] Check the generated AVX-512 kernel callers and the child and terminal scheduling choices.

## Release decision

The isolated season passed for 16 steps, 4,194,288 Keccak outputs and 32 matching service signatures. The 68,616-byte terminal verified in 48.281 ms. The highest median was 58.134 ms and the largest signed output was 703,503 bytes. Proving took 24.869818 s on the development host. The calibration ratio of 1.4837 indicates substantial timing drift. A separate Rust reader agreed with the final signed file.

The release uses the default four-lane schedule and streaming stores. An eight-lane alternative reduced the first set of rounds on both seeds but cost a median 76.5 ms on the terminal across eight pairs. Disabling its specialized path, expanding the 27-word transform to 32, forcing cached writes as in PR 387 and trying two single-coset windows also failed to give a consistent end-to-end gain. All signed comparisons matched. Across two seeds and eight balanced comparisons, the integrated port beat the EV544 control in seven of eight sums of two child times plus the terminal. Median improvement in this local test was 160.5 ms. The different build and shared host limit conclusions about the official machine.

Across nine search budgets, the best simulated choice depended on query throughput. On a fixed signed input, all six measured budgets produced a 68,476-byte proof. The 14 million default remains. A 100,000-sample paired model placed 8.026% of its trials at 70,884 bytes. This is a sample frequency under independent draws.

Static checks verified all 24 T24 argument sets, 43 direct Keccak calls, 90 pointer loads and the guarded AT47 caller in the built v4 tier. The independent assembly had the same 23,080 bytes of Keccak code. The three assembly variants, dispatch and Q match their tested hashes.

The public release is limited to this entry directory. Validate the entry tree against the Yukon replay after submission. The official result belongs in the receipt since adding it here would change the submission.

## Reproduction

Start from the Yukon clone and work only in submissions/final. The official commands from the root use the final-proof-size track for setup, run and submit. The full run requires the paired machine. In a private build copy use the P17 feature and the existing qblob.s. The every feature would disable the different final step. The reported product must use the unrounded measured total and actual final proof length.
