# PRD for the H19 bipartite final prover

## Goal

Beat the accepted final-track product by at least 1% with every terminal proof below 73,224 bytes. The reference at planning time is #391 at 389,847.8313, giving a target of 385,949.3530. Use the best accepted reference at delivery. Keep 16 folds, 4,194,288 Keccak-256 outputs and the Lean 4.36.0 contract. Require full replay, certification, successful final verification under the 64 ms median limit and an official verdict. A local speed comparison only informs candidate selection.

## Design reviews

* Geometry review recommends #398 over #397. #398 combines #391's work on the #377 witness with bipartite 224-bit labels. Its nine terminal lengths span 72,392 to 73,120 bytes. The price sweep found no reliable gain from changing nonce search. Retain the certified tables. #397 has a smaller proof but a large gap between its headline and repeated timings.
* Tree review recommends moving the 24-round T24 theta schedule from #383 to the matching trace layout and checking the generated instructions, all columns and caller schedule. The host's portable tier does not measure the AVX-512 speedup.
* Witness review recommends #383's compact direct layout plus caching exact sponge transitions. Require equality of every input lane including capacity, unchanged continuation ordering and a fallback on mismatch before writes. Compare complete outputs and chain states with the existing solver.
* Integration retains the 28-word child layout, direct quartet loading and public Frobenius weights only if differential tests and signed nodes match. Keep child leaves separate from the tagged terminal tree. Leave verifier, proof shape, query tables, Q and signature format intact.

## Progress

- [x] Read the rules and base implementation, compare published alternatives and review the three independent proposals.
- [x] Check the packed child against padded rows, both skip settings, scalar tagged trees, public ring basis and the T24 source.
- [x] Compare the portable implementation and independently check the generated accelerated instructions and caller.
- [x] Generate all assembly tiers from the reviewed source and check the inherited Lean, Q and extractor bindings.
- [x] Match both signed 246,040-byte children and the 73,120-byte terminal against PR 398. The compact witness and checked reuse saved a median 414 and 578 microseconds in one- and two-witness trials on the development host. The pair tests include full state and table comparisons, six fallback scenarios and 32 timed pairs per case.
- [x] Match all 1,265 build inputs, all three Keccak symbols, both fallbacks, 24 caller round schedules, the 1,023,955-instruction extractor, the original policy and all 58,426 payload lengths through overflow.
- [x] Run the 16-step benchmark with byte-identical replay. The local final-track test passed with a 72,644-byte proof, a 39.355 ms median and all 32 expected signatures and replays. The 64.458 ms median at step 12 exceeded the other track's limit.
- [x] Refresh the standings, record the 20 closest dependencies and package only the selected final-track source. The Yukon result and the replay commit identify the submission after upload.

## Follow-up review and experiments

- [x] Compare eight fresh pairs against PR 398. The 24 signed files match. The combined AVX2 timings split four wins to four losses. The median total was 19.5 ms slower for two children and one terminal on the shared development host.
- [x] Run the independent verifier. It rejects 43 re-signed mutations and the encoding and threshold controls. The independent nonce reader rejects 65 changes. All three assembly tiers have the selected tables.
- [x] Test further search-budget and scanner proposals. At the fitted trial cost the relaxed model leaves less than 0.38 ms of expected improvement from the stopping rule. The three searches already use all workers.
- [x] Check scratch alignment and streaming traffic. The GKR buffers are already aligned. A change to the whole table risks another 9.375 GiB of memory traffic.
- [x] Probe the early header schedule on three signed steps. The upper worker finishes first in both ordinary folds. Starting it earlier left no visible time gain. Keep the original dependency.
- [x] Inspect PR 396 and PR 399. Preparation of the public circuit is already outside timing. PR 399 suggested checking the scatter alignment once and replacing strided streaming stores. In 60 balanced child-commitment trials the alignment-only arm wins 38 with 0.453 ms median saving and the cached arm wins 44 with 1.093 ms saving.
- [x] Test a narrower store change. Limit the cached path to the entire aligned 28-word lane-major batch and keep the enclosing fence. Require a fresh source binding, a direct reference, comparisons through the next stage and unchanged signed outputs. Decide using paired whole-path results. The initial experiment covered all streamed geometries and serves only as a screen.
- [x] Reject both restricted changes. The cached variant won 32 of 60 paired commitments and retained evaluations, saving 0.618 ms at the median but changing sign by order. The static streaming variant won 25 of 60 and lost 0.103 ms at the median. Both matched every reference row and evaluation. The cached build also reproduced all three signed files. Keep the original packed writes.
- [x] Check PR 400. Its sponge-link scan fills a cache already populated before the timed request in this version.

## Certificate and release checks

The Lean comparator and gate accepted a single build with 2,030 artifacts. The gate reported a closure of 78,263 constants and only the three standard axioms propext, Classical.choice and Quot.sound. It also reported duplicate normalized declaration names during traversal. The organizer gate returned PASS and the badge built within its limit. Its SHA-256 is `f0d4ce47ed81e78642179d2ee9d0b3bf40567b03bad632d27d0d40fc8ba9fdc8`.

The local fixture used eight AVX2 workers. Only an official score on the evaluation host determines the ranking. The public entry's post-upload state is recorded by Yukon and the linked benchmark run.

## How to reproduce

In the cloned repository run `yukon setup --track final-proof-size`. Work in `submissions/final` for the source and assembly checks listed in the README. From the repository root run `yukon run --track final-proof-size` on a secure runner. For development use the organizer's cert and bench commands with the pinned kernels and season file. Use `yukon submit --track final-proof-size --dry-run` to validate the staged artifact before the authorized live submission. Check the resulting public workflow for the official timing, proof length, replay and verification metrics. Never publish signing keys or private fixture metadata.
