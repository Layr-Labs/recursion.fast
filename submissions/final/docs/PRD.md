# PRD for the four-lane H19 data tree and bipartite terminal

## Goal

Improve the official product by at least 1% with every final proof below 73,224 bytes. PR 398 scored 384,649.430759 s·B at design time, making the objective 380,802.936451 s·B. Check the latest accepted record at release. Keep 16 fresh 4 MiB steps and all 4,194,288 Keccak-256 outputs. Require the original Lean contract and a full byte-identical replay.

## Independent reviews

* The contract review matched the seven PR 404 Lean preimages against PR 391, PR 408 and our PR 403. They are disjoint from the 18 PR 408 certificate changes. Import the circuit Q together with R16Data. Check the merged proof with a fresh kernel, gate and badge.
* The tree review recommends retaining all five transcript draws. The last three coordinates of the first data-tree lane point become zero. Only the first four digest lanes are read. Keep the full sponge path and every serialized slot. PR 404 ships assembly, so reconstruct the Rust implementation against our PR 403 and compare the signed children directly.
* The policy review finds that PR 408 changes the terminal soundness budget, thresholds and two stopping tables. The nine lengths remain 72,392 to 73,120 bytes. Compare the terminal to an independent verifier using the new thresholds. A different terminal transcript from PR 404 is expected.

## Progress

- [x] Read the challenge, inspect the PR 403 baseline and review the two new public submissions.
- [x] Certify the exact merged 1,014 modules and bind the 62 changed operand rows to the PR 404 circuit.
- [x] Regenerate the portable and accelerated kernels and validate the projected layer and verifier.
- [x] Check the wire budget and all tiers, then compare signed children, terminal proofs and altered-proof rejection.
- [x] Run a complete local season and replay. Place only the checked final-track files in the release.
- [x] Refresh the standings and credit the upstream protocols, including PRs 327 and 328.

## Implementation record

The digest builder avoids the full output table on all tiers. The integration test checks every row against the complete permutation and the existing witness. The initial implementation used a unit test in a crate whose legacy test harness imports unvendored dependencies. Moving the comparison to the offline integration test kept the production implementation unchanged. The two signed PR 404 children matched the digest build byte for byte. Its fixed terminal was 72,476 bytes. A separate reference verifier accepted both children.

The one-row quad path checks both coefficients before skipping a row. On the development CPU, 112 independent comparisons passed for each of the portable and AVX2 implementations. These include an isolated nonzero constant immediately outside the first row and an isolated weight at the end of the state. The FS6 source checks passed 38 tests, including the terminal Lean literals. Three tests were ignored upstream and two older JSON checks require an absent external params6.json. The quartet and ring basis regressions passed.

A comparison of 70 fitted stopping tables over twelve time and cost settings gave at most 18.04 s·B of modeled improvement. Keep PR 408’s published tables. The central estimate assumes 4.918 ms per million query trials. It is a sensitivity check only.

All three generated tiers match the Linux manifest. The emitted AVX-512 assembly has one quad caller. Its sixth argument selects 5 or 25 lanes according to the test of all 1,280 trailing weight and constant pairs. Both exits use the full physical stride. The T24 disassembly matched 923 instructions and all 24 rounds in three independent 512-column traces. The sparse fixture matched all three dense signed files. The host runs AVX2 natively. Official hardware is required for the complete AVX-512 run.

Eight more paired fixtures matched all 24 signed files. Each implementation won four pairs. On the shared development CPU the sparse two-child fixture took 4.5 ms longer at the paired median. In 32 isolated pairs on one core the median quad call time fell from 42.07 to 8.56 microseconds. The portable v2 tier reproduced both signed children and the dense terminal. The independent verifier rejected 43 re-signed changes and the short-run checker rejected 65 nonce changes. The compiled ladder matched the four child and three terminal levels.

## Follow-up trials

Use the combined cost of commitment and opening to evaluate memory changes. Verify exact trace equality before selecting a kernel change. Retain the merged certificate and signed bytes.

- [x] Review PRs 406 and 409. PR 406 changes Lean verification alone. PR 409 adds an encoder after proving. Its 94,552-byte front and three-level schedule are incompatible with this terminal.
- [x] Review further lane reductions. Later sumchecks need every position. The last T24 round still has to emit all 1,600 trace vectors.
- [x] Keeping the whole codeword helped the opening in all 60 uncontended pairs but lost 31 of 60 when commitment and out-of-domain evaluation were included. Paired median total time increased by 0.441 ms. Retain selective reconstruction.
- [x] Check omitting the last state update after trace emission. All three traces matched. The upper estimate for removing the complete round is 6.36 ms per season and the actual change saves only a part of that. Keep the audited kernel in this release.

The merged certificate passed the source check, independent Lean comparator, gate and badge. The gate checked 78,292 constants. The only axioms were propext, Classical.choice and Quot.sound. It logged duplicate normalized declaration names during traversal and returned PASS.

## Child input and transpose study

For the next experiment, measure the raw stack transpose separately. The current writer scans the 8 MiB digest array eight times and the 4 MiB inputs four times, once per output column. A tiled writer can read contiguous rows once. Require equality of all eight 262,144-word columns, including the special parent at index zero, before comparing paired warm and cold timings. A saving of 0.6 ms per child is enough to investigate a new integrated build. It would account for only part of the target improvement.

* The tree review recommends comparing several tile sizes and both execution orders under the same worker pool.
* The memory review rules out treating a mapping as an owned vector. A borrowed input would need explicit alignment, lifetime and release checks, and an owned fallback. First measure the 4 MiB copy itself.
* The contract review identifies two paths. Only the single-step pre-zeroed scratch can omit the zero stores. The allocating path, including the terminal child, must write every raw word. Preserve the ordinary writer in that path and test poisoned destinations.

- [x] At 2,048 rows the tiled writer won 149 of 160 paired timings on eight workers and 76 of 80 on seven. The paired median saving over the two eight-worker batches ranged from 0.266 to 0.502 ms across cache and alignment cases.
- [x] The isolated 4 MiB copy averaged 0.703 ms across 160 prefaulted distinct buffers. A future borrowing path must retain an owned fallback when alignment or byte order requires it.
- [x] The independent model checked every tile size and the Linux test covered all 2,097,152 raw words, guard regions and the allocating path. Evaluate a combined borrowing and transpose build separately. The first clean control season used the original input copy and column writer.

## Validation of the control

Both local 16-step development seasons passed the final and intermediate verification checks. The first used a 72,476-byte proof with a 39.720 ms final verification median. A separate timing experiment overlapped the first two steps. The rerun had no overlapping experiment and took 18.884005 seconds to prove and 28.355421 to replay. Its 73,120-byte proof verified in 42.567 ms. The highest verification median was 62.829 ms. Both development runs reproduced all 16 outputs, used 32 signatures and reported zero mismatches and zero refusals. Official times come from Yukon.

PR 398 remained the leading accepted entry during these trials. The dependency record credits PRs 403, 404 and 408 and earlier work including the paired WHIR projections of PR 327 and the terminal projection from PR 328. A later comparison of PR 411 found the same circuit as this entry, with the eighteen PR 408 terminal modules still differing. PR 412 discloses an unproved hypothesis and was excluded.

## Combined input path

- [x] Use a borrowed input only after the alignment, length and byte-order checks. Keep the owned fallback. Drop the input after all deferred readers have joined.
- [x] Write every raw word on both paths. Use 2,048-row tiles on AVX2 and the original column loop on v2. The combined expected benefit justifies a full test even though the transpose alone saved less than 0.6 ms in most trials.
- [x] Validate offsets 0 to 15, raw rows, all 24 witness layers, roots and input integrity on Linux. Compare the fixed signed files with the preceding four-lane build.
- [x] Regenerate all tiers. Confirm the same claim, Q, 1,014 Lean modules, terminal budget and 1,265-file test manifest. The only changes after the control are in native code, source checks and documentation.
- [x] Run the isolated season, reject altered inputs and check all sixteen replays.
- [x] Verify the release identity, refresh public standings and record the selection. Preserve this tested version as a control for the paired WHIR improvements.

The isolated eight-worker development season took 19.036973 seconds for proving and 27.439990 seconds for replay. All 16 signed files were identical on replay and all five false statements were rejected. The 72,728-byte final proof verified in 39.015 ms. The largest verification median among all steps was 63.034 ms. The verifier independently accepted the terminal at 2,201 queries and ten claims. All 65 nonce mutations failed. This remains a development measurement.

At the end of the local season, PR 398 still led the accepted final track with 384,649.43 s·B. PR 411 has the same projected circuit and an older terminal. PR 413 improves table preparation, which runs during startup on this path. PR 414 trades a much smaller proof for a higher expected time on eight cores. Verify any official results before drawing a conclusion from its development measurements.

## Further performance trials

The next objective is a further one percent improvement over the latest accepted score. Preserve the proof lengths, all query and signing behavior and the certified claim. Require bitwise equality and check the interactions between stages. On the eight-worker development machine, 0.6 ms per child warrants a closer look. The full target near 5.27 seconds needs about 53 ms per season at the same proof length. Use benchmark evidence from the official tier when available.

The three independent reviews identified the following trials.

- [x] Measure bounded prefetch during the first table fold. On each child the 24 layers consume about 600 MiB shortly after streaming writes. A gain of 25 microseconds per layer would meet the screening criterion. The 4, 10 and 20 line trials gained 2.74, −2.39 and −19.13 microseconds per streamed layer at the paired median. Keep the existing loop.
- [x] Check WHIR projection task sizes. In late paired rounds the 32-block minimum can limit the eight-worker pool to four tasks. Test tighter bounds with real challenges.
- [x] Check a different five-input parity reduction in the 22 common rounds of the nonce scanner. Compare the emitted instructions and test the exact truth table. Three choices passed 2,626 fixed cases apiece but kept all 2,200 vector instructions. The test host has no native AVX-512. Keep the current scanner.
- [x] Estimate the opportunity from reducing tail latency when waiting for signing and the final file. The prefaulted file already covers all 196 pages. At the measured medians, removing even the whole final write saves only 1.71 ms per season. Keep all statements and service calls unchanged.
- [x] Compare the latest public terminal and child protocols against the proof length and time budgets before any further merge. PR 408 scored 388,963.99. PR 411 ran the first 15 steps in 4.2070 seconds but spent 1.4848 seconds on the last one. PR 414 reports 10.665 seconds or longer at eight cores. Its new short front changes 39 Lean files with different transcript and shape assumptions. Keep the merged 404 and 408 protocol.

Refresh the public heads after each trial. Do not promote a release on the basis of a different nonce draw alone.

## Selection after the larger signed comparison

On seeds 203 through 226 the tiled version matched all 72 signed files from the prior four-lane build. Its two-child witness stage won 18 of 24 comparisons, saving 2 ms at the paired median. The complete fixture won 10 of 24 and cost 28 ms at the median. Median absolute deviation of the paired difference was 93 ms. Running the tiled version first saved 48 ms at the median and running it second cost 48 ms. The tree section used the AVX2 variant. The complete timings do not establish an overall speedup on that host.

At the next selection, use the tiled control to test shorter work units for paired WHIR rounds. In a separate diagnostic all 72 timed comparisons of the 16-block schedule won. Median savings were 4.173 ms for leaves and 4.391 ms for ordinary recursive nodes. The diagnostic replayed actual challenges and compared every round table, each coefficient and weight and six complete signed files. A second diagnostic will compare other widths before the final selection.

### Integration review and progress

* The scheduling review recommends keeping the first round unchanged unless a separate test supports a change. The first round already launches 112 tasks. Smaller work units in paired rounds need separate evidence at the same worker count.
* The contract review checks per-task repeat state, cross-boundary coefficients, complete range coverage and the 1,024-word SIMD reduction on both tiers. The challenges and transcript stay fixed.
* The tree review checks the compiled kernels on both vector tiers. It distinguishes variation in AVX2 tree timings from a change to the AVX-512 algorithm.

- [x] Audit the schedule against the reference on every boundary and compare the tighter widths.
- [x] Rebuild all three targets without diagnostic instrumentation and check new signed inputs.
- [x] Match all certified files and the new source manifest. Require a full development season and replay before release.
- [x] Check public scores, all 20 accepted dependency records and the pre-release directory. The Yukon submission and result use the verified archive tree as their reference.

### Width decision

Eight blocks saved 0.444 ms over sixteen per ordinary node at the median. Four blocks cost 0.148 ms and a separate first-round change saved 0.067 ms. Keep sixteen blocks in the paired rounds. It meets the screening target against the original schedule and the tighter widths do not reach that threshold against it.

All 192 symbolic cases passed. The independent audit rejected 11 changed sources and four semantic errors, including stale predecessor state, a false repeat, an omitted final update and an overlapping output. The Linux layout comparison measured 64-byte aligned code movement on all tiers. The 22 compiled v4 and 20 v4p data-tree prover functions retained their arithmetic and relocation targets when tiles were introduced.

The clean 16-block build reproduced both PR 404 child files and the merged 72,476-byte terminal. The nonce checker rejected 65 changes. With twelve spaced seeds all 24 clean signed files matched the tiled control. The opening stage won 12 out of 12 comparisons on both children. Median savings in level zero were 4 ms on leaves and 5 ms on nodes. The overall two-proof fixture won eight pairs and saved 14 ms at the median. The compiled release passed the 1,265-file Linux manifest and the AVX-512 source and assembly checks.

### Release evidence

The local full season on a Ryzen 9 5950X used the eight-worker AVX2 tier. The independent comparator accepted, the gate checked 78,292 constants, and the verified certificate used only propext, Classical.choice and Quot.sound. All 16 secure replay outputs matched, including 32 signatures with no mismatches or refusals. Timed proving took 18.493264 s and replay took 26.306916 s. The 73,120-byte final proof verified in a median 39.024 ms. Step 1 had a verification median of 94.308 ms. All other steps met the 64 ms limit. This entry targets the final track. The official EPYC uses the AVX-512 tier. Local measurements are diagnostics only. The highest local verification median was 94.308 ms. The signed sample and input digests are recorded in the separate reproducibility bundle.

## Reproduction

Run `yukon setup --track final-proof-size` at the repository root. The README lists the entry-level audits and assembly build. Use the organizer's cert and bench commands on a development machine with the pinned kernels. Use `yukon run --track final-proof-size` on a paired secure machine. For an authorized release, check the final entry tree and the output of `yukon submit --track final-proof-size --dry-run` before uploading. The public receipt and replay commit give the official score.
