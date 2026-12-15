# Product requirements for the H19 final proof prover

## Compact commitments and tree witnesses

Keep the signed files produced by the direct-witness release. Reduce wall time on the same set of nine proof sizes. The live score target is 1% below the best accepted final-track product at the start of this evaluation. Keep all 1,024 Lean modules, the 570-byte reserve and the 64 ms final verifier budget.

### Review and progress

- [x] Review transform geometry, compact witness scheduling and the T24 tree kernel independently. The commitment must authenticate exactly 224 bytes per child row and preserve every decommitment path. Every packed step needs checked indices and a fallback. The aligned kernel must preserve trace ordering, iota placement and every write boundary.
- [x] Compare full transforms in pairs over all 16 children. The 28-column version won 8/8. Test layer splits 7+10, 6+11 and 8+9 including sparse openings. The 8+9 lead reversed on repeat. Keep 7+10. Reject the narrower last-sweep change and retain the existing tail.
- [x] Check 4,640 masked cases, both Merkle pruning modes, duplicate openings and 64 loader alignments. Review the decoded T24 routine against a scalar model for three sets of 24 rounds. Retain the short routine after the carry variation tied it and last-round variants saved an estimated 0.55 ms per season with added control flow.
- [x] Compare two smaller witness plans with the direct control. Preferred 16-byte rows won 44 of 48 pairs. The bounded alternative won 40. Both matched all tables and diagnostics.
- [x] Pull Baker272's PR 376 and test its parallel ring weights against the serial version and a vector bit fold. On repetition the two child matrices took about 1.20 ms in serial, 0.19 ms in parallel and 0.11 ms with the bit fold. On the terminal matrix the simpler parallel loop took 0.075 ms versus 0.198 ms with folding. Select by the public lane dimension. Keep the earlier nonce and header widths.
- [x] Audit all three release assemblies. Compare the complete manifest of 1,275 claim, Lean and prover files with the Linux build. Check T24 byte decoding and all 24 callers against the round constants, trace offsets and buffer arguments. The caller check rejects three mutations. Validate the field basis independently, including 16,384 basis pairs and the GFNI byte matrix layout.
- [x] Repeat the signed child, sibling and terminal comparisons after changing the coefficient builder. All three match PR 366. Run eleven known-answer checks, 65 wire changes, codec and padding suites, all 43 re-signed mutations and 13 source-binding alterations. The bad cases failed as required.

### Further cost checks

Reviewers identified three controls. Compare compact rows with the strict pair as well as the serial control. Test map layout with one-hot weights at both ends of each limb and parallel scheduling against the integrated implementation. Compare instruction footprint and register pressure before considering a shared function for the v4 skip kernel. Treat static size as evidence of work, never a measured speedup.

- [x] Test lane groups of two and four, strides of 1, 4, 8 and 16 for public powers, a nibble table and a branch outside the loop. Each test used 48 alternating measured pairs on both children and the terminal plus eight warm-ups. All complete outputs matched. Two- and four-row groups lost. Static dispatch tied. The strides saved roughly 3–7 µs per child in the AVX2 implementation. The lookup saved 16–20 µs at the terminal. Even their combined projected savings are about 0.12 ms before considering the different vector multiply and GFNI costs on the official CPU. Keep the simpler existing dispatch. Refresh the public submission heads after each experiment.
- [x] Independently verify all 8,192 powers and 9,600 scaled coordinates. Confirm the direct Rust calculation against the factored version, including 64 isolated coefficients. Repeat 64 timed pairs on each of six live ring map inputs, with full proof comparison. The first call built the table in a total of 63–66 µs. Subsequent medians dropped from about 39 µs to 4.7 µs per map. Include the public powers and eight-product batches. Preserve the direct test in the source.
- [x] Compare 48 concurrent strict pairs after four warm-ups. Every stack, table and write matched. The measured end-to-end median difference was a loss of 0.093 ms with 22 wins. Keep the compact plan for its lower memory footprint and repeatable serial improvement. No concurrent speedup is assumed.
- [x] Review PRs 370 and 379. The former scored 611,999.48 despite its smaller 55,892-byte proof and differs across 649 Lean files. The latter targets the other track and its dropped 248-byte row slots do not describe this projected terminal.
- [x] Build the inlined and outlined v4 scans with the same toolchain. The alternative passes all 65 identities on four bodies, saving 23,775 static bytes. Its seven extra static calls and five additional vzeroupper instructions have no confirmed timing benefit. The original loops separately fit a 32 KiB instruction cache. Keep the inlined code.
- [x] Pull through PR 380. The other track's heap, stack and input-independent circuit preloading are already present in this prover. The public Frobenius table is initialized at first use in each process. The cache benefit does not carry across stream steps.
- [x] Complete the season, replay and independent verification. The local full season on a Ryzen 9 5950X used the eight-worker AVX2 tier. The independent comparator accepted, the gate checked 77,695 constants, and the verified certificate used only propext, Classical.choice and Quot.sound. All 16 secure replay outputs matched, including 32 signatures with no mismatches or refusals. Timed proving took 18.831291 s and replay took 28.528335 s. The 73,166-byte final proof verified in a median 48.174 ms. Intermediate verification medians exceeded 64 ms on steps 2, 5, 7, 8, 10, 12. This entry targets the final track. The official EPYC uses the AVX-512 tier. Local measurements are diagnostics only.
- [x] Refresh submissions through PR 381. Its added four-way scatter unroll uses ordinary wide stores on an older geometry. Earlier plain and grouped drain experiments showed no transferable gain. The current lowest accepted product is still PR 366. Target 386,151.669 s·B or lower. Assemble the release with the two direct sources, PRs 377 and 376, and inherited credits. Yukon records the official result outside this frozen tree.

## Speed target after PR 366

PR 366 scored 390,052.191 s·B from 5.331058 seconds and 73,166 bytes. Target at least a 1% reduction against the live record. For that baseline the threshold is 386,151.669 s·B, or 5.277747 seconds at the same size. Keep every emitted final proof below 73,224 bytes and retain the 64 ms verifier budget. Check the latest submissions again after each experiment.

### Plan and review

- [x] Review new sources through PR 372. Compare PR 368’s edge rounds, input handling and two unused words with the certified prover. Check whether PR 369’s different proving system offers transferable optimizations.
- [x] Review proof length risk, dense arithmetic and worker scheduling independently. The shorter header alone buys about 1.2 ms at the old score. The old quadratic implementation predates the newer basis. Serial witness work can leave several cores idle. Prioritize reusable savings in the first fifteen steps.
- [x] Compare independent input, witness, Keccak and arithmetic changes with matched cases. Preserve transcript order, the public statement and the verifier contract. Check the AVX-512 path separately from local AVX2 execution.
- [x] Measure score impact or work saved, test at least five alternatives after improvements plateau, and retain only supported changes. Recheck the latest accepted score before sending.
- [x] Audit all three generated tiers, recheck the release inputs and run the isolated season with deterministic replay. Record the external score separately from local measurements.

### Measurement log

- [x] Check PR 368. Its accepted 5.316760 s at 73,577 bytes yields 391,191.229 s·B. The first 15 steps consumed about 4.3004 s. Use the entry and exit ideas with our own proof sizes. Reducing the wire header and adding a length would save only about 1.36 ms of equivalent work in the existing model. Keep the Lean sources and nine output sizes.
- [x] Compare one serial solver against the direct row evaluator. All 30 comparisons of the full table, diagnostics and X writes matched. After warmup all 24 alternating pairs favored the new solver, with median paired savings of 2.983 ms. Two concurrent strict leaf witnesses saved a median 5.790 ms over 24 pairs with zero STREAM. Use full signed files to check genuine node inputs too.
- [x] Check actual zero messages before reusing the initial sponge states. The first sweep avoids 4,101 permutations on the eligible shape. Across 32 pairs the median saving was 1.282 ms, with 29 wins. Recheck after X changes. Seven perturbations exercised the fallback.
- [x] Combine the equality weights of complete identical blocks by segment and subindex. Keep every physical layer. A three-worker comparison matched 16 pairs per sponge shape plus four edge cases per shape including the complete proof body, oracle transcript and PoW counts. The independent model checked 144,899 masks and subdivision cases.
- [x] Check 600 reorders of the common Keccak rounds, then 270 alternatives for the digest. At 64 modeled repeats the full, digest and scanner paths use 69,508, 67,527 and 67,750 cycles, down from 69,768, 67,592 and 67,898. Scanner counts are means over 16 injection positions. The new kernel passed 2,626 states on each of three exits. The inverse generator recovered the pinned reference and rejected nine mutations.
- [x] Leave the earlier matrix and store loops intact. Reversing GFNI inputs, mixing byte shuffles and seven-product factorizations increased modeled cycles. In the gathered transform, four-line grouped writes lost their small lead on repeat and plain stores regressed. Check other independent changes in a separate build.
- [x] Build the three CPU variants. Check all 1,274 input and prover files against the Linux build. Rerun 21 policy tests, the projection and wire checks, the dense kernel checks and the Keccak emulation.

- [x] Match both signed children and the terminal proof against PR 366. Reject all padding and codec changes, 43 re-signed changes and 65 wire changes. The independent reference verifier accepted the local final file with 2,201 queries and ten claims.
- [x] Complete the local season. The local full season on a Ryzen 9 5950X used the eight-worker AVX2 tier. The independent comparator accepted, the gate checked 77,695 constants, and the verified certificate used only propext, Classical.choice and Quot.sound. All 16 secure replay outputs matched, including 32 signatures with no mismatches or refusals. Timed proving took 19.233683 s and replay took 31.391562 s. The 72,881-byte final proof verified in a median 48.195 ms. Intermediate verification medians exceeded 64 ms on steps 1, 4, 8, 15. This entry targets the final track. The official EPYC uses the AVX-512 tier. Local measurements are diagnostics only.
- [x] Recheck public heads through PR 376. Its 36-byte front saving requires a changed certificate and narrower nonce fields. Retain the current bounds. The solution for this submission keeps the 32-word physical child layout while the separate packed experiment checks whether removing four internal padding columns will help.

## Evaluation after PR 359

Yukon accepted PR 359 at 398,550.969 s·B, with 5.453626 seconds, 73,080 bytes and 44.957 ms final verification. The rounded first 15 steps took 4.3205 s and the terminal took 1.1333 s. To beat PR 352 with those bytes, the total would have to fall below 5.396607 s. Keep the published release and its 73,223-byte ceiling intact while testing the terminal decisions.

- [x] Refresh upstream through PR 363. The stream changes in PR 360 match four files of PR 344. PR 360 also permits the 73,793-byte proof. PR 363 adjusts a different Shape B policy. Retain the current proof set.
- [x] Separate the effect of the last step from steps 1 through 15. Use the actual opening fitter including its linear limit at zero risk penalty. Evaluate using the full occupancy distribution and verify the results independently.
- [x] Compare premiums 0 and 137 on the longest allowed proof to the current 275. Compare marginal prices 54 and 78 to 66, and a linear loss and a doubled exponential rate to the current 0.005. Keep the circuit, nonce width and bounds fixed. Recheck public heads after each trial.
- [x] Assess mean score, expected time, tail cost, the likelihood of beating the current record under different timing assumptions, and the worst fit within the bounded searches. Base any new submission on evidence of a repeatable gain. Keep the measurements with the release report.

### Final comparison

The lowest expected product came from removing the premium while retaining the 570-byte reserve. Its modeled improvement over PR 359 is between 45.59 and 96.61 s·B on the tested rectangle of 5.20 to 5.35 seconds outside adaptive queries and 4 to 6 ms per million query trials. The mean size rises by 9.99 bytes. The three minimum budgets and the modeled union bound of 8.257 × 10⁻²⁷ for the three adaptive searches are unchanged.

- [x] Recheck public heads after each test. Relative to zero premium, the subsequent five alternatives increased the modeled product by 15.40, 71.08, 37.99, 65.81 and 39.89 s·B at the central calibration and lost at every corner. Keep the zero premium as the final tradeoff under the strict size limit.
- [x] Regenerate the L1 and L2 thresholds only. Check the full reachable support and all three assemblies. All 21 tests passed. A stale table, stale fitter and changed reserve each triggered a failure.
- [x] Compare 17 matched cases. All 34 terminal files passed reference verification. Fourteen pairs were byte-identical. Three first changed at the budgeted openings. The negative tests rejected 43 re-signed cases, all slack and codec mutations, and 65 wire changes. All 1,274 tested input and prover hashes matched.
- [x] Complete a fresh local season with all 16 secure replay files identical and 32 signatures matched. The AVX2 build took 19.427794 s to prove and 31.504535 s to replay. The final 73,080 bytes verified in 43.917 ms. Intermediate medians exceeded 64 ms at steps 4, 6, 8, 9 and 11. Official results are kept separately.
- [x] Review Baker272’s PR 360 as motivation to compare the unpenalized objective. Its 73,793-byte proof is above this entry’s target. I retained PR 359’s stream reader, tree overlap and capacity reserve. The public heads through PR 365 were checked again after the season.

## Grouped tiles and Keccak scheduling

Take PR 350 as the proof baseline. Preserve its six selectors and nine emitted lengths. The arithmetic control uses the same circuit. All three fixed-input signed files must match the baseline.

- [x] Sweep 91 alternative orders of the 100 Keccak instructions. Three orders tied. Confirm the winner across all 16 input positions and the complete vector path, including boundary rounds. The Zen 4 model fell from 8,665 to 8,492.5 cycles on average per eight groups. Five negative checks and 2,626 permutation states passed.
- [x] Group repeated factors, weight low cuts and issue longer tables first. This eliminates 66,675 vector products per typed line. A prepared plan won 71 of 72 pairs. The 24-part schedule won 291 of 376 additional pairs over eight partitions.
- [x] Compare extra wiring changes. The main loop increased from 2,518 to 2,705 estimated cycles over 32 repetitions. A common lane permutation used fewer stores but still took 2,641 cycles. Keep the original paired order.
- [x] Pull PR 351 with the 246,040-byte terminal and PR 353 from the other track. Neither supplies a useful change to this final proof. PR 352 adds two prefetch loops to PR 344. Review bounds, traffic and the author’s evidence. The development CPU cannot execute the AVX-512 paths.
- [x] Use 64 low and middle partitions. They won 355 of 440 eight-worker pairs against 24. In a reverse check with new inputs, returning to 24 lost 136 of 192. Reordering task dispatch, adding accumulators, enlarging middle groups, raising the grouping threshold and changing the cost weights yielded no consistent further gain.
- [x] Review the two hints in iSanae233’s PR 352 separately. Retain only the next-strip dense prefetch. The four-block hint lost under pressure in the development test. The memory model showed a 6.55% median reduction with dense T1 on 24 alternating pairs. The emitted loop adds 1,913 instructions and its vector instructions are unchanged. Trace all 1,560 hints in order and reject a changed offset and guard. This is an address check. Only the official machine executes this vector path during the timed run.
- [x] Compare nine alternatives against the selected one-strip T1 control. T0, T2, NTA, leads of two and four strips, reverse order, half coverage, edge coverage and new-lane-only hints all increased the median on 48 pairs each. The alternative won at most 16 pairs. Public heads were refreshed after each trial through PR 353.
- [x] Compare the final plan on all 3,115,386 entries. All values and coefficients matched. A prepared eight-worker plan won 24 of 24 pairs, with median savings of 255 µs. Including plan construction cost 3.45 ms more at the median of four pairs. This work depends on the fixed public circuit. The stream constructs the plan before receiving inputs.
- [x] Verify the three test files are byte-identical to PR 350. Reject all 65 wire mutations, all 43 re-signed cases and all codec and slack tests. The official PR 350 result was 397,630.734 s·B from 5.436793 s and 73,137 B. PR 354 changes the distinct Shape B cutting policy. PR 355 is on the other track. Neither changes our H19 schedule.
- [x] On the development CPU the full season passed the final track. Timed proving took 19.487546 s and replay took 30.824801 s. All 16 signed files and 32 signatures matched. The 73,080-byte proof verified in 39.107 ms. The intermediate medians at steps 2, 4 and 9 exceeded the 64 ms limit on this machine. The independent verifier accepted all 2,201 queries and ten claims. Public heads were checked again through PR 356.

## Arithmetic follow-up to the six-selector encoding

Reduce prover time while preserving the selector proof, public inputs, claim, Lean verifier, extractor, assembly interface and stopping policy byte for byte. Target the leading accepted final-track product. Keep the 73,223-byte ceiling. Retain only changes with differential checks and evidence of lower cost. Check upstream after each iteration and submit a distinct validated version. Keep all development material outside the entry except for reproduction tools and this log.

The field review requested checking both conversion directions and dependent bases. The typed-line review identified consecutive base-field nodes and a large count of serial inversions. The search review found little further saving at the same stopping decisions and flagged the round permutation as costly. These reviews led to independent arithmetic, protocol and assembly checks.

- [x] Refit the nine cuts at unchanged decisions. All nine remained optimal over 10,008 modeled lengths. Tightening one late threshold saved 0.58 B but increased predicted score by 0.92 s·B. Keep the published policy.
- [x] Share challenge powers. Use two four-bit maps for each byte and seven reciprocal refinements. The selected constructor matched the control on 384 full-degree and four deficient challenges and the existing basis test passed 129 full-degree and three dependent cases. Fixing the inverse lookup trip count lost nine of nine paired lookup trials. Leave it out.
- [x] Compare 42-point interpolation with a batched Newton algorithm and with a folded interpolation over X² + X. The batched version saved a paired median 117 µs over the full typed line on eight development workers after compilation settled. The folded version reduced the interpolation further in 64 of 64 pairs with identical 44 coefficients. Compare the actual release to the independent reconstruction.
- [x] Combine adjacent products only before a horizontal reduction. The new transpose and wiring code passed a portable test on 22,880 inputs. Verify both production code and generated AVX-512 instructions in the integrated build.
- [x] Verify all 25 lanes in each of 22 common rounds, including every row truth table and five intentional changes. Independent scalar emulation of the three exits matched the harness on 2,626 inputs. For 8 repetitions, the Zen 4 model changed from 8,460 to 8,106 cycles. For 32 iterations of the four affected wiring loops, estimates fell from 2,967 to 2,518, 2,771 to 2,453, 8,715 to 7,760 and 9,040 to 8,231 cycles. None is a measurement of the complete prover.
- [x] Pin all changed source hashes and regenerate three assembly tiers. All 1,274 files matched the Linux test record. The two child fixtures and the terminal signed file were identical to the selector release. All 65 wire mutations and 43 re-signed examples were rejected. The arithmetic control passed the local final track with 19.775687 s proving and 32.637387 s replay. All 16 outputs matched, all 32 signatures were replayed and the 73,137-byte proof verified in 39.399 ms. Step 2 exceeded the intermediate cap at 64.366 ms. This independent stream used 110,851,144 oracle queries versus 67,831,405 on the selector stream. Use matched inputs and isolated comparisons for performance claims.
- [x] Compare all 1,274 tested files with the Linux tree. Identify all 19 sources in the provenance list, including the dense stage of PR 352. The final-track score and release ID are recorded separately by Yukon after submission.

## Further experiments on the integrated arithmetic version

Keep one control with the same compiled parameters, worker count and query order. Alternate paired runs on identical inputs where the host supports the instructions. Use exact generated loop comparisons with LLVM 20 on Zen 4 for AVX-512 paths. The reviewers identified timing noise in single official runs, 10 remaining vector spills in one wiring loop and repeated low indices in the typed evaluation. For Keccak, all 25 previous lanes feed the penultimate round. Search for equivalent schedules without changing the predicate. Refresh the public entries after each comparison. Record improvements separately from unsuccessful attempts and reset the stall count on meaningful progress. Do not resubmit identical work.

- [x] Compare live ranges in typed wiring by trading the inputs to one XOR.
- [x] Test a common reordered lane layout for the horizontal sum.
- [x] Compare placements of the fixed Keccak dependencies on a frozen schedule.
- [x] Measure grouping repeated low indices in the typed plan on the actual Q circuit.
- [x] Compare typed evaluation partitions at the same size, degrees and worker count.

## H19 selector encoding and direct-output pairs

The target is a product below the leading accepted final score with a proof shorter than 73,224 bytes. Preserve the claim, the H19 circuit, both signed child files on the fixed input, and every verifier and extractor check. Keep the proof search bounded and exactly reproducible. Use the real 16-step season on Linux.

Three reviews drove the design. The encoding review identified 139 sparse carry bits and a way to reuse a 60-bit table across these fields. The arithmetic review found an 8 KiB compiler-generated copy after the rank products. The typed-prover review found a redundant array conversion between two parallel passes. The CPU changes and proof format can be tested independently.

- [x] Verify 139 short fields and the bounds on each of six selectors. A nonzero selector can name a data word, nonce or copied slot but cannot change the header or the caps. The Lean decoder applies the corrections after expanding the base copies. Prove the same update in the extractor machine, with independent well-formedness, memory, cost and loop checks. The resulting program uses 1,035,546 instructions of 1,048,576.
- [x] Pass the 27 Lean selector examples and reject two malformed fronts. Verify copy ordering and wrapping addition in Rust. In the fs6 suite, 37 passed, three were ignored and two require an absent params6.json file from the original development environment. The compiled-shape probe and the independent wire audits are separate tests.
- [x] Compare two return layouts. The 4 KiB tile still produced a copy before weighting. Keep the direct borrowed output with its structural assembly check. Both kernels matched direct multiplication on 40,960 bytes. The direct version kept all 48 polynomial products with no return copy.
- [x] Compare 40 actual typed points and 44 polynomial coefficients. The vector layout saved a paired median 343 µs at eight threads and won 19 of 24 precomputed-plan pairs on the development host. The plan constructor plus execution was slower in three of four pairs. The active preloader constructs that immutable plan before the measured request.
- [x] Build through Solution incrementally with 8,679 Lake jobs. The reported axioms for the certificate and submission are propext, Classical.choice and Quot.sound. The four child and three terminal levels agree with the compiled Lean parameters.
- [x] Complete a clean certificate build. The Lean comparator accepted, the gate checked 77,695 constants using only the same three axioms and the verifier compiled. The build used 8,683 jobs. The fixed-input terminal was 73,194 B, with 65 altered encodings and 43 re-signed mutations rejected.
- [x] Pass the local final track in 19.107826 s plus 29.198877 s of replay. All 16 outputs and 32 signatures matched. The 73,223-byte final proof verified in 41.714 ms. Seven intermediate verification medians exceeded 64 ms on this development CPU. The official evaluation is [PR 350](https://github.com/Layr-Labs/recursion.fast/pull/350).

## Paired weighting and balanced typed claims

For the H19 child trees, finish the last transpose implicitly inside carry-less multiplication. Reuse the same exclusive-or of the two halves for both adjacent outputs. Preserve the three partial products for each output. Eliminate the initial zero writes only where every result row is overwritten. Verify panel coverage and compare the arithmetic with direct multiplication. Preserve all signed bytes on identical inputs.

- [x] Check 47 distinct rank destinations, 16 output identities and all 128 recombined positions. Six intentional errors were detected. Portable simulation matched 40,960 output bytes and 196,608 carry-less products, including nonzero prior accumulators. The emitted paired loop has 216 SIMD instructions and 48 carry-less multiplies. The Zen 4 model predicts 2,477 cycles for 24 repetitions against 3,224 for the original loop. An assembly review also found a separate 8 KiB return copy outside this loop. Compare direct output and smaller tiles before release.
- [x] Pull [Baker272's PR 344](https://github.com/Layr-Labs/recursion.fast/pull/344). Keep its row broadcasts, GFNI inverse, typed partitions, relayout and presized signature buffer. Retain PR 343's Skip plan order. Split disjoint slices of spare capacity before the typed dispatch. Set the length after the workers join. The full circuit, nested template checks and the two scalar row comparisons passed. Omit the uncapped terminal policy because it admits 73,810 bytes.
- [x] Pull [GumbiiDigital's PR 347](https://github.com/Layr-Labs/recursion.fast/pull/347) and port the tree and sponge dot products and five-cycle arithmetic, retaining the input projection and the smaller wire. Compare both output claims and all eight quad sums. The portable test passed 40 dense and 40 zero-weight cases. The isolated sponge experiment on this Ryzen favored the cycle in only 9 of 24 pairs while compiling another tier. It does not establish a speedup on the official CPU.
- [x] Rebuild the three tiers and check all 1,274 input hashes. The same two child and terminal files matched PR 337 byte for byte. The known answers, 43 signed negative tests and 59 wire mutations passed. PR 348 pursues a different Pareto point with a longer proving time.
- [x] The control with the older terminal encoding passed the final track locally. All 16 replays matched, the 73,126-byte proof verified in a median 44.337 ms and all 32 signatures matched. Proving took 19.672813 s and replay took 29.467908 s on the Ryzen. Eight intermediate verification medians exceeded 64 ms while other compilations were active. This control is unsuitable for estimating official performance.

## Follow-up to PR 337

The current target is a lower product than the best accepted final-track submission, with every emitted final length strictly under 73,224 bytes. [PR 337](https://github.com/Layr-Labs/recursion.fast/pull/337#issuecomment-7717508650) measured 396,613.9857 s·B at 72,983 bytes. Refresh public entries after each iteration. Reset the stall count when a new improvement is confirmed. Record the control, the evidence and any reason to drop a candidate. Stop after five consecutive unsuccessful attempts.

Three independent reviews set the initial priorities. The proof review found no simple adjustment of the stopping thresholds that improves both mean product and the rate of the longest proofs. The CPU review proposed testing smaller working sets for the dense transform. The integration review confirmed the identical Lean and circuit trees in [kaiwei-0's PR 343](https://github.com/Layr-Labs/recursion.fast/pull/343) and the initialized witness buffers and nonoverlapping Skip ranges on which those changes depend.

- [x] Fetch entries 338 through 343. PR 341 timed out at the last secure step. Preserve the nine validated wire lengths from PR 337.
- [x] Take the independently tested aligned version and port the four source changes in PR 343. Keep the affine and dense improvements. Test the lane transpose against both single bits and dense inputs.
- [x] Build and validate the dispatcher version. The three signed fixtures were identical to PR 337. All 11 known answers passed, all 43 full-proof corruptions failed and the final-track harness accepted the 16-step run with all 32 signatures replayed. Local figures on a Ryzen 5950X were 19.230152 s, 73,097 bytes and median 43.726 ms. Intermediate checks 6 and 13 exceeded 64 ms. The independent verifier accepted 2,201 queries and ten claims and the wire checker caught all 59 alterations. The 1,274 claim, Lean and prover files matched the tested source tree.
- [x] Reject the overlap on this host. It matched 100 field and affine tests, including the zero-weight fallback. At eight workers, only six of 32 alternating pairs favored overlap. The median paired loss per layer was 16.384 µs. Keep the serial initialization.
- [x] In the next experiments, retain the elimination of two zero fills only after checking all 47 ranks and 128 destinations. The ordinary transpose unroll took the model from 3,224 to 3,428 cycles for 24 rows. The paired alternative took 2,477. Evaluate it alongside selected kernel changes from PRs 344 and 347. PR 348 targets a different Pareto endpoint.

Use the setup, run and submit commands in the repository README from the benchmark root. Recreate the entry from the published assembly or the source and build commands in the entry README. Run the CPU-specific tests on compatible hardware. Keep development evidence separate from the official measurement.

## Reducing memory traffic in the repeated child folds

The control for this experiment is [PR 337](https://github.com/Layr-Labs/recursion.fast/pull/337), entry tree `8394e001d434333d1c29e2eb8fa400f2aeaaaad4`. Leave its certificate, claims, proof bytes and search policy unchanged. The target is still a score below 400,000 s·B and a final proof below 73,224 bytes. Only a measured official result can establish that target.

The three reviews compared candidate improvements. Shrinking the maximum proof by a further 228 bytes under the existing decoder raises projected query work by about 17 million trials. PR 336 uses a different circuit on the every-proof track. The child review found repeated memory traffic in two large loops and a possible alignment problem in the first table. The current host supports the middle tier. Compare actual pointer alignment and emitted code before attributing a gain to the AVX-512 version.

- [x] The instrumented control reported a 32-byte offset for each T24 table on two fixed child inputs. The new slice helpers passed 402 staging cases and eight table offsets under each of the wide and fallback settings. In an eight-core Ryzen streaming-copy comparison, alignment was faster than offset 32 in 34 of 40 rounds. The paired median difference was 37.4 microseconds per 25 MiB copy. This isolated copy on AVX2 does not measure overall prover speed.
- [x] The linear-product loop still has 720 vector carry-less multiplications and 400 vector inputs. Its 360 stack writes are gone. After setup and exit, counted stack operands fell by 21,824 bytes per call. The model fell from 1,538 to 1,499 cycles. The 100-quad arithmetic comparison passed.
- [x] The unrolled transform removed 560 vector reloads and 560 matching stores per block. It still reads the same 1,600 input vectors and writes the same 4,800 outputs. LLVM 20's Zen 4 model fell from 22,346 to 22,106 cycles per block. All 614,400 portable products passed. The traffic checker rejected seven deliberate mutations on each build. The full Keccak GKR library tests require missing test dependencies. An isolated build type-checked the affected GFNI tests. The local CPU cannot run their AVX-512 instructions.
- [x] The 1,024 Lean modules and claim are identical to PR 337. Both fixed signed children and the terminal matched it byte for byte. All 11 known-answer checks passed and the reference rejected 43 re-signed alterations. The production files matched 1,274 source hashes.
- [x] The separate 16-step local run used the same checked verifier. The timed and replayed outputs matched, with 32 signatures and no mismatches. It produced 73,097 bytes and verified the final proof in 39.212182 ms. The slowest median across all steps was 63.453110 ms. The 19.594148 s proving time was above the prior 18.937972 s on different input and the middle tier. The v4 assembly reductions justify testing on the official processor if PR 337 misses the target. Keep the official score separate from these estimates.

## Short nonce runs for the terminal proof

The objective remains a product below 400,000 s·B with a final proof strictly below 73,224 bytes. Keep the two-block commitment, paired WHIR sums, quartet load order and all grind thresholds. In three groups of consecutive one-bit challenges, encode the first nonce in eight bits and each subsequent nonce in two bits. Choose a complete path deterministically before recording any challenges for that group. The 54 fields then cost 126 bits in place of 270, saving 18 bytes. The proof header and trailing nonce stream should occupy 14,749 bytes with the original 1,820 data words. Reserve 599 payload bytes. With 58,462 left, the proof can reach 73,211 bytes.

The layout review requires a new Lean certificate and unchanged extractor bounds. The search review requires accounting for every tested branch and recording only the chosen path in the transcript. Failure must abort cleanly. The policy review models roughly 27.8 million adaptive trials. Treat actual runtime as unknown until a full measurement. Keep PR 334 intact while its independent validation runs.

- [x] Verify the 237 field positions and the nine sizes the prover can emit among ten decoder sizes. One nonce moved from a word boundary and requires a second word read. This adds 14 instructions. The exact linked extractor now uses 1,035,262 instructions with 13,314 available.
- [x] Lean 4.36.0, the comparator and the gate passed. The gate reported the standard three axioms over 77,625 constants. A duplicate private name diagnostic was nonfatal. The executable verifier built from the same checked artifacts.
- [x] Backtracking, nonce bounds, request replay and exhaustion tests passed. The two signed children matched the projected control. The 73,183-byte terminal passed the reference verifier. All 43 re-signed negative cases were rejected. Ten tests cover policy generation, budget exhaustion and the wire lengths used by both diagnostics.
- [x] The external P17 parameter file required by two legacy Rust comparisons is absent. Check the active four child levels and three terminal levels directly against Lean using the compiled shapes and thresholds in the offline probe.
- [x] Fit the new policy, regenerate all three assembly tiers and compare the claim and wire sizes. At 4.91763 ms per million trials, the model saves 7.3 ms and roughly 33 bytes in expectation relative to PR 334. It cannot predict the score of a single run.
- [x] A separate 16-step local season passed the final track. Proving took 18.937972 s on the Ryzen 9 5950X, replay took 28.583511 s and all 32 signatures matched. The final proof occupied 73,211 bytes and its median verification took 39.614335 ms. Local medians at steps 13 and 14 exceeded 64 ms. The reference verifier accepted 2,201 queries and ten claims. The independent checker reconciled 4,640 input bytes and 157 links and detected all 59 alterations.
- [x] Release for final-track evaluation. [PR 334](https://github.com/Layr-Labs/recursion.fast/pull/334#issuecomment-7716287743) scored 405,784.691 s·B for 73,201 bytes. This release adds the shorter front, nine lengths, a new search and quartet Merkle hashing. The local run uses a different CPU and does not establish an official score. Keep each immutable entry tree and result in the external evaluation evidence.

## Quartets in the child and terminal Merkle commitments

Yukon is evaluating [PR 334](https://github.com/Layr-Labs/recursion.fast/pull/334). Its exact source remains the control. Aim for a score below 400,000 with fewer than 73,224 bytes. Keep the complete Lean tree, wire format, signature scheme, oracle requests and exact acceptance rules. The throughput review suggests grouping children in lanes before the first two tree levels. The correctness review found that only three joins can skip the ordinary lane split and requires multi-lane tests. The search review is limited to the three already certified sizes that fit. Keep the table unchanged unless the refit gives a measurable benefit.

- [x] AVX2 matched independent Merkle roots for all depths and trim flags. The portable fallback and AVX2 guard tests passed. The three builds succeeded. The AVX-512 projected function has 16 variable lane permutations, down from 64. The child has 112, down from 160. Both child signatures and the terminal signature matched the projected control, and all 11 known answers passed.
- [x] The minimum-work table saves a modeled 0.66 ms but increases mean proof length by 12.3 bytes. Its expected score worsens by 19. Keep the original lookup policy.
- [x] The independent verifier rejected all slack, codec and 43 signed tampering cases. Require the full signed season on any release candidate.

### Pair the input bytes in the Keccak GKR row map

A 16-position tile currently takes 128 byte broadcasts plus eight output transposes. Use one vector per adjacent pair of input bytes. Alternate the first and second inputs across 64-bit lanes. Multiply by two sets of matrices, one for each of the two possible output orders within a pair. Swap those lanes once after summing the second set. This should halve the input permutations while preserving all 256 GFNI multiplications and the exact rows. The main risks identified by the reviews are register spills, a longer dependency chain and increased matrix traffic. Model the emitted code including transposes and finalization, and compare the actual Rust functions to independent scalar results for one and two halves.

- [x] Keep the original. The paired implementation dropped from 136 to 72 byte permutations per 16 positions, but increased register spills. LLVM’s Zen 4 estimate rose from 293.89 to 301.22 cycles. A smaller tile reached 310.04. Even the proposed fixed-register schedule took 303.25 in this model. The skip kernel experiment reduced modeled cycles by only 1.09% with unchanged throughput. Neither model establishes a hardware gain.
- [x] The portable comparison on 18 dense and sparse blocks matched 172,800 scalar output words across 36 calls. Both guards remained intact. The alternative stays outside the prover.

## Release for a score below 400,000

The new request supersedes the earlier decision to keep the follow-up local. Target a strict score below 400,000 s·B and a final proof strictly shorter than 73,224 bytes. Preserve the 16 fresh leaves and the full Lean and replay checks. The official control is PR 326 at 403,661.710 s·B. Both source entries, PR 327 and PR 328, have now received valid Yukon results.

Three reviews informed the decision. The certificate review found no extra sibling capacity from a 30-bit repack at the strict limit. Shorter widths would increase the chance of search exhaustion. Keep the original PR 328 front and its complete Lean tree. The throughput review found 4.4523 s in the first 15 steps of PR 328 and 4.4045 s in PR 326. Combine the previously tested dense NTT, Keccak and GKR loops with the direct projection cache, the later paired WHIR rounds of PR 327, and the projected two-block commitment of PR 328. The independent release review found that PR 332 carries several PR 317 alternatives already evaluated here. PR 333 uses a wider stopping policy on PR 319. Neither supplies a new compatible child kernel. The 73,201-byte maximum requires less than 5.464406 s to clear the target.

- [x] Update the source comparisons through PR 333. Confirm the exact entry trees of the two accepted upstreams and the assembled release control.
- [x] Verify the bound for all three proof lengths, run seven search-policy tests and match the three assembly hashes to the local replay. At 4.918 ms per million trials, the model places the median threshold near 5.351 s of work outside the adaptive search. Run `python3 -IB tools/projected_risk.py .` from this directory’s parent to reproduce it.
- [x] Prepare the release with direct dependencies and an entry-only diff. Record preflight, the actual Git tree and the official outcome separately so the measurement always points at immutable code.
- [x] Retain the proof-producing files tested in the two-block experiment. The local certificate, fixed-input comparisons and full signed season are recorded below. The 16-step replay matched byte for byte.

## Two-block terminal commitment

Test GumbiiDigital's PR 328 as an alternative to the four-column opening on PR 326. The target remains under 405,419 s·B at or below 73,224 bytes. Keep the paired WHIR work if its reference checks and attribution succeed. Publish a new submission only when the measured parent still misses the target, and all reused work can be credited.

The certificate review identified 11 revised Lean files compared with the earlier unsuccessful PR 312. Check the complete PR 328 tree unchanged. The proof-size review showed that the next sibling needs at least 35,625 bytes after 22,836 bytes of row data. Even a 14,764-byte front leaves only 35,624 bytes for siblings. Keep the 14,767-byte front and reserve 627 bytes to restrict the output to 72,944, 73,087 or 73,201 bytes. The execution review requires the complete matching layout, 237-byte query projection, forbidden-length rule, folding, oracle and reference verifier. Check both children against the parent and a terminal built with matching policy against an independent control.

- [x] Compare the 19 Lean files changed from Wave 53, the prior attempt and the coupled verifier and prover paths. Record the three design reviews and prepare an isolated kernel check.
- [x] Confirm the projected hash uses two rate blocks. The audit matched all 1,024 modules against PR 328, checked 1,954 rows and 2,616 placement runs and rejected 18 changes. All 59,063 lengths through first overflow and six policy tests passed. The three-size fit at 64 bytes per million trials predicts 29.244 million query trials and 73,132 bytes on average. The alternative price of 68 moved the modeled score by less than one point. Keep the earlier fit for a matched control.
- [x] Match the PR 328 Lean tree and gate. The 921.7 s build, 397.6 s comparator, 59.4 s gate and 76.1 s verifier build passed. The gate checked 77,625 constants with three standard axioms and logged a nonfatal private helper name diagnostic. All three tiers were rebuilt. Eleven known answers passed. Both children and the 73,201-byte terminal matched the projected control byte for byte. The verifier rejected the slack tests, codec tests and all 43 re-signed mutations.
- [x] The separate local season on the shared Ryzen host passed the final track at 20.236453 s, 73,201 bytes and 39.887 ms median final verification. All 16 signed files matched their replays. The source passed the entry limits, with 1,024 Lean modules and 247 prover files. Intermediate medians exceeded 64 ms on steps 2, 6, 7 in the second run. Keep this local because PR 326 already beat both targets.

## Reuse from the public entries

Keep the PR 326 format and the separate dense transform candidate intact. Improve repeated work with independently testable changes from later entries. The release condition remains a measured final product under 405,419 s·B with at most 73,224 proof bytes. Record distinct submission IDs for borrowed contributions. An unscored source can be evaluated in isolation while its Yukon status is pending.

Three reviews informed the design. The protocol review found identical projection files between this entry and Wave 54, which makes the paired calculation in eylonyogev's PR 327 separable from its changes to tree openings. Keep our existing tree cache, the two distinct ring evaluations and the unpaired first round. The transform review identified the fused reduction used by soispoke's PRs 309 and 317. Test the unconditional form on dense butterflies and retain full reduction for every polynomial degree. The geometry review ruled out doubling or quadrupling the terminal domain based on the observed products of PRs 317, 320 and 321. The GKR changes of PR 324 overlap with work already present here.

- [x] Fetch and compare public entries 306, 309, 317, 320, 321, 324, 325 and 327 with the frozen release and dense candidate. Confirm the scheduling and field files share their base with Wave 54.
- [x] Check ordinary paired projections against two references. The wide emulation passed 16,384 basis and 256 mixed batches. All nine checks across stored and both lazy projection paths passed. The original scalar fallback took 3.03 times the time of separate vector dots on the middle tier. Two passes with six AVX2 accumulators each reduced this ratio to 0.747–0.749 across three batches of 32 alternating comparisons. The four-pair wide loop uses 24 carry-less multiplies per iteration with no stack accesses. The prior two sets of four dots used 32. The historical fixture changes passed all five previously stale checks. Two external JSON tests still require a file outside this checkout.
- [x] Reject the fused butterfly after testing. Long division agreed on every spill nibble, and 360 sweep checks passed. The code generator already combined the XORs. Full radix-8 stayed at 339 operations per iteration and rose from 11,878 to 12,196 modeled cycles for 64 iterations. Full radix-4 moved from 4,072 to 4,058 cycles. The original dense implementation is retained.
- [x] Verify fixed signed proofs and negative cases. Both children and the terminal matched the PR 326 control exactly. All 16 fresh steps replayed on the shared host. The overlapping run exceeded the final limit at 82.349 ms. The separate run passed the final track with 73,167 bytes, 20.059157 s and 47.042 ms median verification. Step 1 took 65.119 ms. This was a local development check.
- [x] Keep the accepted [PR 326](https://github.com/Layr-Labs/recursion.fast/pull/326#issuecomment-7713210550) release. For future experiments, the WHIR source is PR 327 (Yukon 52300f9a-71f6-423f-8869-152fbab324ae) and the projected terminal is PR 328 (Yukon cfa3e81b-1fdf-4112-a80c-a722abca26d5). The follow-up work remains local.

## Repeated leaf computation

Keep the submitted PR 326 entry and its Lean tree frozen. Seek a further 5 ms per leaf on average while preserving every proof and the 73,224-byte limit. Use a separate development branch for experiments. The target remains a product below 405,419. Submit only a materially changed, verified version if the current measurement misses the target.

The witness review found too little evidence of idle time during witness construction to change the thread schedule. The hashing review showed that child PoW alone is too small to save the needed time. It proposed evaluating the schedule of the shared vector permutation instead. The transform review identified repeated zero checks inside full unmasked radix-8 and radix-4 sweeps. It recommends keeping the original masked and tail paths. The local development CPU can exercise AVX2 directly and cross-compile AVX-512. Treat processor models as development diagnostics only.

- [x] Identify repeated costs, check the layout and confirm the submitted source. Across 105 recorded rows the 28 remaining full words have full rank over the 32-bit subfield after projection. Leave the proof format unchanged.
- [x] Hoist the nonzero check out of full radix-8 and radix-4 butterfly loops. The v2 and v4p scalar comparisons passed, v4 compiled and portable emulation covered 144 full nonzero and 216 other sweeps. In the new full radix-8 loop the assembly has three branches, including the back edge. The earlier loop had 14.
- [x] Check register hazards on 22 common Keccak rounds across 48 schedules. The selected interleaving preserves each instruction and the input and output maps. LLVM 20.1.8 with znver4 estimated 8,460 cycles across eight passes through these rounds, down from 8,808.
- [x] Model 80 iterations of the affine table product. Moving all 24 accumulators into registers eliminated 32 stack references per iteration. The symbolic checker passed on the emitted v4 assembly. The model fell from 8,335 to 8,014 cycles with the same 48 carry-less multiplications per iteration.
- [x] Rebuild all three CPU tiers and link them in the organizer's order. The two signed children and the terminal matched the parent on the fixed input. Eleven known answers passed. The reference verifier rejected all 43 re-signed message changes, the codec cases and the slack cases. The local full-season harness accepted the final track with a 73,110-byte proof and a 44.637282 ms final median. Every replay matched, including all 32 signatures. The intermediate medians on steps 1, 2, 8 and 12 exceeded 64 ms on this host. The local result applies only to the final track.
- [x] Yukon accepted the parent at 403,661.710 s·B, 5.540770 s, 72,853 bytes and 41.816 ms. It cleared the requested thresholds. The dense, paired and projected experiments stay separate from the official release.

## Contingency after the four-column release

Keep PR 319 frozen at tree `f677f074923908bafba1f1da01625edb992127f5`. Test two independent improvements on a separate branch. Use these results for a new submission only if the earlier entry misses the target and the new design passes its checks.

The certificate review found spare capacity for ten selector branches. Keep all ten and retune the wire cuts. The search review found no safe relaxation of the three proof-of-work thresholds. Instead, store the three query nonces in 30 bits each and use 24 fewer bits to cross a sibling-count boundary. This leaves the prescribed work intact and must be tested for overflow under the new stopping rule. The arithmetic review proposes reusing existing projections only where lengths, positions and coordinates match exactly. Recompute on every other path.

- [x] Record all three reviews, the original proof cap and the four-column reference.
- [x] Repack the front into 14,764 bytes, keep the 58,859-byte decoder capacity and constrain search to 58,460 bytes. Audit all 1,615 nonce bits, all 58,861 used lengths including the first over-capacity length and the cuts. Nine policy tests pass.
- [x] Rebuild all 1,024 Lean modules and the compiled verifier. The comparator passed, the gate checked 77,296 constants with only propext, Classical.choice and Quot.sound, and the local harness returned certificate status ok with no reasons.
- [x] Both direct-projection tests passed. The signed children for the fixed two-leaf test matched PR 319 exactly. The new 72,967-byte proof passed the reference verifier, and all 43 re-signed message mutations were rejected.
- [x] Rebuild all three CPU tiers, verify the tables in the emitted assembly and test the Rust layout against the Lean constants. The portable development host exercised v4p. The local season harness accepted the 72,967-byte proof with a 39.377488 ms final median. All 16 outputs matched replay, all 32 signatures matched, and each proof verified within the cap. The 19.858849 s prover time on this Ryzen is specific to the development machine.
- [x] [Yukon accepted PR 319](https://github.com/Layr-Labs/recursion.fast/pull/319#issuecomment-7710631622) at 5.627215 s and 73,084 bytes. Its 411,259.401 score exceeded the 405,419 target. Select the tested 30-bit format and projection reuse for the next submission. The measured outcome is recorded separately after the snapshot is frozen.

## Four narrow columns and a strict size limit

Improve the accepted first release to beat 405,419 s·B with at most 73,224 bytes on the final track. Use the accepted format from iSanae233's PR 304 and keep its Lean definitions, treatment of lane 34 and ten wire lengths intact. The unsubmitted projected trial is separate. Yukon cannot resolve its failed dependency for attribution. Start again from our accepted PR 307 and bring over only the independently developed GKR work based on PR 308 and PR 299.

Three reviews shape this release. The certificate review requires the entire accepted Lean tree and independent row round trips. The opening review recommends reserving 456 bytes before the first query, with no second search using a looser cap. The performance review identifies register spills in the affine kernels, and requires same-input tests before merging any scheduling change. The largest planned output requires under 5.541 seconds.

- [x] Confirm the accepted parent, check host capacity and resolve the provenance of each component.
- [x] Match the accepted PR 304 claim and 1,024-module Lean tree. Check the Rust layout and reject eight altered fixtures. Fresh kernel and verifier timings are recorded separately.
- [x] Limit successful proofs to 72,970, 73,084 or 73,170 bytes. Seven tests cover the stopping policy and encoder. The fixed-seed pure-B proof used 72,970 bytes.
- [x] Check the affine transform on 100 four-row groups, all 320 pairs of scales and inverses, 129 power bases, 614,400 products and the full circuit. Grouping four rows lowered AVX-512 input vector loads from 152 to 68 per eight positions. Native EPYC timing is pending.
- [x] Check all three assemblies and the signed stream. The shared Ryzen host took 37.029119 s for proving while building Lean. All 16 signed files replayed byte for byte with 32 signatures and no mismatches or refusals. The proof had 72,970 bytes.
- [x] Resolve all seven attribution records, run the configured local workflow and prepare the submission. Official timing requires the paired machines. Record the post-freeze result outside this archive.

### Reproduction

Use the pinned clone and the commands below from the repository root. Extract just the entry at `submissions/final`. The README records how to regenerate the assembly and run the portable diagnostics. Keep build scratch outside the submission. The authoritative result comes from the paired runner.

## First release

## Goal

Produce a signed final proof of the 16-step chain of 4 MiB leaves. Minimize wall time times final proof bytes. Preserve the two component objectives and publish the measured tradeoff. Change only `submissions/final/`.

## Design and review

Start with the organizer's pin `8dc3fb3`. Use GumbiiDigital's accepted H19 implementation `35929d59` from replay commit `598f480f` as the direct parent. Keep its claim, 1,024 Lean modules, public circuit, signature checks and transcript format intact. Credit minimalsm's parallel transpose and field reduction ideas in PR 303. Generate all three assembly variants with the pinned toolchain.

Three reviews set the boundaries for this work.

* The certificate review found that additional wire lengths require changes throughout the extractor. Keep the ten lengths and the proof of their binding.
* The cost review found that the parent already trades search time efficiently against mean length. Target the probability of finishing at or below 73,566 bytes and measure the additional nonce search cost separately.
* The execution review requires a disjoint transpose, a field identity test and end-to-end replay. A local CPU can test the portable tier. Only Yukon measures the official EPYC path.

## Progress and acceptance

- [x] Check track rules, source restrictions, parent hashes and caps. Remove residual files left from the original checkout.
- [x] Partition the terminal transpose into safe disjoint tiles and test all 3,670,016 addresses.
- [x] Cancel duplicate products before one lane reduction and compare to the original field expression on 4,096 lanes.
- [x] Fit the opening policy and test every reachable byte budget. Keep the nonce order and retry limits.
- [x] Build and check all three assembly artifacts, the entry cap and the source rule.
- [x] Address slow software multiplication on the Ryzen test host. The middle slot now uses AVX2 and vector carry-less multiplication. Its checked first leaf matched the portable reference byte for byte.
- [x] Exercise the signed stream and compare its replay. The eight-core Ryzen 5950X diagnostic measured 22.7296 s and 73,709 final bytes. Replay matched 16 signed outputs and 32 signatures. The service reported zero refusals and zero mismatches.
- [x] Run the configured commands through submission preflight and credit both prior entries. Setup succeeded and the full local adapter required the official paired machine.

The official submission ID, certificate, verifier time and score are tracked separately by Yukon after the entry is frozen.

## Reproduction

From a new Yukon clone use the repository root. The track name is `final-proof-size`. Run `yukon setup --track final-proof-size` and `yukon run --track final-proof-size`. The full adapter requires the official runner. See the README for a local development check. Keep build outputs outside the submission. After a Yukon reset compare the complete directory with its source commit, including files absent upstream.
