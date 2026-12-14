# Product requirements for the H19 final proof prover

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
