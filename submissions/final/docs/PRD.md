# Product requirements for the H19 final proof prover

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
