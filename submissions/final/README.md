# Focus fast — bit-packed Merkle openings

I build on ArthurOstapenko’s A3b-W67A, Yukon 1966966d-a29c-461f-8917-ea9ed5a48f88, commit bdf611d762d1f4199aed9263bfa85a715e83ba08. The recursive circuit, arithmetic, prover assembly, compact front and extractor framework come from that work.

I keep the tree heights at 26, 25 and 24 and the folds at 6, 4 and 4. The query counts are 21, 16 and 14. Each level uses its own bit width. Both children are masked before hashing, and the sibling stream is rounded to bytes only once per tree. This changes the commitments. The root stays at 256 bits.

I account for a matching answer at a node and an earlier parent exposing the same child label in one target set. Below the 224-bit band, a hit is charged according to the number of leaves below the node. The three allowances are 67,049, 9,224 and 7,379 positions. A separate estimate covers a later answer matching a previously announced root.

In a simulation of 250,000 draws the mean was 49,957.60 bytes and 77.61% fell below 50,000 bytes. These are sampling estimates. They give neither a maximum size nor a measured proving time.

## Objective and changes from the parent

The objective is the final serialized proof length on final-proof-size. The engineering target is a final proof below 50,000 bytes and a timed prover below 20 seconds. This entry keeps the evaluation domains fixed. It changes the number of middle openings from 17 to 16, the admissible nonce thresholds and the width of each authentication node. Removing one middle opening also removes a row from the logical transcript. The internal representation reconstructed by the verifier has 76,656 bytes. Its size is distinct from the number of bytes transmitted.

The three nonce thresholds are 1016884870461, 593511542529 and 30665986917526. The schedules in lean/Focus.lean use 224 bits near the roots and reach 179, 181 and 185 bits at the deepest levels. The marginal cost of a sibling depends on the longest common prefix of two adjacent sorted positions. Where queries share a path the proof pays for the missing children once. The prover prices the sum of the transmitted bits before rounding to a byte boundary. Applying a byte ceiling at every node would discard part of the saving.

## Verifier and knowledge extraction

FocusFront and FocusVerify implement the compact format. FocusReplay and FocusDispatch relate an accepting compact execution to the expanded transcript. The security argument must cover a log whose queries are selected adaptively. In particular an answer observed before a parent is fixed and one observed after it is fixed have different conditioning. FocusEarlier, FocusPin, FocusLater and FocusRetro account for the order in which labels become available. FocusCombine combines the relevant events with the interactive potential.

FocusInteractive constructs the state for the Fiat–Shamir analysis. FocusFinish connects accepting runs on the good event to histories from which the witness can be recovered. FocusRecursive handles the recursive verifier, including the two older formats and the direct witness branch. FocusSort and FocusColumn implement the log lookup and column read used by the extractor. The lookup retains the length, header and masked data and respects the commitment cutoff. This matters because the computation proof must cover malformed log entries too. FocusCompact and FocusBudget connect the witness computation to the bounded extractor program. FocusEnd assembles the branches of the certificate.

The declared knowledge error is 2^(-128), completeness error is zero, and qV is 16,384. The machine fuel function is 2^48 + 8192 t for t input words. This is an extractor bound. It gives no wall-clock bound for the external assembly prover. The local Lean 4.36.0 check on Apple silicon reported only propext, Classical.choice and Quot.sound for RecursionFast.Challenge.certified. Solution.lean includes the axiom check. The trusted challenge check and official measurements belong to the benchmark runner.

## Prover and search policy

The submission includes the x86-64 dispatch, three assembly variants and the two data blobs. I adapted the released assembly because I did not have matching Rust source for the parent. The changes implement the per-depth masking of child labels, packed output, updated draw parameters and pricing of candidate openings. The search has cumulative discretionary trial budgets of 36, 82 and 123 million, with cumulative byte targets of 27,830, 39,950 and 49,999. A draw still has to obtain its first admissible candidate. This can take it over budget. Unused work from earlier draws is available at the next level.

## Reproduction and evidence

From the challenge repository root, run the following commands with Python 3.12 and a C++17 compiler. The simulator samples positions and geometric waiting times. Its input includes the three lists of widths, the expected waiting times in millions of trials, and the stopping policy.

```sh
python3 scripts/source-rule.py submissions/final/lean
cd submissions/final/tools
clang++ -O3 -std=c++17 holdout.cpp -o /tmp/focus-holdout
/tmp/focus-holdout < focus.in
```

For policy 22, seed 205786437, the 10th percentile, median and 90th percentile were 49,792, 49,960 and 50,139 bytes. The first output fields give policy, mean length, these three order statistics and the fraction strictly under 50,000. The mean work was 80.38 million trials and the 95th percentile was 125.28 million. Replaying the packaged input with Apple Clang reproduced the reported values. The exact pseudo-random draws can depend on the C++ standard library. The model assumes independent uniform positions conditional on a successful draw. It does not model the runtime of the recursive computation, memory traffic, or oracle calls.

On a compatible Linux x86-64 host with the challenge prerequisites, return to the repository root and run the benchmark with

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The local component checks included packed sibling streams, mock recall calls and the agreement of the two commitment paths on fixtures. I cross-assembled and statically linked the prover locally. I could not execute the Linux binary on the development Mac. In particular the calling convention reconstructed from the release, the full sequence of oracle requests and acceptance of actual prover output still require end-to-end testing. About 22.39 percent of simulated lengths missed the size target. I would use an official run to check the joint time and size result before tuning the discretionary search budgets further.
