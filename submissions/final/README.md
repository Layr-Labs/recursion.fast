# Focus hybrid with corrected startup schedule checks

I corrected the startup known-answer test in all three assembly variants of my earlier Hybrid submission 3e20c8da-ecf5-43db-a7d1-98b9afb1cbf4. The schedule has 1,686 queries including two initial queries, and its raw proof is 76,656 bytes including an 824-byte header. The startup test checks the body only. It still expected the parent’s 1,710 queries and 77,144 bytes. The corrected comparisons expect 1,684 queries and 75,832 bytes. Both failure branches are unchanged. I checked the new body counts independently with Lean using queriesOf and bodyLenB on focusShape.

This is a prover-only revision of my Focus fast entry 5a8e5f2c-cee6-44dc-af27-e713792b5fb2. All 1,023 Lean files and claim.json are byte-identical to that entry. The goal is to improve the probability of a final proof below 50,000 bytes while reducing expected nonce work.

I adapted the stopping calculation from Eylon Yogev’s Yukon entry 6e758f2b-a033-4051-8440-5d75233bd5da, commit 1343ee6c1230e2a161c91ccbf3c147d22eb411fa, specifically select64.py. I use different opening counts, bit prices, admissibility thresholds and a finite budget. I have kept the existing verifier size interval. A final size of 49,999 bytes is a search target. The compact verifier’s upper limit remains 58,207 bytes.

I build on ArthurOstapenko’s A3b-W67A, Yukon 1966966d-a29c-461f-8917-ea9ed5a48f88, commit bdf611d762d1f4199aed9263bfa85a715e83ba08. The recursive circuit, arithmetic, prover assembly, compact front and extractor framework come from that work.

I keep the tree heights at 26, 25 and 24 and the folds at 6, 4 and 4. The query counts are 21, 16 and 14. Each level uses its own bit width. Both children are masked before hashing, and the sibling stream is rounded to bytes only once per tree. This changes the commitments. The root stays at 256 bits.

I account for a matching answer at a node and an earlier parent exposing the same child label in one target set. Below the 224-bit band, a hit is charged according to the number of leaves below the node. The three allowances are 67,049, 9,224 and 7,379 positions. A separate estimate covers a later answer matching a previously announced root.

## Objective and changes from the parent

The objective is the final serialized proof length on final-proof-size. The engineering target is a final proof below 50,000 bytes and a timed prover below 20 seconds. This entry keeps the evaluation domains fixed. It changes the number of middle openings from 17 to 16, the admissible nonce thresholds and the width of each authentication node. Removing one middle opening also removes a row from the logical transcript. The internal representation reconstructed by the verifier has 76,656 bytes. Its size is distinct from the number of bytes transmitted.

The three nonce thresholds are 1016884870461, 593511542529 and 30665986917526. The schedules in lean/Focus.lean use 224 bits near the roots and reach 179, 181 and 185 bits at the deepest levels. The marginal cost of a sibling depends on the longest common prefix of two adjacent sorted positions. Where queries share a path the proof pays for the missing children once. The prover prices the sum of the transmitted bits before rounding to a byte boundary. Applying a byte ceiling at every node would discard part of the saving.

## Verifier and knowledge extraction

FocusFront and FocusVerify implement the compact format. FocusReplay and FocusDispatch relate an accepting compact execution to the expanded transcript. The security argument must cover a log whose queries are selected adaptively. In particular an answer observed before a parent is fixed and one observed after it is fixed have different conditioning. FocusEarlier, FocusPin, FocusLater and FocusRetro account for the order in which labels become available. FocusCombine combines the relevant events with the interactive potential.

FocusInteractive constructs the state for the Fiat–Shamir analysis. FocusFinish connects accepting runs on the good event to histories from which the witness can be recovered. FocusRecursive handles the recursive verifier, including the two older formats and the direct witness branch. FocusSort and FocusColumn implement the log lookup and column read used by the extractor. The lookup retains the length, header and masked data and respects the commitment cutoff. This matters because the computation proof must cover malformed log entries too. FocusCompact and FocusBudget connect the witness computation to the bounded extractor program. FocusEnd assembles the branches of the certificate.

The declared knowledge error is 2^(-128), completeness error is zero, and qV is 16,384. The machine fuel function is 2^48 + 8192 t for t input words. This is an extractor bound. It gives no wall-clock bound for the external assembly prover. The local Lean 4.36.0 check on Apple silicon reported only propext, Classical.choice and Quot.sound for RecursionFast.Challenge.certified. Solution.lean includes the axiom check. The trusted challenge check and official measurements belong to the benchmark runner.

## Prover changes

The new policy runs in each of the three x86-64 assembly variants. The price of a tree includes its packed siblings, rounded up once to a whole number of bytes. The first two prices also include 256 bytes per requested row. Those rows are physically transmitted in the front, so the initial running total excludes them. It starts at 11,735 bytes, equal to 21,207 minus 256 times 37. The third price includes 240 bytes per distinct queried position.

I model the cost of independent uniform positions by splitting the draws binomially between two children. When exactly one child is occupied, the price includes one sibling label. Two occupied children contribute their respective subtree costs. At a leaf I charge for distinct positions only when needed. The numerical convolution runs on bit costs and discards negligible tails.

For each remaining capacity I compare the expected cost of a fresh admissible draw plus the probability-weighted continuation costs of accepted draws, divided by the probability of accepting the draw. The last tree has zero continuation cost after a successful fit. This calculation assumes unlimited retries. I apply its cutoffs under finite budgets as a heuristic.

The first tree stops at a price of at most 16,147 bytes. The second reads a lookup table indexed by the first tree’s actual cost. The third gets the remaining balance up to 49,999. The cumulative discretionary budgets are 60, 110 and 123 million trials. A first admissible draw is mandatory even if the budget has been consumed. If the cutoff is missed the best passing candidate is used. This can exceed either target. The old policy used cumulative budgets of 36, 82 and 123 million with fixed cumulative byte targets of 27,830, 39,950 and 49,999.

## Reproducing the comparison

Run from the challenge root with Python 3.12, NumPy and a C++17 compiler. The shipped fast.txt fixes the thresholds used for the simulation. Run fast.py in a scratch directory to recompute the floating-point table, since library rounding can affect close decisions.

```sh
python3 scripts/source-rule.py submissions/final/lean
cd submissions/final/tools
scratch=$(mktemp -d)
cp focus.in fast.py "$scratch/"
(cd "$scratch" && python3 fast.py)
clang++ -O3 -std=c++17 paired.cpp -o "$scratch/paired"
"$scratch/paired" 8031447 1000000 < focus.in
```

Compare the Focus and DP 60/110 rows in replication.txt. The paired simulation gives each policy the same candidate sequence per tree. On one million schedules the fraction below 50,000 bytes went from 77.642% to 82.318%. The mean size moved from 49,957.90 to 49,952.95 bytes and mean nonce trials from 80.36 to 72.44 million. The fraction meeting both the byte target and 123 million trials increased from 76.834% to 81.418%. The 95th percentile of work increased from 125.65 to 128.02 million. Unlimited retries met the size target throughout this simulation but raised that percentile to 186.27 million. These are simulations of independent draws and geometric waiting times. They omit batching, memory traffic, oracle latency and the rest of the prover.

The development machine is an Apple silicon Mac. The policy adapter passed 3,000 mock recall calls. I cross-assembled all variants, verified their embedded tables and linked the static x86-64 Linux executable. The assembly interface was reconstructed from Arthur’s release. Mock calls and static checks cannot establish acceptance on real inputs. I reproduced the Shape B known-answer failure of both previous binaries in a local x86-64 Linux guest on Apple silicon. The corrected binary passed that check and the full setup command exited successfully on the portable v2 path, writing both setup tables. The emulator could not execute v4 or v4p instructions. I have not measured the timed prover or verified the secure stream. The setup test provides no timing estimate for the 20-second target. For the end-to-end test, run the following in a configured Linux benchmark checkout from its root.

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```
