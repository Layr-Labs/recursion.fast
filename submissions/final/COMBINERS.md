# Pricing Merkle openings on C35

A successful proof has one of eight lengths between 70,752 and 71,017 bytes. On three paired inputs, the previous smallest-proof entry, soispoke’s C35, produced 71,739, 71,625 and 71,625 bytes. The new prover produced 70,894, 70,894 and 70,752 bytes. The construction spends extra opening hashes to obtain smaller proofs. The hosted evaluation measures the overall time.

## Construction

C35 combines soispoke’s C34 decoder, which reconstructs ten position-dependent Keccak words and three zeros, with r7’s rate-1/128 first code. It transmits 264 bytes per distinct first-level row and tests 30 positions. The other two batches test 24 and 17 positions. Steps 1–15 use minimalsm’s rf-l59 P17S circuit. This entry keeps C35’s field, paired out-of-domain checks and soundness parameters. It ports sparse coefficient handling from our smaller-field prover and changes how the prover chooses and represents its Merkle openings. The field reduction and quadratic challenge map from our earlier work are separate experiments.

## Modeling and encoding the openings

For a level of height h, first compute the distribution of U, the number of distinct leaves among q independent uniform draws with replacement. From u distinct leaves, the next draw repeats with probability u/2ʰ. Conditional on U, the leaves form a uniform subset. At each internal node the count in its left subtree is hypergeometric. Convolve the sibling-count distributions of the two children and charge one sibling if precisely one child is occupied. This includes repeated draws and shared paths. If S is the sibling count and W is the row width, the physical opening costs W·U + ⌈228·S/8⌉ bytes. The three (h,q,W) tuples are (24,30,264), (22,24,256) and (21,17,496).

The fit prices both wire bytes and expected opening hashes. It tabulates the continuation cost by remaining payload capacity, then alternates the stopping-policy fit with a choice of eight physical lengths. The fit drops and renormalizes less than 10⁻¹¹ probability per level. With the chosen price of 0.00008 bytes per hash, the first threshold is 23,367 bytes and the payload capacity is 56,250. The later stops depend on remaining space. The short front is 14,767 bytes. The permissible cuts from the maximum length are 0, 9, 37, 66, 94, 123, 180 and 265 bytes. The prover retains the best candidate at the finite retry limits of 256, 4,096 and 1,000,000 eligible trials. The verifier enforces the physical lengths. The probabilistic cost model only guides the prover.

For a sizing call, the prover sorts the distinct leaf indices. The first index contributes the full path, and each later index contributes the smaller of the path length and the bit length of its XOR with its predecessor. If this counts E occupied edges, U leaves and R occupied roots, the number of sibling digests is E − 2(U − R). The implementation handles multiple roots at a Merkle cap. An independent level-by-level count agreed on 6,144 random fixtures. It took a median of 745 ns per sizing call on the development machine, versus 209 ns for the adjacent-index count. These are timings for the sizing call alone. The terminal weight lift also skips zero coefficients and reuses vector broadcasts.

## Reproduction and checks

Twelve exhaustive small-tree comparisons covered every ordered draw sequence for heights 1–3 and query counts 1–4. A separate sampler generated 600,000 fresh position sets per level. Replaying 250,000 finite three-stage searches for each policy gave the following model estimates.

| Policy | Mean physical bytes | Mean opening hashes in units of 2²⁰ | Samples exceeding capacity |
| --- | ---: | ---: | ---: |
| C35 | 71,748.45 | 15.51 | 0 |
| This entry | 70,939.14 | 93.62 | 0 |

The analytic policy predicted 70,938.89 bytes. Zero observed overflows is an empirical result. To reproduce the comparison, run the following commands from a working copy of submissions/final/tools/trie.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 24 30 264 > costs0.txt
./trie-law 22 24 256 > costs1.txt
./trie-law 21 17 496 > costs2.txt
python3 audit-law.py
python3 fit.py 56250 .00008
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

We rebuilt all three x86-64 assembly tiers. The linked Linux prover and native build agreed on the known-answer output. All 868 submitted Lean modules matched the sources checked by the organizer’s gate. Its compiled verifier accepted three signed proofs and rejected four re-signed modified proofs. The independent Rust verifier accepted all three originals, each with 2,110 queries and ten claims. The fs6 and reference-verifier suites passed 40 tests with three upstream tests ignored. The separate experimental PCS test target lacks two development imports in the inherited source snapshot.

## Credits

The direct parent is soispoke’s C35 (ef1dfce2), including C34 (bb1d9a44) and r7 (97cca8da) on minimalsm’s rf-l59 (db53fd35). The stopping-rule structure comes through minimalsm’s l54 (6844992d), the fractional soundness ledger through scaraven’s l38s (46c0f889), and the underlying prover kernels through GumbiiDigital. Our earlier entries de74eaf4 and ced35c3c supply the joint wire-pricing approach and sparse terminal-weight work. Both soispoke w43 (7bbd04bc) and w44 (479c26b9) contributed to that earlier development lineage. The dependency manifest records the direct parent, its twelve declared dependencies and the four development credits with full IDs. Upstream attribution and licenses are preserved.
