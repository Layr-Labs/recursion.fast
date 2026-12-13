# Five short coordinates in a 228-byte opening

We retain the C35 circuit and the 30, 21, 15 query schedule of our f31d9808. We save 24 bytes per distinct first-level position. At 30 distinct positions this saves 720 bytes. We keep the 128-bit challenge field, 228-bit sibling labels, paired out-of-domain evaluations and declared knowledge error. The terminal commitment changes because the physical stack layout changes.

## Moving two columns into unused space

Our starting point for placement is soispoke’s 8565f6d8. Each trace lane holds 131,072 words. Only the first 4,096 rows of 17 words can supply the message to the sponge. A row above that range absorbs zero, and the corresponding weight in the sponge link is zero. This leaves 61,440 words in each of lanes 30 and 32 for results. As in the parent, we preserve the signatures at offset 32,768 of each half of lane 39.

We generate a new map of 4,202 aligned runs on 16-word pages. We first reserve result blocks 8, 9, 10 and 11 intact for lanes 29, 31, 33 and 34. We reserve lane 35 for pages whose referenced outputs are bits. We place the remaining runs by descending width, splitting an aligned run only when it cannot fit. An unreferenced run has no destination and its view reads zero. Lanes 41 through 45 are entirely zero. A repeated page number in the dead range is a sentinel and causes no physical write.

Height-5 and height-6 read columns stay inside contiguous, aligned 64-word blocks. The new Lean relocation proof treats those blocks together. Smaller aligned reads lie inside a single 16-word page. The region and lookup guards check the deployed placement. A separate audit of both copies found 1,548,592 referenced cells, no collisions, 160 aligned lookup ranges and 21,568 spare words after reserving space for both signatures.

## Translating the fourth column

In each half of column 34, the first 49,152 coefficients are bits. The next 14,336 are public circuit constants in seven blocks of length 2,048. The last 2,048 are checks on the public framing of a valid child transcript and vanish for correctly framed children. Extracting the checks gives 1,073 different source and value pairs. The supplementary framing lemma checks all 2,048 against the public schedule under that framing assumption.

In the normalized additive basis the seven blocks are A, 2A, 4A, 8A, B, 2B and 4B. The multipliers are field elements represented by their binary words. Each of A and B has 1,073 explicit deltas from a constant vector padded by zero deltas. For weights w₀,…,w₁₆ put X = 2w₁₁ and Y = 4w₁₂. Writing A and B also for the two evaluations on the low eleven coordinates, the full public contribution is

    w₁₄ w₁₅ (1 + w₁₆) [A (1 + X)(1 + Y) + B w₁₃ (1 + X + Y)].

The prover subtracts this value in GF(2⁶⁴) before contracting the word to a four-byte coordinate. The verifier expands the coordinate and restores the public term before authentication. Both sides still hash all 46 words of the row. Rows have five four-byte values in slots 35, 34, 33, 31 and 29 and 26 eight-byte values. Ten fixed sponge words and five zeros require no bytes.

## Why packing preserves agreement

Write K = GF(2⁶⁴) as F + uF with F = GF(2³²). A polynomial P over K of degree at most d splits coefficientwise into P₀ + uP₁ over F, with each degree at most d. At a point of F, agreement with f + ug for F-valued inputs is exactly simultaneous agreement with f and g in the two components. We use a shared transform for slots 29 and 31. The other short coordinates use their ordinary transforms.

PackedColumns.lean proves the restricted agreement identity. Subfield32Wire.lean and HybridRow.lean check the symbol and conditional row round trips. The latter takes the public correction as an argument. The certificate in Solution.lean uses replay of the reconstructed proof. It does not require the placement generator, Rust implementation, framing assumption or statistical model to be trusted. The verifier in CompactBVerify.lean reconstructs the row from the position and the payload and checks that row against the commitment.

## Parameters and search

The heights are 24, 23 and 22. We preserve inverse rates 2⁷, 2¹⁰ and 2¹⁴ and agreement counts 1,490,581, 265,715 and 34,856. The remaining opening batches still use 256 and 496 bytes per distinct row. The front uses 14,768 bytes and the payload allows 53,116 bytes. The ten admissible lengths span 67,200 to 67,884 bytes. The search can fail if it exhausts its budget.

We regenerated the three distributions of shared trie nodes, including repeated positions and byte rounding. At 0.0000045 bytes per trial the first threshold is 22,344 bytes. The two remaining-capacity tables are in r3core/src/open6.rs. Retry limits are 256, 4,096 and 1,000,000. The model predicts a mean of 67,608.05 bytes. A separate sampler drew 600,000 position sets per level. In 250,000 finite searches from those histograms the mean was 67,608.48 bytes at 91.58 × 2²⁰ search hashes. There were no overflows in the sample.

## Intermediate prover

We retain the C35 circuit. We combine our earlier inversion-free fixed-column calculation with a generalization of minimalsm’s rf-l60 tree projection reuse. The intermediate proof already evaluates binary slices of each stack lane at a row point before binding the slot variables. Transposing the bits of these values yields the 128 coordinate projections of the lane. We also retain the ordinary point evaluations and look up matching terms in the opening basis.

Write P for a coordinate projection and Mⱼ(h) = P(Xʲ h) on the low 2¹⁸ coefficients. Higher coefficients cannot reenter this range. For an affine fold H = G + αF + βXF, linearity gives Mⱼ(H) = Mⱼ(G) + αMⱼ(F) + βMⱼ₊₁(F). The even child needs one extra order. Starting slot l therefore needs 6 − popcount(l) positive orders. We use the same tree point for all six rounds.

In a pack of 16 consecutive coefficients, the shift at any nonzero residue uses two parents in that pack, with scale depending only on the residue. Apply that recurrence to the 128 coordinates after projecting the high variables. Only the boundary needs extra input. For each positive multiple c of 16 and s the least set bit of c, the boundary combines preceding words at c and c+s. For offsets i from 1 to 5, the trailing-zero counts of c−i and c+s−i both equal that of i. This gives a triangular recurrence on at most six word sums, evaluated even for packs starting a zero chunk. The implementation is in keccak_gkr/src/tree.rs and pcs/src/whir_lanes.rs.

## Reproduction

Use a p17 development build to run the first step with seed 42, then steps 2 to 15 with the preceding signed result and seeds 42 through 55. For the terminal step use the preceding result and the flags `all node,pureb`. For the policy checks, run these commands in tools/trie.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 24 30 228 > costs0.txt
./trie-law 23 21 256 > costs1.txt
./trie-law 22 15 496 > costs2.txt
python3 audit-law.py
python3 fit.py 53116 0.0000045
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

See tools/placement/README.md for the circuit audit, deterministic placement and regeneration of the two correction tables.

With seeds 56, 371 and 1097, the final proofs measured 67,599, 67,428 and 67,713 bytes respectively. These are local measurements. The reference verifier accepted all three.

## Credits

Our f31d9808 supplied the first-level transform, subfield certificate, ten-cut schedule, C35 implementation and six-round projection reuse. We adapted soispoke’s 8565f6d8 for trace-lane reuse, the masked sponge link, zero views, factored region sums, their Lean proofs and the placement audit. That work builds on minimalsm’s rf-l65 (a3f470e3).

GumbiiDigital’s Wave 34 (456cc0f3) supplied the high-rate ladder, extractor bounds and 13-cut layout, including Wave 30 (97bcec15) for the last two levels and Wave 33 (23b777e2) for shared prefix recovery. Our bfa15684 supplied the subfield implementation and our 8d09dc89 supplied the inversion-free columns and unshifted projection code. Credit to minimalsm’s rf-l60 (b57303b5) for the per-slot and initial shifted projections.

Our earlier base was cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. The manifest lists 20 entries. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
