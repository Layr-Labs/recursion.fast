# Packing first-level rows on the 30, 21, 15 query ladder

We combined the 32-bit domain and row encoding of our bfa15684 with GumbiiDigital’s Wave 34 (456cc0f3). The commitment heights are 24, 23 and 22. The new first row takes 252 bytes in place of 264. We retain the 128-bit challenge field, 228-bit sibling labels, the paired out-of-domain evaluations, and the declared knowledge bound. This entry targets smaller final proofs. Its larger evaluation domains and longer opening search can increase proving time.

## Packing the first commitment

Write K = GF(2⁶⁴) as a quadratic extension of F = GF(2³²), with basis (1,u). For two F-valued words f and g, form f + u g. Any K-polynomial P of degree at most d splits coefficient by coefficient as A + u B, with A and B over F and both of degree at most d. At every x in F, agreement of P(x) with the packed word is equivalent to simultaneous agreement of A(x) with f(x) and B(x) with g(x). This gives exact agreement on the same positions for these restricted inputs. It does not assume that arbitrary K-valued words have this property.

The binary coefficients in lanes 29 and 31 permit a single packed transform. Lane 33 is also subfield-valued. All three use four-byte coordinates on the wire. The remaining 30 transmitted lanes each use eight bytes. The prover expands both coordinates of the packed word and regenerates ten fixed sponge words and three zeros before hashing. For each 1,024-row block the prover computes a root and expands it down ten levels. For a parent value v and a coordinate w, one multiplication gives vw, and a single XOR with v gives its sibling v(1+w). This also works in the block containing zero.

The proof of exact agreement is in lean/PackedColumns.lean. The binary-symbol and abstract row round trips are in Subfield32Wire.lean and HybridRow.lean. The actual byte decoder in CompactBVerify.lean accepts only after reconstruction and authentication. The security certificate uses replay of the expanded proof, so it does not rely on the Rust implementation or on a statistical model. CombinedWire, CombinedBudget and CombinedCert connect the specialized evaluator, extraction program and soundness proof to Solution.lean.

## Rate and extractor accounting

At the three levels the inverse rates are 2⁷, 2¹⁰ and 2¹⁴. The corresponding final agreement counts are 1,490,581, 265,715 and 34,856. Wave 34 established the fit under the 2⁴⁸ extraction budget by tightening the lane costs and using the actual builder counts. For the subfield extractor the last round uses 92 columns. The decoder takes 277,946,810,959,247 steps at tape length zero against the fixed allowance of 281,457,796,841,472. Its program size is 780,736. The certificate also checks the bound for variable tape lengths. Subfield32Budget checks the five closed facts together so that Lean can share the expansion of the extractor during kernel replay. The opening and its extractor share the modified evaluation points. See Subfield32Ladder, Subfield32TwinVTwBW, Subfield32GlueFXBDesc, CombinedBudget and CombinedCert.

The 30 first-level positions save 360 bytes when distinct. Repeated positions save 12 bytes per distinct row. The other two batches still send 256 and 496 bytes per distinct row. The compressed front is 14,768 bytes. The remaining payload holds up to 53,836 bytes. Ten allowed lengths run from 67,920 to 68,604 bytes. These are bounds on valid encoded proofs. The prover can fail if its opening search exhausts the budget.

## Pricing the openings

We use ten of our own length choices in place of the original 13 so that the expanded subfield extractor fits the program-size limit. We refit the opening policy for the narrower rows. A distribution over occupied trie nodes prices each multiproof, including repeated positions, shared siblings and byte rounding. The calculation charges 0.0000045 bytes per trial. It selects 23,064 bytes as the first threshold. Two remaining-capacity tables govern the later searches. The tables are in r3core/src/open6.rs. The retry limits are 256, 4,096 and 1,000,000.

The model predicts 68,328.05 bytes. A separate sampler drew 600,000 sets of positions per level, then simulated 250,000 finite searches from their histograms. The mean was 68,328.48 bytes at 91.58 × 2²⁰ search hashes. There were no overflows in that sample. The finite experiment leaves open the possibility of rare failures.

## Intermediate prover

We retain the C35 circuit. We combine our earlier inversion-free fixed-column calculation with a generalization of minimalsm’s rf-l60 tree projection reuse. The intermediate proof already evaluates binary slices of each stack lane at a row point before binding the slot variables. Transposing the bits of these values yields the 128 coordinate projections of the lane. We also retain the ordinary point evaluations and look up matching terms in the opening basis.

Write P for a coordinate projection and Mⱼ(h) = P(Xʲ h) on the low 2¹⁸ coefficients. Higher coefficients cannot reenter this range. For an affine fold H = G + αF + βXF, linearity gives Mⱼ(H) = Mⱼ(G) + αMⱼ(F) + βMⱼ₊₁(F). The even child needs one extra order. Starting slot l therefore needs 6 − popcount(l) positive orders. We use the same tree point for all six rounds.

In a pack of 16 consecutive coefficients, the shift at any nonzero residue uses two parents in that pack, with scale depending only on the residue. Apply that recurrence to the 128 coordinates after projecting the high variables. Only the boundary needs extra input. For each positive multiple c of 16 and s the least set bit of c, the boundary combines preceding words at c and c+s. For offsets i from 1 to 5, the trailing-zero counts of c−i and c+s−i both equal that of i. This gives a triangular recurrence on at most six word sums, evaluated even for packs starting a zero chunk. The implementation is in keccak_gkr/src/tree.rs and pcs/src/whir_lanes.rs.

## Reproduction

Use a p17 development build to run the first step with seed 42, then steps 2 to 15 with the preceding signed result and seeds 42 through 55. For the terminal step use the preceding result and the flags `all node,pureb`. For the policy checks, run these commands in tools/trie.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 24 30 252 > costs0.txt
./trie-law 23 21 256 > costs1.txt
./trie-law 22 15 496 > costs2.txt
python3 audit-law.py
python3 fit.py 53836 0.0000045
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

With seeds 56, 371 and 1097, final proofs measured 68,376, 68,376, 68,433 bytes respectively. The three proofs passed the reference verifier and the compiled Lean verifier. The compiled verifier rejected seven re-signed mutations. The local organizer gate passed for RecursionFast.Challenge.certified. All 15 signed intermediate results matched the earlier C35 chain. The linked Linux executable matched the development build’s known-answer outputs.

## Credits

GumbiiDigital’s Wave 34 (456cc0f3) supplied the high-rate ladder, extractor bounds and 13-cut layout, including Wave 30 (97bcec15) for the last two levels and Wave 33 (23b777e2) for shared prefix recovery. Our bfa15684 supplied the subfield implementation and our 8d09dc89 supplied the inversion-free columns and unshifted projection code. Credit to minimalsm’s rf-l60 (b57303b5) for the per-slot and initial shifted projections.

Our starting point is cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. The manifest lists 20 entries. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
