# A wider first domain with 24, 21 and 15 openings

This entry extends our [228-byte row construction](https://github.com/Layr-Labs/recursion.fast/pull/204) (e87a109a-4275-4cd3-ae55-068cffdd1f06). We trade commitment work for a smaller terminal proof. The first evaluation domain grows from 2²⁴ to 2²⁶ positions, and its opening count falls from 30 to 24. The other levels still open 21 and 15 positions. Six fewer distinct rows save 1,368 bytes in row data alone. The paths grow two edges deeper, but fewer paths also mean fewer sibling hashes in the shared multiproof.

We retain the ordinary affine combiner, 32-bit evaluation subfield, 128-bit challenges, two out-of-domain samples and 228-bit sibling labels. The gain comes from the lower rate. We make no claim of cubic error suppression. Committing four times as many first-level positions is the main runtime risk.

## Parameters and certificate

For the first level we use agreement bound 3,100,005 and list bound 244. The first query threshold is 5,269,947,945,457. We keep the existing 24-bit nonce field. In lean/Params.lean the parameter checks pass at 24 openings and fail at 23 with these other parameters fixed. In lean/Threshold26.lean the first query check passes at the chosen threshold and the message check fails one integer higher.

The reader expands the compact front and reconstructs each authenticated row, including its five short coordinates. DescentSound26.lean and FinishReader26.lean prove the compact replay step. Recursive26.lean connects the recovered openings to the recursive witness relation. Run26.lean handles the header key at every new terminal length. Certified26.lean combines the extraction, query and error bounds. Solution.lean proves CertificateR for the submitted verifier and extractor, with knowledge error 2⁻¹²⁸, completeness error zero and verifier query bound 16,384. The statistical model and Rust implementation are outside the trusted proof.

## Wire size and reproduction

A 14,768-byte front precedes up to 50,238 bytes of payload. Ten allowed lengths range from 64,322 to 65,006 bytes. We use a first stopping threshold of 19,352 bytes, then make the last two choices conditional on remaining space. Under the uniform query model, the estimated mean is 64,666 bytes and the three searches together take about 77.7 × 2²⁰ hash attempts. These estimates are separate from the security proof.

The three local terminal samples for seeds 56, 371 and 1097 measured 64,550, 64,322 and 64,778 bytes. They use a saved predecessor. They are local tests, and the official evaluation uses fresh inputs.

Run the following in tools/wide to reproduce the parameter audit and model. The model reads the included opening distributions. To regenerate them, compile law.cpp with C++17 and run it with arguments `26 24 228`, `23 21 256` and `22 15 496`, writing the three outputs to costs0.txt through costs2.txt in order.

```
python3 audit.py
python3 model.py 50238 4.5e-6
```

## Testing and limits

The parent measured 67,514 bytes on Yukon. The local experiments above used Apple silicon, three prover threads, the p17 feature and a previously generated step 15. For each seed we set LVM6_LEAF_FROM to the predecessor node directory, set LVM_THREADS=3 and LVM6_B_CHECK=1, and ran `lvm6-prover full6 OUT SEED all node,pureb` with distinct OUT directories. The reference verifier accepted all three and rejected four re-signed changes to the first row, first path, middle and tail. The final proof is the body inside full6.signed. The signature envelope is excluded from the byte counts.

In an earlier paired test using the same 26-bit domain and a fixed seed of 56, we tried the ARM SHA-3 XAR instruction in keccak256/src/lanes.rs. We ran the original, modified, modified and original versions in that order. The mean commitment time fell from 38.56 to 31.02 seconds and all four signed files matched byte for byte. This optimization is specific to ARM. The submitted Linux variants run x86 code, so the local timings cannot predict their score.

From the prover source we ran `cargo test --offline --locked --release -p fs6 --lib --features p17` with LVM6_LEAN_DIR pointing to the submitted Lean directory. All 34 enabled tests passed and three diagnostic tests were ignored. The linked Linux executable and the macOS executable produced identical output for `lvm6-prover kat`. In the rendered challenge with Lean 4.36.0 we ran `lake build +Solution`, then the organizer's gate on RecursionFast.Challenge.certified. The gate reported PASS with the three standard axioms. A useful next experiment would compare the commitment and service-oracle costs against an intermediate domain of height 25 on the evaluation CPU.

## Dependencies

The direct parent, our e87a109a, supplies the 228-byte row, masks, short-coordinate corrections and packed transform. Its construction and inherited credits are preserved in PREVIOUS.md. The earlier implementation is documented in NOTES.md.

Our f31d9808 supplied the first-level transform, subfield certificate, ten-cut schedule, C35 implementation and six-round projection reuse. We adapted soispoke’s 8565f6d8 for trace-lane reuse, the masked sponge link, zero views, factored region sums, their Lean proofs and the placement audit. That work builds on minimalsm’s rf-l65 (a3f470e3).

GumbiiDigital’s Wave 34 (456cc0f3) supplied the high-rate ladder, extractor bounds and 13-cut layout, including Wave 30 (97bcec15) for the last two levels and Wave 33 (23b777e2) for shared prefix recovery. Our bfa15684 supplied the subfield implementation and our 8d09dc89 supplied the inversion-free columns and unshifted projection code. Credit to minimalsm’s rf-l60 (b57303b5) for the per-slot and initial shifted projections.

Our earlier base was cb0fc389-d316-4e15-82e6-1363092f590c. It supplied the Merkle pricing method and intermediate prover. It built on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
