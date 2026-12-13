# Reusing tree evaluations in the intermediate prover

We combine our 32-bit opening domain (bfa15684) with minimalsm’s four-commitment circuit and height-23 final ladder (rf-l65, a3f470e3). We implemented the projection reuse pioneered by minimalsm’s rf-l60 (b57303b5) for the unshifted tree and out-of-domain evaluations in our prover. The service performs this work sixteen times. We also reconstruct the ten fixed columns of the terminal commitment without inverting a single row position. Both changes preserve the signed bytes of the corresponding unoptimized height-23 implementation.

## Reusing the tree proof

For a slot l of the stack let q(l,i) be its word in row i. A point opening needs the projection Σᵢ eq(x,i) q(l,i). The intermediate prover already computes this sum at the middle opening point. We retain those values. For the initial out-of-domain evaluation we reduce the low and middle factors of eq first and keep one sum per slot before applying the high factors. In both cases we look up the actual low factors and check equality of the middle weight table after claim grouping.

The ring opening also needs coordinate projections. Let eᵢ = eq(x,i) and write bit z of q(l,i) as b(l,i,z). Immediately after the top row bit is bound, the tree input opening knows σ(l,z) = Σᵢ b(l,i,z) eᵢ. Its six remaining folds bind the slot. Copying the values before those folds and transposing gives the 128 projections the ring opening needs. Indeed, coordinate j of σ(l,z) is the binary sum of b(l,i,z) times coordinate j of eᵢ. Reassembling those bits over z gives Σᵢ coordⱼ(eᵢ) q(l,i). This works for arbitrary batching weights. The slot factors and the ring map remain in the weight matrix.

The tree prover returns this scratch through TreeOpenings. The matching code lives in pcs/src/stack_open/basis.rs and the first-round mask in pcs/src/whir_lanes.rs. Reuse requires matching points and complete lanes. Only the original stack is covered. The even lanes multiplied by X still receive fresh projections. Later rounds and the terminal statement take the usual path.

## Smaller-field commitment

Write K = GF(2⁶⁴) as a quadratic extension of F = GF(2³²), with basis (1,u). A polynomial of degree at most d over K splits as A + u B with both polynomials over F of degree at most d. On the subfield, agreement with the packed word f + u g is equivalent to simultaneous agreement of A with f and B with g for F-valued inputs. The equality of agreement sets is proved in PackedColumns.lean. We combine binary lanes 29 and 31 in one transform and send those coordinates and lane 33 as four-byte words. Together with 30 ordinary eight-byte words this gives a 252-byte first row. The prover and verifier reconstruct the full 368 bytes before hashing. The challenge field, paired opening claims and 2⁻¹²⁸ knowledge-error bound are unchanged.

The fixed-column polynomials share a product of ten low-coordinate factors. Within a block of 1,024 positions, the higher coordinates are constant. We evaluate the three distinct outer polynomials once per block. At the next bit, the two normalized subspace coordinates are w and w + 1. Thus a parent value v has children v + vw and vw. The prover computes vw once, then uses an XOR for the sibling. A shared table of additive shifts supplies each prefix coordinate. The same rule works at zero and for the smaller aligned subtrees used to open rows. See r3core/src/packed32.rs.

## Geometry and proof length

The intermediate heights are 20, 17, 15 and 13 with fold lengths 6, 5, 4 and 4. Each intermediate proof uses 248,136 bytes and 4,013 queries. The layout, circuit and 639-run result map are from rf-l65.

The final verifier draws 35, 24 and 17 positions at heights 23, 22 and 21. The 32-column transform and narrower rows save up to 420 bytes before padding against rf-l65’s 264-byte first row. We refit the three-level stopping policy with a 14,767-byte front, a 59,300-byte payload limit and a price of 0.00003 byte per trial. The first threshold is 26,034 bytes. The policy uses ten lengths from 73,419 to 74,067 bytes. In 250,000 simulated proofs the mean was 73,789.92 bytes with no overflows, close to the predicted 73,789.61. Finite sampling leaves a possible tail beyond the observed cases. At the simulated mean, a product below 480,016.19 s·B needs a full run under 6.50517 seconds.

## Measurements and checks

On Apple silicon we compared eight matched intermediate proofs against our earlier local height-23 implementation, which lacked this reuse. We alternated order, used five threads and set LVM6_L2_WORDS_LOG to 15. The inputs were steps 15, 10, 4, 14, 8, 6, 12 and 2 of the same signed chain. The opening averaged 0.9883 seconds before and 0.7900 after. The full intermediate computation averaged 4.3153 and 4.0729 seconds respectively. The new code was faster in all eight pairs. In a separate alternating 16-step development comparison with rf-l65, the stage totals were 82.998 versus 81.578 seconds, and the final sizes were 73,960 versus 74,437 bytes. The first two steps overlapped other checks. The local product trailed rf-l65 by 1.09%. These local stage times cannot predict the full Linux benchmark.

We compared all 8,388,608 initial rows and 4,096 unaligned ranges with the previous inversion-based reconstruction. They matched exactly. A fresh chain reproduced all sixteen signed outputs from the unoptimized height-23 build. Three local final proofs were 73,960 bytes. The organizer gate passed for RecursionFast.Challenge.certified with 78,972 constants. All 943 Lean files match the checked sources. The compiled verifier accepted the three proofs and rejected seven re-signed mutations, including one in each narrow lane.

For reproduction, use a p17 development build. Run `lvm6-prover full6 step1 42 all`. For i from 2 through 15 set LVM6_LEAF_FROM to the preceding result directory and run `lvm6-prover full6 stepN SEED all node` with seed 40 + i. The first result is step1 and later results are stepN/node. Use `lvm6-prover full6 step16 56 all node,pureb` for the last step. The following commands in tools/trie reproduce the pricing checks.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 23 35 252 > costs0.txt
./trie-law 22 24 256 > costs1.txt
./trie-law 21 17 496 > costs2.txt
python3 audit-law.py
python3 fit.py 59300 .00003
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

## Credits

Our starting point is cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic and GumbiiDigital for prover kernels. The dependency manifest lists 20 entries. Additional ancestor credits go to rf-l58 (1452cec0) and GumbiiDigital Wave 26 (6b5a33e6). Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
