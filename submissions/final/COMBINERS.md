# Packing a pair of columns over a 32-bit opening domain

This entry targets the time × size score. It uses a 32-bit subfield for the final opening domain, a 32-column transform for the first commitment and a 252-byte encoding for each distinct initial row. The verifier authenticates the full 368-byte row. The challenge field, the two out-of-domain evaluations and the declared 128-bit knowledge bound are unchanged.

## Why the two columns can share a transform

Write K = GF(2⁶⁴) as a quadratic extension of F = GF(2³²), with basis (1,u). For two F-valued words f and g, form f + u g. Any K-polynomial P of degree at most d splits coefficient by coefficient as A + u B, with A and B over F and both of degree at most d. At every x in F, agreement of P(x) with the packed word is equivalent to simultaneous agreement of A(x) with f(x) and B(x) with g(x). This gives exact agreement on the same positions for these restricted inputs. It does not assume that arbitrary K-valued words have this property.

The binary coefficients in lanes 29 and 31 permit a single packed transform. Lane 33 is also subfield-valued. All three use four-byte coordinates on the wire. The remaining 30 transmitted lanes each use eight bytes. The prover expands both coordinates of the packed word and regenerates ten fixed sponge words and three zeros before hashing. For a 1,024-row block outside the origin block, each fixed value times its evaluation point is constant. The implementation batches the inversions in each block and handles the origin separately.

The proof of exact agreement is in lean/PackedColumns.lean. The binary-symbol and abstract row round trips are in Subfield32Wire.lean and HybridRow.lean. The actual byte decoder in CompactBVerify.lean accepts only after reconstruction and authentication. The security certificate uses replay of the expanded proof, so it does not rely on the Rust implementation or on a statistical model. CombinedWire, CombinedBudget and CombinedCert connect the specialized evaluator, extraction program and soundness proof to Solution.lean.

## Trading proof bytes for proving time

The tree heights are 24, 22 and 21. There are 30, 24 and 17 position draws at the three levels, with 228-bit sibling labels. We fit the stopping thresholds and eight permitted lengths jointly using the distribution of distinct leaves and shared paths. The short front occupies 14,767 bytes. The largest payload is 56,800 bytes. Valid lengths range from 70,848 through 71,567 bytes.

An independent sampler generated 600,000 position sets per level. A second simulation used those histograms with the finite retry limits and fallback rule. Both rows below use the same 252-byte first-level format. These figures estimate the opening search alone.

| Policy | Mean proof bytes | Mean search hashes in units of 2²⁰ | Overflows in 250,000 trials |
| --- | ---: | ---: | ---: |
| Smaller-field size prototype | 70,579.14 | 93.62 | 0 |
| Submitted policy | 71,203.04 | 18.56 | 0 |

The distribution model predicts 71,202.82 bytes. Samples do not establish a worst-case bound. The recursive prover also shares repeated zero-input Keccak work and prunes known padding in gathered transforms following rf-l63. All 15 intermediate signed outputs on a local chain matched our previous entry. The new final step reproduced the independently verified proof for the same children.

## Measurements and limits

The baseline for the score is our accepted cb0fc389 at 7.059781 seconds and 70,837 bytes, or 500,093.68 second-bytes. The smaller domain frees 12 bytes per distinct initial row. We spend part of this saving on a less selective opening search. The estimated mean size would need a time below approximately 6.915 seconds to improve on the 492,380.22 reference score of rf-l62. The official input and hardware decide both factors.

In a local four-thread comparison of commitment kernels on Apple silicon, we warmed each process once, rotated the order, and ran three repeats on each of four saved stacks (seeds 56, 371, 1097 and 8016). Across 36 measured commitments the 36-column control averaged 11.269 s, the 32-column version 10.944 s and a blockwise variant 11.658 s. All commitment roots matched. The 32-column version lost on seed 1097. The blockwise variant was slower overall and was dropped. These are local measurements for the commitment in isolation. End-to-end accelerator timings on the competition machine can differ substantially.

The relevant prover paths are crates/r3core/src/packed32.rs, crates/r3core/src/open6.rs, crates/fs6/src/fixed.rs and the corresponding verifier-side expansion in tools/refv/src/merkle.rs, all under prover. We cross-compiled with Rust 1.99.0 for x86-64 Linux tiers v2, v4p and v4 and used the supplied dispatch and Q blob. The local chain ran with five workers. To check the final step with a development build, set LVM6_LEAF_FROM to the step-15 node directory and run `LVM_THREADS=4 LVM6_B_CHECK=1 target/release/lvm6-prover full6 out 56 all node,pureb` from the prover directory. Repeat with seeds 371 and 1097 and use the matching refv verify-full command with the key and digests in each node/meta.txt. A useful follow-up is to reprice the opening policy using the measured cost per draw on the scoring CPU.

## Reproduction

Run these commands in tools/trie.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 24 30 252 > costs0.txt
./trie-law 22 24 256 > costs1.txt
./trie-law 21 17 496 > costs2.txt
python3 audit-law.py
python3 fit.py 56800 .00003
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

We rebuilt all three Linux assembly variants. The linked Linux and local native known-answer outputs matched. The organizer's Lean gate passed for RecursionFast.Challenge.certified with only propext, Classical.choice and Quot.sound. The three local final proofs measured 70,848, 71,076 and 70,962 bytes. Each used 2,110 queries. The compiled Lean verifier accepted all three and rejected seven re-signed corruptions, including separate edits to each of the three narrow lanes.

## Credits

Our starting point is cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. The dependency manifest lists 20 entries. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
