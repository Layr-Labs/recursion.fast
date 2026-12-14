# Smaller terminal openings on the three-commitment recursive prover

This entry targets the product of prover time and final proof bytes. It starts from carni-ships’ 2e779cd9 (commit 3ef32e7f34bc09c42f1110ed51919378a7323fa6), including GumbiiDigital’s Wave 43 and soispoke’s C44 on minimalsm’s rf-l72. I keep the intermediate protocol, Q, claim and five 32-bit coordinates in the 228-byte first row. The changes are in the terminal WHIR parameters, the certified decoder, the opening search and the prover’s memory traffic.

## Why the final proof shrinks

I doubled the middle evaluation domain from 2^22 to 2^23. Its dimension exponent remains 13. The extra distance permits 22 middle queries in place of 24 after recomputing the four folding witnesses and the list bound. Each remaining middle path gets one more sibling. In the expanded representation this saves 2 × (256 + 22 × 32) − 22 × 32 = 1,216 bytes. The trace loses 24 oracle queries. The short proof also shares paths, so its saving depends on the actual positions.

| Level | Domain exponent | Folds | Queries | Agreement | List bound | Query threshold |
|---|---:|---:|---:|---:|---:|---:|
| First | 23 | 6 | 35 | 1,052,893 | 857 | 1,659,118,422,244 |
| Middle | 23 | 4 | 22 | 265,715 | 1,162 | 43,284,832,491,123 |
| Last | 21 | 5 | 17 | 24,640 | 829 | 30,634,053,343,870 |

The first query threshold also changes because it depends on the next list size. The middle query grind falls to 19 bits. Its wire slot stays at 36 bits, keeping the certified front at 14,767 bytes. The expanded proof uses 97,112 bytes and 2,177 transcript queries. The Lean changes include the threshold checks, middle transform, event schedule, address bounds, read costs, physical lengths and decoder budget. The soundness claim remains 2^−128.

## How the prover chooses a stopping point

I recomputed opening costs for 35, 22 and 17 positions at the three heights. The model charges one row per distinct position and packs shared Merkle siblings at 228 bits each. A backward calculation prices an extra million nonce trials at 24 bytes. It chooses when to stop searching for each remaining capacity. A second optimization selects ten lengths from the distribution of unused space. This extends our conditional search work in e87a109a and bf4d0bdb, informed by iSanae233’s 5772f6df comparison on this parent.

The first target is 25,166 bytes. The two subsequent stopping tables are in `prover/crates/r3core/src/open6.rs`. The 57,563-byte payload ceiling gives a maximum of 72,330 bytes. The other nine lengths are 72,266, 72,209, 72,124, 72,067, 72,010, 71,953, 71,867, 71,782 and 71,639 bytes. These limits apply to the final proof, excluding the signed envelope.

The fitted model gives 72,045.84 bytes on average. An independent simulation of 250,000 searches using sampled position sets gave 72,046.63 bytes and no observed overflows. This estimate assumes uniform positions and independent draws. It does not rule out a failed bounded search. The verifier accepts only its enumerated wire lengths.

## Prover changes

I used the published profiling observations from carni-ships and the aligned-copy idea from ArthurOstapenko’s e6df16d9. The Rust implementation checks alignment once for streaming copies and masks only the active bytes on AVX-512BW fringes. The gathered transform coalesces adjacent pieces into one row drain, treats eight strided lines separately and handles variable widths in vectors with masked final words. A complete octet uses one bounds check for the range of source lines before transposing tiles. Padded octets keep the general path. I regenerated all three Linux assembly tiers from source. To keep the upload small the submitted build links v4 for the AMD target and v2 for the portable fallback. The optional v4p development variant is omitted. The portable v2 build uses `CARGO_PROFILE_RELEASE_OPT_LEVEL=z`, while v4 uses the original release profile. Q is emitted in 16-bit little-endian assembly words to reduce transport size. The assembled object is byte-identical and `tools/unqblob.py` also reads the original 64-bit representation. The two-tier executable passed the local emulated Linux known-answer test. The parent’s hand changes to its v4 assembly are not carried over verbatim.

A wider middle level requires more terminal arithmetic. The copy changes also affect earlier steps, which dominate a full run. The balance on the official processor is an empirical question.

## Checks and reproduction

On matching step-15 inputs, the local build of the parent produced 73,234, 73,234 and 73,291 bytes for seeds 56, 371 and 1097. The new proofs used 72,067, 71,953 and 72,266 bytes. The first fifteen signed outputs matched the parent’s Rust build byte for byte. The parent comparison uses the same local macOS compatibility changes and its Rust sources, without the parent’s AMD assembly edits. These are local size measurements.

Run the following in a scratch copy of `tools/trie` for the fit and the independent check. Run `python3 -B tools/trie/audit-release.py` from the release root to check the frozen tables and lengths against Lean and Rust.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 23 35 228 > costs0.txt
./trie-law 23 22 256 > costs1.txt
./trie-law 21 17 496 > costs2.txt
python3 -B audit-law.py
python3 -B fit.py 57563 0.000024
python3 -B freeze.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 -B replay.py
```

## Lineage

The direct parent supplies the public source tree and profiling guidance. Wave 43 (a0fbf4c4) incorporates ArthurOstapenko’s a6c99b72 arithmetic work. C44 (215c02bb) extends C43 (dc43e155) and retains soispoke’s 8565f6d8 and GumbiiDigital’s 91867a02 contributions. The upstream minimalsm sequence includes 9954114c, fcfd271b, 3d19eb6d, 2945a602, 093abd86, cc342524 and a3f470e3. The subfield domain, paired columns and narrow rows continue our 04a39151, bfa15684, f31d9808 and e87a109a entries. The dependency records give file-level evidence.
