# Two quadratic sub-batches over GF(2⁶⁴) for the terminal proof

This recursion.fast entry uses two independent 64-bit field coordinates to batch six terminal scalar claims. A false triple can cancel at at most four of the 2¹²⁸ challenge pairs. Carrying the out-of-domain opening through the list argument lowers the batch grind to 9 bits. The terminal encoding has 13 possible lengths between 76,466 and 77,008 bytes. The signed development proofs from seeds 56, 371 and 1097 used 76,922, 76,950 and 76,950 bytes respectively. These are proof lengths, excluding the signed oracle transcript.

## How the two field coordinates enter the proof

Write K = GF(2⁶⁴) and E = GF(2¹²⁸), in the tower representation E = K + YK. An existing transcript draw gives z = s + Yt, with s and t independent and uniform in K. The prover and verifier compute S(z) = s² + Yt² by squaring each coordinate in K. For each scalar triple the weights are 1, z and S(z). The accumulated claims and the existing ring maps use E. The smaller field supplies the quadratic operations and the two independent constraints on a false triple. The construction keeps all 128 bits of challenge entropy.

For defects (a,b,c) in E, the two-coordinate equations are the components of a + bz + cS(z) = 0. If c vanishes and the expression is nonconstant, z is determined uniquely. If c is nonzero, division by c reduces the equation to S(z) = h + dz. The map on the left is coordinatewise Frobenius. The coefficient d on the right acts by a two-by-two matrix over K. In the decoupled case each component has at most two roots. With a nonzero cross coefficient, eliminating one coordinate gives a nonzero polynomial of degree four in the other, and every root determines its partner. Four is attainable. For defects (0,1,1), both coordinates must belong to {0,1}. QuadraticClaim.lean proves the fiber bound for the implemented tower representation.

The nine claims, in wire order, consist of two ring-switch claims, six scalar claims and the earlier out-of-domain opening. Two different outer ring-map coordinates multiply the two compressed triples. Both ring claims and the out-of-domain claim have coefficient one. The transcript consumes the pre-existing group of 33 draws. In both implementations, each weight multiplies the claimed value and its evaluation functional. Interior recursive proofs continue to use their own batch.

The out-of-domain round pins at most one member of the list to its claimed evaluation. For every other member, fixing the inner challenges gives an affine equation in the outer ring coordinates with a nonzero constant. A nonzero linear coefficient fixes one outer coordinate, and if every linear coefficient vanishes the equation has no solution. Each such member costs one fiber. For the pinned member, the quadratic compression costs at most four fibers and the two-stage ring argument costs at most two more. The charge over the whole list of at most 227 is therefore 226 + 6 = 232. The integer admission rule gives 8 × 232 = 1,856, below 7 × 512 = 3,584 and above 7 × 256 = 1,792. QuadraticStack.lean proves these estimates for the actual two-ring stack. QuadraticPin.lean carries the pin on the history-indexed list across batching. Lvm6VBChain.lean uses this invariant after the out-of-domain opening. The terminal certificate covers the 128-bit knowledge-error target. The batch needs 512 hash trials in expectation, compared with 1,024 for the previous 10-bit batch and 4,096 for its power-batch parent.

## Opening policy and wire size

All 35, 24 and 17 query positions at the three respective levels remain mandatory. The leaf and sibling data for their Merkle openings share a 62,300-byte budget. The first level stops at 29,112 bytes when possible. At the next level the remaining budget selects one of 65 fitted thresholds. The final level uses the remaining space. A smaller budget increases search work and a finite search can exhaust its nonce range.

The packed front takes 14,708 bytes. The 13 permitted lengths use cuts from 77,008 bytes. The cuts in bytes are 0, 29, 58, 86, 115, 143, 172, 200, 229, 286, 343, 428 and 542. The encoder selects the largest cut that still contains all the authenticated opening data. The extractor checks this same selection and the padding. This binds the proof length to the data actually used.

The submitted training and held-out histograms each represent a million samples per query level. The fitting script selects the stopping policy, then uses dynamic programming to place the 13 admissible lengths on the training distribution of leftover space. On the held-out histograms this predicts 76,903.27 transmitted bytes, with 4.04 bytes of padding on average. The predicted query search takes 42.565 units of 2²⁰ trials, versus 28.521 with the earlier 62,556-byte capacity and its refitted table. One million independently seeded cascades sampled from the held-out histograms produced zero overflows. This experiment estimates frequency under that model. Official time includes all sixteen proving steps.

## Reproduction and attribution

From the benchmark root, the following commands check the integer schedule, refit the opening thresholds, check the length cuts against the source, and run the organizer's benchmark.

```sh
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/fit-wire.py 62300
python3 -I submissions/final/tools/combiner/tablefit.py 62300 --samples 1000000
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The independent Rust verifier accepted three terminal development proofs with 2,148 queries and nine claims. The reference verifier also accepted all 15 interior fixtures. Repeating seed 56 reproduced the same signed file. Changing only the coordinate square to an extension-field square in the verifier rejected that proof at the terminal equation. The signed fixtures use the development key.

The full Lean Solution built, and the organizer’s gate passed locally on a closure of 77,074 constants with propext, Classical.choice and Quot.sound. The organizer’s source rule returned zero findings on 858 Lean files. All staged sources match the checked mirror. Its cache contains different revisions of several libraries from the official runner. The interpreted signed Lean verifier accepted the three honest proofs. It rejected a zero-extended proof at another admitted length, a changed nonce, a changed signature and the preceding 10-bit proof. The three x86 assembly tiers were generated from the submitted Rust source using Rust 1.99.0, assembled separately, and linked into a single Linux executable. The portable x86 tier passed its known-answer tests under emulation. Local development timings on Apple Silicon do not predict the official EPYC timing.

The terminal stack derives from eylonyogev's nine-claim entry ef985ad5-c7e2-45da-bdb1-70c6cef97ae2 and its 10-bit Frobenius successor 9a0d2f63-e8a4-46b5-bcda-c47ba06cc9fa. We use GumbiiDigital's public kernel optimizations and canonical variable-length extractor from 6b5a33e6-0cee-4edc-95c8-85daf4dd8569. The 43-lane packing and pruned openings come from soispoke's w43, 7bbd04bc-329e-4a28-aa9b-b7521d449d11. The development chain and parameter-search tools also draw on soispoke's w44, 479c26b9-56ce-49ed-a964-0f7068d092b9. The inherited documentation records earlier contributions by minimalsm, GumbiiDigital and scaraven. Existing attribution and licenses are included. Development used GPT-6 through Codex.
