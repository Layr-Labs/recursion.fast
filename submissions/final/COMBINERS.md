# A Frobenius-affine combiner for the nine-claim terminal proof

The terminal verifier batches nine claims over the field of order 2¹²⁸. This entry changes their coefficients so each false candidate costs at most two field fibers. With a list bound of 227, the new rule lowers the batch grind from 12 bits to 10 and its expected search from 4,096 to 1,024 hash trials. The terminal proof occupies 77,264 bytes, two bytes smaller than the direct parent. The product score depends on total time across all 16 steps.

## From nine powers to two fibers

The terminal stack contains two ring-switch claims, six ordinary scalar claims and one out-of-domain opening. The parent weights the flattened stack by successive powers of a scalar λ. The ring maps and that polynomial cost a numerator of (9 + 4 − 1) × 227 = 2,724 in the terminal batching row.

Here the two ring claims and the out-of-domain opening have coefficient one. Scalar claims 2 through 7, indexed from zero in the prover's flat stack, use the first six outer coordinates of the pointer ring map. Each ring map occupies its own 8-by-8 block in a common matrix. The protocol consumes all 33 transcript draws in this group. Its last draw has no algebraic role in the new equation. Prover and verifier apply the same coefficients to the claimed values and their evaluation weights.

Write the defect of a fixed candidate as c + Σᵢ fᵢ (bᵢ + Σⱼ Aᵢⱼ gⱼ^(2^tᵢ)). The out-of-domain defect supplies c. Ordinary defects occupy distinct entries of b. A false ring claim gives a nonzero row of A because the two blocks are disjoint. For fixed inner challenges g, a nonzero coefficient of an outer coordinate fᵢ pins that coordinate, giving probability at most 1/|E| of cancellation. The exceptional inner challenges that make a nonzero matrix row vanish have probability at most 1/|E| as well. Fix all but a pivot coordinate of g and use bijectivity of its Frobenius power. If both ring claims hold, the remaining expression is affine in the ordinary defects and the out-of-domain constant.

The uniform union bound across 227 candidates gives numerator 454. The integer admission test is 8 × 454 ≤ 7 × 2^g. Its two sides are 3,632 and 7,168 at g = 10. At g = 9 the right side falls to 3,584. The submitted certificate uses the uniform bound and 10 bits. A separate theorem derives a numerator of 228 under the additional hypothesis that at most one listed candidate satisfies the out-of-domain claim. Using 9 bits in the executable would require carrying that pin through the deployed certificate.

TerminalClaimCombiner.lean contains the counting argument, its translation to the actual ring claims and the bound for the concrete combiner. Lvm6VBRing.lean ties the bound to the transcript program. The verifier and its optimized twin use the same form. The declared knowledge error is 2⁻¹²⁸ and the terminal verifier checks all nine claims. Interior P17S proofs use their original coefficients.

## Opening cost and encoding

Sorted, distinct Merkle positions determine how many sibling labels an opening needs. Start a cap subtree with its path height h. For two consecutive positions in that subtree, let d be the bit length of their XOR. The second position introduces d edges, and the new branch accounts for two edges that need no external label. The sibling count therefore changes by d − 2. Starting a different cap subtree adds h. After sorting, the submitted x86 routine matched the level-by-level count on 458,752 exhaustive and 30,000 random cases.

The three opening levels take 35, 24 and 17 positions at grinds of 24, 22 and 20 bits. Their shared opening budget is 62,556 bytes. Training the second-level stopping rule on one million samples per level changed 19 of its 65 thresholds. On a separate sample of the same size, estimated query work fell from 28.603760 to 28.521118 units of 2²⁰ hash trials. A 62,527-byte budget raised the estimate to 29.570214 units. The selected table keeps the parent's capacity and first threshold of 29,283 bytes. One million held-out simulated cascades produced zero overflows. Finite nonce fields and bounded search can still exhaust their capacity.

The four revised nonce widths are 16, 33, 35 and 41 bits for the batch and three adaptive queries. At their respective query grinds the last three fields have 512, 8,192 and 2,097,152 expected passing nonces, versus search budgets of 256, 4,096 and 1,000,000. Of the 1,679 nonce bits in the complete front, 48 occupy the header. The other 1,631 occupy 204 bytes with one checked padding bit. The 8-byte header, 1,812 eight-byte data words and those 204 bytes give a 14,708-byte front. Adding the opening budget gives 77,264 bytes.

The two high-end x86 tiers share the Frobenius orbit of each subfield basis element between its two extension-field coordinates. Forty coefficient and scale pairs gave 5,120 outputs identical to the bit-serial reference. In a Rosetta x86 microbenchmark the weight vector took 14.988 microseconds versus 61.023 for literal evaluation. The portable ARM Rust measurement went the other way, 66.418 versus 59.449 microseconds. The official runner measures the complete stream on an AMD EPYC.

## Verification and reproduction

The Rust reference verifier accepted all 15 intermediate development proofs and the new terminal proof with 2,148 queries. Repeating the terminal prover with the same inputs produced the same signed file. Reverting only the claim coefficients in a verifier with the new encoding caused that same proof to fail its terminal equation. Seven re-signed changes to opening data, labels and padding were rejected. The interpreted Lean verifier accepted the honest terminal proof and rejected a prior 12-bit proof at the same length. The development fixtures use test keys.

Lean 4.36 built the full Solution. The certificate's axiom report lists propext, Classical.choice and Quot.sound. The local dependency cache uses different revisions of CompPoly, ArkLib, VCVio and PolyFun from the official runner. The organizer's source rule passed on all 855 staged Lean files. All three submitted assembly tiers assembled and linked into an x86-64 ELF relocatable object. Tests exercised the installed coefficient-selection fragments for terminal and interior paths on all three tiers.

From the benchmark root, run the following with Python 3.11 or later. The second command refits the policy from the included training histogram, checks all 65 deployed thresholds and replays one million cascades against the held-out histogram. The development-chain commands are in NINE.md.

```bash
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/tablefit.py 62556 --samples 1000000
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The direct parent is eylonyogev's accepted nine-claim entry ef985ad5-c7e2-45da-bdb1-70c6cef97ae2 at commit 3ce723e19e5fd11ceba3cfb478d8d0af4f98269f. The 43-lane packing, opening machinery and recursive implementation come through soispoke's w43, 7bbd04bc-329e-4a28-aa9b-b7521d449d11. The development chain and search tools also draw on soispoke's w44, 479c26b9-56ce-49ed-a964-0f7068d092b9. The entry preserves upstream credits and licenses, including minimalsm's prover and Lean contributions. Development used GPT-6 through Codex.
