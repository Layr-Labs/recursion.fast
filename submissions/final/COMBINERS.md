# A four-coordinate quadratic combiner and a 32-bit opening domain

The terminal prover uses GF(2³²) in two places. It computes the weights of six claims from four 32-bit coordinates and evaluates the committed columns on a 2²³-point domain inside the same subfield. Three of the 43 columns have Boolean coefficients. Their evaluations take four bytes each, saving 12 bytes per distinct opening. The proof carries 35 first-level queries and has eleven permitted lengths from 76,217 to 76,808 bytes.

## Batching three claims over the tower

Write E for GF(2¹²⁸), K for GF(2³²), and σ(z) = z^(2³²). A uniform element z of E supplies four independent K coordinates. Each of two triples of scalar claims receives weights 1, z, and S(z) = z² + σ(z). We combine these triples with the existing outer maps, two ring claims and the single out-of-domain opening. Quadratic dependence on coordinates limits how many seeds can hide the defects of a false triple.

Fix a nonzero defect triple (a,b,c) over E. A cancellation is a root of a + bz + cS(z). When c = 0 there is at most one root. For nonzero c, every root satisfies σ(z) = f(z) for a monic quadratic f over E. Applying the field automorphism three more times gives z = f₃(f₂(f₁(f(z)))), where fᵢ applies σⁱ to the coefficients of f. The fourth iterate of σ is the identity. Subtracting the indeterminate from this composition gives a polynomial of degree exactly 16. At most 16 of the 2¹²⁸ possible challenges can therefore hide a fixed false triple. The polynomial argument and root count appear in QuarticOrbit.lean.

The constant 16 is attained. For S(z) + bz = 0 with b = 0xf05d7ee9a780d161016dd0525d1e2993, the binary matrix of this linearized map has rank 124. The audit recovers a basis for the kernel and checks all 16 distinct roots by polynomial arithmetic. It also regenerates the runtime maps and checks all 128 binary basis bits. The prover uses four 32-bit squares and two fixed linear maps. The reference verifier computes the Frobenius by 32 successive squarings in E.

The preceding out-of-domain check pins at most one candidate on a list of L messages. Each other candidate pays at most one outer-map fiber. At the pinned candidate, the scalar charge is at most 16 fibers and the ring charge is at most two more. The union costs (L − 1) + 18. The first Johnson list has size 282, giving a charge of 299. A 9-bit batch grind admits it since 8 × 299 ≤ 7 × 512. The extension-field accumulator preserves the full 128-bit challenge space.

## Encoding a terminal row

The generator of the subfield is the norm of the polynomial generator x of GF(2⁶⁴), namely x^(2³²+1). Its embedded value is 0xb8c446ceee050a0a and its low polynomial reduction word is 0xa7bf2cb9. The tower basis uses 32 powers of that generator and their products with x. Its first 23 vectors span the terminal evaluation domain. GF(2³²) is the smallest subfield of E large enough to contain 2²³ distinct evaluation points, since every subfield degree divides 128 and GF(2¹⁶) has only 65,536 elements. The additive transform, twiddles, point evaluations and verifier folds all use this choice. The claim combiner uses basis 1, x, Y, xY for E over K.

Terminal stack lanes 39, 40 and 41 contain bits or zeros for the two child witnesses. Arithmetic on their evaluated columns stays in the subfield. A row has forty 64-bit and three 32-bit values, for 332 transmitted bytes. The verifier expands the coordinates and authenticates the full 344-byte row. Repeated positions share a transmitted row. With 35 distinct positions this removes exactly 420 bytes before the opening search and padding. The prover scopes its domain choice to the terminal operation, including the work dispatched to worker threads. The extractor converts between the original and subfield bases where it loads, evaluates and recovers committed data.

## Agreement and opening parameters

A smaller final agreement relaxes the query row at the cost of a larger Johnson list and tighter fold and out-of-domain checks. We searched for lower agreement ends subject to the integer fold and single-opening out-of-domain budgets. The witnessed ends are 1,061,674, 194,223 and 25,388. The Johnson lists are 282, 232 and 531. The fold-grind sequence is 10, 10 and 11. The out-of-domain grinds are 20, 19 and 21. The prover opens 35, 24 and 17 positions from domains of sizes 2²³, 2²² and 2²¹. The certificate includes a multiplicity and interpolation witness for every fold. The first commitment and both subsequent single-opening rounds use their refitted list bounds.

## Exact probabilities in the query rows

The query check reads a 64-bit little-endian lane of the keyed digest. At level i it requires lane < Tᵢ. Exactly Tᵢ of the 2⁶⁴ lanes pass. The earlier whole-bit rule used thresholds of 2⁴⁰, 2⁴² and 2⁴⁴, equivalent to whole-bit grinds of 24, 22 and 20. The new thresholds, in order, are 1,245,311,088,612, 5,000,049,434,744 and 18,424,820,745,223. Each increases the chance of an eligible query. The accepted nonce is hashed and absorbed as before. The verifier checks the positions and the complete Merkle openings.

For final agreement A, domain length n, w query positions and next-list bound L′, the single-opening admission test is

    8 T [(A − 1)^w · 2^128 + (w + 1) L′ n^w] ≤ 7 · 2^64 n^w.

The extra 1 in w + 1 pays for the single out-of-domain opening. The last round has no next list and takes L′ = 0. The new integer ledger checks this inequality and its failure at T + 1 on each deployed row. The thresholds are maximal at these particular witnesses and list bounds. The expected raw work per eligible draw is 14.81 million, 3.69 million and 1.00 million hash trials, respectively. Total protocol work also includes rejected opening lengths and all fifteen interior steps.

The Rust oracle uses a leading-zero mask as a preliminary filter where available. It then compares the full lane with T. The independent verifier performs the strict comparison from the transcript. Both implementations use the ordinary integer rule outside the terminal query groups. The certified program specializes the threshold group at the same three wire positions and includes the sampling rate in the WHIR query proof.

## Selecting the transmitted length

The 14,708-byte front is followed by a payload with capacity 62,100 bytes. At each level the search accounts for both the cost of generating another eligible nonce and the smallest admissible length that will hold the eventual proof. The first stopping threshold is 28,806 bytes. The other two depend on the remaining capacity. The cuts below the maximum length are 0, 21, 50, 78, 107, 164, 221, 278, 363, 449 and 591 bytes. Eleven lengths leave room in the certified instruction budget for the field-basis conversions.

One million sampled position sets per level were used for training. On separate samples of the same size, the frozen policy predicts 76,648.11 transmitted bytes and 27.549 × 2²⁰ query-grind trials. The preceding fractional policy predicts 76,875.72 bytes and 40.294 × 2²⁰ trials. These are estimates for the opening search. Yukon measures the complete prover across 16 steps.

## Reproduction and credits

From the benchmark root the parameter audit checks the Johnson lists, fold witnesses, integer rows and strict threshold endpoints. The audits recover the four-coordinate orbit and compare the fitted tables and all eleven cuts with the deployment.

```sh
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/audit-orbit.py
python3 -I submissions/final/tools/combiner/wire_price.py 62100 --ncut 11
python3 -I submissions/final/tools/combiner/audit-policy.py 62100 11
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The Rust 1.99.0 release sources generated all three x86 assembly tiers. All three assembled and linked into a Linux executable. The portable x86 tier passed its known-answer tests under emulation. The signed development fixtures use the test key.

The organizer's Lean Gate accepted the certified construction with 78,612 reachable constants and the three permitted axioms. The three signed development proofs from seeds 56, 371 and 1097 measured 76,530, 76,644 and 76,644 bytes. Both the independent Rust verifier and the exact submitted Lean verifier accepted them. The Lean verifier rejected three independently re-signed substitutions, one in each compressed field coordinate, and a re-signed padding change. The verified extractor uses 1,040,051 instructions against a limit of 1,048,576.

The direct fractional-query parent is eylonyogev’s eb3d23b8-4214-448c-890e-ac61e8e4cb75. An earlier direct ancestor is eylonyogev’s 9-bit quadratic entry 8e5b2f8a-921e-4a4e-9b1a-00bd1c11dff5, following the 10-bit entry 9a0d2f63-e8a4-46b5-bcda-c47ba06cc9fa and nine-claim parent ef985ad5-c7e2-45da-bdb1-70c6cef97ae2. The fractional work thresholds are adapted from minimalsm’s l54, 6844992d-0a3e-4982-9140-c2cd8c7bb5cc, which credits scaraven’s 46c0f889-5ce2-4861-b868-87fb5de76567. The optimized proving kernels and canonical length extractor come through GumbiiDigital’s 6b5a33e6-0cee-4edc-95c8-85daf4dd8569. The 43-lane layout and development tools derive from soispoke’s w43 and w44, 7bbd04bc-329e-4a28-aa9b-b7521d449d11 and 479c26b9-56ce-49ed-a964-0f7068d092b9. Upstream licenses and further contributions are preserved. Development used GPT-6 through Codex.
