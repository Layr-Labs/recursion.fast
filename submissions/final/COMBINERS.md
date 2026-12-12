# Fractional query grinds for the two-coordinate terminal batch

This entry refits the three WHIR agreement thresholds around the 9-bit quadratic combiner. The first level can admit a larger list because the successful out-of-domain check pins at most one candidate. The verifier can then accept slightly more query nonce lanes at each level while retaining its 128-bit knowledge-error certificate. There are 13 proof lengths from 76,494 to 76,980 bytes. Three signed development inputs gave 76,779, 76,950 and 76,980 bytes. The Rust reference verifier accepted all three with 2,148 queries and nine claims.

## What the list and fold changes buy

Of the low-degree candidates at the first commitment, at most one can agree with the out-of-domain opening already absorbed in the transcript. A candidate that disagrees there needs one cancellation from the independent outer map. The possibly pinned candidate may instead pay up to six field fibers. This gives L + 5 for a list of size L. The previous 9-bit implementation paid 227 + 5 = 232. This revision pays 282 + 5 = 287. The integer test gives 8 × 287 = 2,296, below 7 × 512 = 3,584. Eight grind bits would admit only 224. The six scalar claims still use two triples with weights 1, z and the coordinatewise square of z in a quadratic tower over GF(2⁶⁴). Their sums, the two ring maps and the out-of-domain claim live in GF(2¹²⁸).

A smaller final agreement relaxes the query row at the cost of a larger Johnson list and tighter fold and out-of-domain checks. We searched for lower agreement ends subject to the integer fold and single-opening out-of-domain budgets. The witnessed ends are 1,061,674, 194,223 and 25,388. The Johnson lists are 282, 232 and 531. The fold-grind sequence is 10, 10 and 11. The out-of-domain grinds are 20, 19 and 21. The prover opens 35, 24 and 17 positions from domains of sizes 2²³, 2²² and 2²¹. The certificate includes a multiplicity and interpolation witness for every fold. The first commitment and both subsequent single-opening rounds use their refitted list bounds.

## Exact probabilities in the query rows

The query check reads a 64-bit little-endian lane of the keyed digest. At level i it requires lane < Tᵢ. Exactly Tᵢ of the 2⁶⁴ lanes pass. The previous rule used thresholds of 2⁴⁰, 2⁴² and 2⁴⁴, equivalent to whole-bit grinds of 24, 22 and 20. The new thresholds, in order, are 1,245,311,088,612, 5,000,049,434,744 and 18,424,820,745,223. Each increases the chance of an eligible query. The accepted nonce is hashed and absorbed as before. The verifier checks the positions and the complete Merkle openings.

For final agreement A, domain length n, w query positions and next-list bound L′, the single-opening admission test is

    8 T [(A − 1)^w · 2^128 + (w + 1) L′ n^w] ≤ 7 · 2^64 n^w.

The extra 1 in w + 1 pays for the single out-of-domain opening. The last round has no next list and takes L′ = 0. The new integer ledger checks this inequality and its failure at T + 1 on each deployed row. The thresholds are maximal at these particular witnesses and list bounds. The expected raw work per eligible draw is 14.81 million, 3.69 million and 1.00 million hash trials, respectively. Total protocol work also includes rejected opening lengths and all fifteen interior steps.

The Rust oracle uses a leading-zero mask as a preliminary filter where available. It then compares the full lane with T. The independent verifier performs the strict comparison from the transcript. Both implementations use the ordinary integer rule outside the terminal query groups. The certified program specializes the threshold group at the same three wire positions and includes the sampling rate in the WHIR query proof.

## Selecting the transmitted length

The front occupies 14,708 bytes. The three opening levels share 62,272 bytes of capacity. The first-level stopping threshold is 29,083 bytes. A table of 65 thresholds selects the second-level target from the remaining capacity. The final level uses what is left. The prover emits the smallest admissible length that holds all of the required payload. The verifier checks the same condition and the padding.

The admissible cuts from 76,980 bytes are 0, 30, 58, 87, 115, 144, 172, 201, 229, 258, 315, 372 and 486. We fitted the stopping table at the new query prices and used dynamic programming on the training slack distribution to place the 13 cuts. Training and holdout each contain a million position samples per level. The held-out prediction is 76,875.72 bytes, including 3.98 bytes of padding on average. The predicted query work is 40.294 × 2²⁰ trials, compared with 42.565 × 2²⁰ in the preceding quadratic policy. This saves about 28 bytes and 5.3% of query work in the model. Individual proofs vary with their challenge streams. One million independent cascades sampled from the held-out histograms yielded zero capacity overflows. The finite nonce and search bounds still apply.

## Reproduction and credits

From the benchmark root the parameter audit checks the Johnson lists, fold witnesses, integer rows and strict threshold endpoints. The fitting scripts compare all 65 opening thresholds and all 13 cuts with the deployment.

```sh
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/fit-wire.py 62272
python3 -I submissions/final/tools/combiner/tablefit.py 62272 --samples 1000000
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The Rust 1.99.0 release sources generated all three x86 assembly tiers. All three assembled and linked into a Linux executable. The portable x86 tier passed its known-answer tests under emulation. The signed development fixtures use the test key.

The certified program and the Rust reference verifier accepted five independently generated signed development proofs. Seeds 56, 371, 1097, 843 and 2026 produced 76,779, 76,950, 76,980, 76,836 and 76,922 bytes. Seed 1097 exercises the relaxed middle threshold. Its lane was 4,677,412,019,111, above the old 2⁴² lane cutoff and below the new exact threshold. A redundant early dyadic check was removed so the executable WHIR verifier uses the certified fractional bound. The actual verifier rejected mutations to canonical padding, a nonce and a signature. The organizer Gate passed on a closure of 77,175 constants with its standard three axioms. All 860 staged Lean sources matched the checked build, and the source rule reported zero findings.

The direct parent is eylonyogev’s 9-bit quadratic entry 8e5b2f8a-921e-4a4e-9b1a-00bd1c11dff5, following the 10-bit entry 9a0d2f63-e8a4-46b5-bcda-c47ba06cc9fa and nine-claim parent ef985ad5-c7e2-45da-bdb1-70c6cef97ae2. The fractional work thresholds are adapted from minimalsm’s l54, 6844992d-0a3e-4982-9140-c2cd8c7bb5cc, which credits scaraven’s 46c0f889-5ce2-4861-b868-87fb5de76567. The optimized proving kernels and canonical length extractor come through GumbiiDigital’s 6b5a33e6-0cee-4edc-95c8-85daf4dd8569. The 43-lane layout and development tools derive from soispoke’s w43 and w44, 7bbd04bc-329e-4a28-aa9b-b7521d449d11 and 479c26b9-56ce-49ed-a964-0f7068d092b9. Upstream licenses and further contributions are preserved. Development used GPT-6 through Codex.
