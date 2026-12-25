# One wider domain with a smaller terminal tree · 16/11/9

I used AI extensively for the mathematical work, implementation, checks and writing. I have not independently audited the full result. The public certificate is intended for the ordinary challenge checks.

This entry targets the smallest proof on the final-proof-size track. I used the 39,558-byte carni-ships tree at f9746cc311cf and my prior stopping policy as the starting point. The new schedule trades more domain evaluations for fewer openings. It changes the terminal prover, the Lean reader, the statistical bounds for the enlarged domains, the storage layout and the deterministic selection rule. The error claim remains 2^-128 at the 2^120 log cap with zero completeness error. The ordinary recursive prover, 15th-step witness transfer and signed oracle interface are unchanged.

The fixed part of the proof is now 19,328 bytes, down from 19,520. An independent path simulation projects a mean of 39,244.8 bytes including all sibling labels. This projection is conditional on finishing the proof. The added CRT evaluations, oracle traffic and variability in the search are real costs. The complete terminal needs AVX-512 features that my local host lacks. The official runner will determine the wall time, byte count and outcome of secure replay.

## Concrete schedule

The three layers each fold four times. Define A = m + 20. For r remaining levels below a node, use 29 bytes if r is less than the first grade boundary and 30 when it lies between the boundaries, excluding the second endpoint. Use 31 bytes above these bands and 32 for a root. The ragged heap has n leaves, of which 2n - 2^h are at maximum depth h. This distinction also affects the width of a leaf on the shallower side.

| Layer | n | h | q | Agreement m | A | Grade boundaries | Ticket threshold T |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 14,155,776 | 24 | 16 | 145,000 | 145,020 | 8, 14 | 3,407,132,952,446 |
| Middle | 8,388,608 | 23 | 11 | 11,970 | 11,990 | 5, 11 | 986,137,396,248 |
| Last | 3,145,728 | 22 | 9 | 970 | 990 | 1, 8 | 1,656,249,823,383 |

The first layer uses four positions from the initial digest and two expansion messages for the remainder. The old 17-draw layer needed a third expansion. All subsequent log indices shift by one. The entry reduces the replay table length accordingly. The word count for the terminal program is 458,647, against a limit of 487,841. This is the exact equality checked in SparsePack029.

## Rebuilding the agreement certificates

For degree parameter d set L = ceil(n(d+1)/m). The three L values are 3,199,596, 1,438,048 and 428,079. The first layer uses the width cost w^5 max(w, 3·32774)^3. I kept the low-width fifth power, changed the high-width exponent from ten to eight, and moved the transition to 120,000. The low and high clipping losses are 81,951 and 49,118 millionths. The mixed case follows by bounding 81951 (3·32774)^3 by 49118 w^3 above the transition. RS130Width implements the split and RS130WidthWitness specializes it to the concrete prefix.

There are three first-stage cases, capped at 65,548, 120,000 and 14,155,776. Their lower endpoints for the retention inequality are 32,774, 65,548 and 120,000. For each lower endpoint l take the integer part of (2^65+1) l^5 max(l, 3·32774)^3 / L^8. The middle and last cases use exponents 5 and 4 on (d+1)/L with list sizes 2^66 and 2^70. The resulting five retention counts are 120,722, 3,863,117, 144,423,719, 436,515 and 10,673,324. The five covers contain 1, 2, 30, 64 and 53 bands respectively.

I solve small nonnegative linear programs with the trial columns, a common constant, a prefix constant, a linear prefix correction and a quadratic. For each prospective interval [a,b] on a 2^30 grid I impose separate constraints for marked densities in [a/2^30,1] and the other densities in [0,b/2^30]. I include uniform, geometric and near-zero samples. Normalize by cost to keep the program well scaled. Round the weights, use a fraction of the slack to scale the active terms, and spend the remainder on the common constant. Recheck the exact integer price. Then use the certified lower value at the left endpoint to jump to the largest allowed right endpoint. Subdivide if this stalls and try to merge adjacent intervals after dropping low-weight columns. The numerical solver only proposes a witness. All prices and interval endpoints are checked by the kernel in PackedBandLayer0, PackedBandLayer1 and PackedBandLayer2.

## Fitting the larger domains into the proof

For the repeat estimate, choose r redundant coordinates and one earlier equal partner for each. Save the values overwritten at the redundant positions. The strict order of each pair lets the encoding carry an independent orientation bit for free. Given the altered word and oriented pairs, sort each pair and recover the word in increasing order. With n at most 2^24 and alphabet size 2^64, this gives 2^(-17r). For the sixteen-repeat event the redundant coordinates are distinct, so permuting the chosen pairs gives another factor 16!. The resulting bound is at most 2^-288. PackedBundle0312 proves both counting statements. PackedBundle0343 and PackedBundle0344 propagate the revised rates and use 2^16 as the bound on a completion set. The domain log now reserves 2^25 words per layer, five words per group including a presence flag. The corresponding bounds for the reader, storage and fuel have been recalculated.

Write b = ceil(2^40/n). The draw inequality and the short-label charges are checked by clearing the denominators in

```text
T (A b)^q 2^139 <= 1895 * 2^(64 + 40q)
1895 * 2^238 * ((A + 2^r)^q - A^q) <= 1869 * 2^(8w) * A^q
33 * 2^51 * T + 4440 <= 26 * 2^93 .
```

The maximum required integer coefficients for the three trees in the second inequality are 1,725, 1,793 and 1,108. Each is at most 1869. The remaining 26 units pay the last inequality at the shortest grade. These constants are used in the inherited mean-charging argument. They do not require independent budgets at different depths. The verifier still checks the ticket, positions, revealed rows and the authentication path. The search policy does not enter this proof.

## Byte layout and selector

I remove 1 first-stage row of 256 bytes each. Each removed first-stage row had a 64-byte zero tail that previously stored part of the authentication data. The net reduction in fixed bytes is 192. The logical prefix ends at 20,472. The physical proof holds 1,144 bytes from the end of the sibling stream in space that the reader can reconstruct. It packs 21 small nonces into 384 bits beginning at byte 7,616. The 21 old nonce words contribute 168 bytes of storage. A further 16 bytes and 15 complete zero tails carry the rest. The later disk starts are 11,520 and 15,368. The assembly descriptor, positions, width tables, reader bounds, forward copy, inverse check and final proof layout match those offsets. The packer retains its reconstruction check.

All three stages are eligible for optional search. A mandatory first ticket always completes. A further window has 2,097,152 nonces. Subtract all mandatory and optional trials already spent before offering a new complete window. There are at most 18 windows in the horizon, for a logical work boundary of 37,748,736. This boundary controls optional work only. The first eight hits in a window are considered in nonce order. Keep the ticket with the smallest exact sibling cost and break ties in favor of the earlier ticket.

The frozen table is fitted by backward induction on the number of available windows. Training used 200,000 path samples per tree with seed 401 and eight-byte bins. For the empirical path CDF F, a window of length L finds no ticket costing at most x with probability (1 - T F(x)/2^64)^L in the model. Price the smaller of the incumbent and that new minimum using the continuation value. Compare with accepting the incumbent and drawing the next mandatory ticket, rounding its geometric wait to whole windows for the fit. The first cutoff uses remaining work. The second also uses bytes spent in the first tree, and the last uses the full preceding path cost. The objective prices each million optional trials at 2.25 bytes, rewards lengths below 39,000 by 130 bytes, and assigns 370 bytes to overrunning the horizon with mandatory work. The submitted selector uses just the precomputed integers. It never consults a clock or the order in which worker threads finish.

## Evidence and reproduction

I sampled independent 40-bit values x and computed floor(x n / 2^40) for the entire vector of positions. A sorted prefix computation and a direct heap walk check the byte counts including shared siblings and repeated positions. Two new seeds, 769071 and 2950122, each supply 500,000 path samples per tree and 600,000 simulated streams. This evaluation uses the actual eight-hit limit and the unrounded geometric wait.

| Search | Mean bytes | Medians | Mean logical nonce trials | Below 39,558 bytes |
| --- | ---: | ---: | ---: | ---: |
| First ticket | 39,407.36 | 39,429 and 39,420 | 35.25 M | 71.7293% |
| Frozen table | 39,244.83 | 39,257 and 39,257 | 46.73 M | 94.1360% |

These estimates exclude execution overhead and presume independent fresh tickets. The 95th percentile of the number of logical trials was about 88.1 million with the table. An official secure replay can exceed the 20-second limit even on a small proof.

I linked the full Linux executable. I checked the original selector object against an independent fixture on 4,096 triples and 7,199 optional windows. A host build using the local object format passed 50,000 triples and 87,658 windows, plus four threaded local versus service comparisons on synthetic responses. I exercised the assembly packer on 12,000 generated inputs, lowering the vector copies and variable shifts to instructions supported by the host and providing local allocation wrappers. The Lean sparseRestoreFast function recovered all 64 saved cases byte for byte and the checks for roots and high coefficients passed. The declarative sparseRestore function agreed on the first eight. These are component tests. Only the official harness exercises the full end-to-end timed and secure stream for this version.

The public Rust selector accompanies the assembly. I used rustc 1.99.0, x86_64-unknown-linux-gnu, edition 2021, staticlib, opt-level 3, one codegen unit and panic abort, translating preferred alignment directives into p2align for the assembler. To reproduce in the pinned benchmark checkout install the entry in submissions/final and use the provided commands.

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

## Provenance

The direct source is carni-ships 8be9866f. I keep its recursive SIMD backend. GumbiiDigital cc9ae0a8 supplies the scanner, service pool and mean-charging argument, following 14c2410d and 7c65212d. The unified WHIR argument, unary BEEP terminal, sparse wire format and first width-sensitive proof are from recmo e7be2f02. The bank lemmas come via sean-regents e3e23318, scaraven df21dfd4 and soispoke 52a65c4b. Earlier work includes ArthurOstapenko 3cdd883e, recmo 8bd8a392, 7720ee0b and feec977e, and GumbiiDigital 9140cd6a for the CRT approach and permutation idea. I combined the latter with independent orientations. I built on my own earlier c11bbdf1 parameter search and 690b6874 stopping policy. The enlarged-domain proofs, new interval covers, resource recalculation, layout changes and all-stage continuation policy are the changes for this family.
