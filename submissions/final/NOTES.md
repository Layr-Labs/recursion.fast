# Using width-dependent bounds in all three terminal trees · 16/12/9

I used AI extensively for the mathematical work, implementation, checks and writing. I have not independently audited the full result. The public certificate is intended for the ordinary challenge checks.

This entry targets the smallest proof on the final-proof-size track. I used the 39,558-byte carni-ships tree at f9746cc311cf and my prior stopping policy as the starting point. The new schedule redistributes the work among the three domains and changes the opening counts. It changes the terminal prover, the Lean reader, the statistical bounds for the enlarged domains, the storage layout and the deterministic selection rule. The error claim remains 2^-128 at the 2^120 log cap with zero completeness error. The ordinary recursive prover, 15th-step witness transfer and signed oracle interface are unchanged.

The fixed part of the proof is now 19,584 bytes, up from 19,520. An independent path simulation projects a mean of 39,397.0 bytes including all sibling labels. This projection is conditional on finishing the proof. The total cost also depends on CRT evaluations, oracle traffic and the number of trials in the search. The complete terminal needs AVX-512 features that my local host lacks. The official runner will determine the wall time, byte count and outcome of secure replay.


## Choosing where the openings go

I calculated the expected cost of the first eligible ticket before choosing these dimensions. With q draws and a subtree receiving exactly u of the 2^40 possible draw values, the probability that the subtree is live is 1 - (1-u/2^40)^q. At a single depth the number of siblings sent is twice the number of live internal parents minus the number of live children. This identity counts a pair of requested siblings correctly. It also handles repeated positions. On the deepest level I exclude the shallower leaves from the parent count.

For consecutive positions [a,b) the mass in integer units is ceil(2^40 b/n) - ceil(2^40 a/n). Grouping consecutive equal-size subtrees reduces a whole level to two possible masses per group, plus one mixed subtree if the depth boundary cuts through a node. Weight the expected count at each depth by the bytes charged there and add the fixed payload. The result for this schedule is 39,934.301 bytes, before any optional selection. As a separate check, I enumerated all ordered tuples in 75 small combinations of draw count, alphabet size and tree shape.

The first layer has 16 openings and the middle has 12. The middle draws still fit in the original two expansion messages. The saved first-stage opening frees 192 physical payload bytes after removing a zero tail, while an extra middle opening costs 256. Smaller middle domains and shorter authentication paths must pay back that 64-byte difference. The middle disk is 4,104 bytes, including 3,072 bytes of rows. I changed its start offset, copy lengths, nonce locations and reconstruction checks. The final disk starts at the same position as in the parent entry. The 29-byte band of the middle tree has 4 levels.

For this revision the probe prices change. I emitted the four 64-bit middle prices as a fixed 32-byte data object, matching the first and last arrays. A numeric vector can end with a nonzero byte and cannot in general be put in an ELF string section. My link check reads the executable's load segments and follows each of the three descriptors to the four fold thresholds, seed threshold and step indices. It checks these against the data in the Lean sources, along with the domain vector and all 21 sparse slots.

## Concrete schedule

The three layers each fold four times. Define A = m + 20. For r remaining levels below a node, use 29 bytes if r is less than the first grade boundary and 30 when it lies between the boundaries, excluding the second endpoint. Use 31 bytes above these bands and 32 for a root. The ragged heap has n leaves, of which 2n - 2^h are at maximum depth h. This distinction also affects the width of a leaf on the shallower side.

| Layer | n | h | q | Agreement m | A | Grade boundaries | Ticket threshold T |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 13,631,488 | 24 | 16 | 136,000 | 136,020 | 8, 14 | 5,192,553,185,373 |
| Middle | 4,980,736 | 23 | 12 | 10,400 | 10,420 | 4, 11 | 7,136,174,466,669 |
| Last | 3,407,872 | 22 | 9 | 935 | 955 | 1, 8 | 4,706,259,474,938 |

The first layer uses four positions from the initial digest and two expansion messages for the remainder. The old 17-draw layer needed a third expansion. All subsequent log indices shift by one. The entry reduces the replay table length accordingly. The word count for the terminal program is 459,031, against a limit of 487,841. This is the exact equality checked in SparsePack029.

## Rebuilding the agreement certificates

For degree parameter d set L = ceil(n(d+1)/m). The three L values are 3,284,989, 982,738 and 481,112. The first layer uses the width cost w^5 max(w, 3·32774)^5. The low-width exponent is five, the high-width exponent is 10 and the transition is at 120,000. The low and high clipping losses are 81,951 and 38,773 millionths. The mixed case follows by bounding 81951 (3·32774)^5 by 38773 w^5 above the transition. RS130Width implements the split and RS130WidthWitness specializes it to the concrete prefix.

There are three first-stage cases, capped at 65,548, 120,000 and 13,631,488. Their lower endpoints for the retention inequality are 32,774, 65,548 and 120,000. For each lower endpoint l take the integer part of (2^75+1) l^5 max(l, 3·32774)^5 / L^10. I extended the width argument of recmo to the later trees. A single global lower bound on the surviving list loses information about the size of the selected prefix. Conditioning the trial certificate on this width allows a smaller clipping loss on wide prefixes and a small trial domain on narrow ones.

For each added layer put k = d+1. Let D be the multiple of k in the table and use C(w) = w^f max(w,D)^(t-f). The selected sublist S maximizes |S|/C(w(S)), where w(S) is the shortest sorted prefix carrying k|S| marks. The full family has width at most L. Thus a lower endpoint l allows floor((2^listBits+1) C(l)/L^t) retained items. I use prefix caps h1, h2, n and lower endpoints k, h1, h2. The loss at exponent u is the upward rounding in millionths of ((u-1)/u)^u/(u-1) + 1/k. The bound changes from u=f to u=t at h2. For a comparison crossing D, the integer inequality e_low D^(t-f) ≤ e_high h2^(t-f) pays for that change.

| Tree | k | f | t | D | h1 | h2 | Low loss | High loss |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Middle | 2,052 | 5 | 7 | 10,260 | 5,029 | 12,323 | 82,408 | 57,141 |
| Last | 132 | 4 | 5 | 264 | 211 | 335 | 113,045 | 89,496 |

The list bounds in tree order are 2^75, 2^77 and 2^76. The nine retention counts in tree and width order are 89,703, 2,870,524, 159,853,790, 653,772, 57,802,725, 7,366,489,248, 234,935, 1,533,848 and 12,367,239. The corresponding covers contain 1, 6, 62, 1, 9, 57, 1, 1 and 40 bands. In each tree, each of its three bad sets has fraction at most 2^-258. Their union therefore has fraction at most 2^-256. The specializations are in RS130Width and RS130WidthWitness, the integer covers in PackedBandLayer0 through PackedBandLayer2, and their application in PackedBundle0320.

I solve small nonnegative linear programs with the trial columns, a common constant, a prefix constant, a linear prefix correction and a quadratic. For each prospective interval [a,b] on a 2^30 grid I impose separate constraints for marked densities in [a/2^30,1] and the other densities in [0,b/2^30]. I include uniform, geometric and near-zero samples. Normalize by cost to keep the program well scaled. Round the weights, use a fraction of the slack to scale the active terms, and spend the remainder on the common constant. Recheck the exact integer price. Then use the certified lower value at the left endpoint to jump to the largest allowed right endpoint. Subdivide if this stalls and try to merge adjacent intervals after dropping low-weight columns. The numerical solver only proposes a witness. All prices and interval endpoints are checked by the kernel in PackedBandLayer0, PackedBandLayer1 and PackedBandLayer2.

I generated additional trial functions for the enlarged domains. For fixed trial length t and positive parameters z, x, g, r, recompute the mass from the star term g ((1+r)^t - 1 - tr - binom(t,2) r^2) plus 1 + binom(t,2) z (x + d/2^64). For every log certificate I normalize a lower rational approximation to a 100-bit binary mantissa and take 48 binary logarithm steps. I also recompute the inverse mass for inherited trials before repricing them. To generate a new column I use the active inequalities of the LP as a weighted set of densities and maximize the weighted score per unit cost over log-scaled parameters. Then I round the length to an integer, optimize the other four coordinates once more, emit rational witnesses and repeat. RawTrial.checkMass and the exact fee and log predicates remain unchanged. The first-stage trial rows with prefix testCG are the result of this procedure.

## Pricing the new lists

I keep the four-probe argument from the underlying proof. Write Q = 2^128, B = 2^listBits, g for the seed price and c_j for the four positive cut parameters in a layer. For j from zero to three put t_j = (c_j + 2) Q and define

    R_j = Q^2 (Q^2 - 1) (Q^2 - 2) B^3 (d + 4 - j)^(6+j)
          / (t_j (t_j - 1) (t_j - 2Q) Q^(6+j)) .

The test in PackedBundle0341 is

    Q^(-2) + sum_j R_j (Q/g)^j <= g/Q .

I evaluate it with rational numbers when choosing the lists. I reuse the previous prices whenever this inequality allows it. For new prices I minimize the total price over g and allocate provisional cuts in proportion to the fourth roots of the coefficients of their inverse cubes. I round the cuts to positive integers and increment the most useful one until the exact inequality holds. The Lean proof independently checks the result for each layer. The three list bounds are 2^75, 2^77 and 2^76. The union bound for candidates now uses 2^15 times the largest list, hence a cap of 2^92. The conflict term uses its square with the existing probe count and retains the 2^-256 allowance.

| Layer | Seed price g | Cut parameters | Fraction of reserve used |
| --- | ---: | --- | ---: |
| First | 33597 | 40,837, 40,583, 40,331 and 40,079 | 0.9999644 |
| Middle | 1666 | 1,799, 1,894, 1,994 and 2,099 | 0.9994850 |
| Last | 33 | 16, 23, 32 and 46 | 0.9513968 |

The widest first-stage case needed a different cover. Starting at the first uncovered point I extend the proposed interval until the relaxed problem fails or reaches one. I use up to thirteen bisections, stopping if the gap is at most 32 grid ticks or one fortieth of the feasible width. Away from the end, I try 85.8% of the feasible interval. When necessary I add columns and try 90.5% or 94.5%. I try shorter intervals when the integer check fails or the witness is too large. An exact check at every step, plus equality of successive endpoints and both outer endpoints, is what certifies the full range.

I also compared the published timing reports from runs 51745269054 and 51739197717. The former used about 18.93 seconds in the final secure step. The latter hit the 20-second limit, with about 3.4 seconds spent on CRT and leaves in each of two large trees. They motivate limiting both domain size and optional search, and give no guarantee on this run.

## Accounting for the domain sizes in the proof

For the repeat estimate, choose r redundant coordinates and one earlier equal partner for each. Save the values overwritten at the redundant positions. The strict order of each pair lets the encoding carry an independent orientation bit for free. Given the altered word and oriented pairs, sort each pair and recover the word in increasing order. With n at most 2^24 and alphabet size 2^64, this gives 2^(-17r). For the sixteen-repeat event the redundant coordinates are distinct, so permuting the chosen pairs gives another factor 16!. The resulting bound is at most 2^-288. PackedBundle0312 proves both counting statements. PackedBundle0343 and PackedBundle0344 propagate the revised rates and use 2^16 as the bound on a completion set. The domain log now reserves 2^25 words per layer, five words per group including a presence flag. The corresponding bounds for the reader, storage and fuel have been recalculated.

Write b = ceil(2^40/n). The draw inequality and the short-label charges are checked by clearing the denominators in

```text
T (A b)^q 2^139 <= 1895 * 2^(64 + 40q)
1895 * 2^238 * ((A + 2^r)^q - A^q) <= 1841 * 2^(8w) * A^q
33 * 2^51 * T + 4440 <= 54 * 2^93 .
```

The maximum required integer coefficients for the three trees in the second inequality are 1,840, 1,123 and 1,148. Each is at most 1841. The remaining 54 units pay the last inequality at the shortest grade. These constants are used in the inherited mean-charging argument. They do not require independent budgets at different depths. The verifier still checks the ticket, positions, revealed rows and the authentication path. The search policy does not enter this proof.

## Fitting all the searches in the same 48 bytes

The probe searches have very different success rates. I recompute the lengths of the 21 nonce words jointly. In disk order they now use [21,8,23,23,23,22,11,30,17,18,18,18,17,11,30,11,12,12,13,12,34] bits. These still sum to 384. The reader consumes the first 350 bits in sparseSeed and sparseDisk and reads the final 34 bits in sparseTail. I retained the offsets of the displaced raw words. I changed the starts and lengths of the short fields, the table used by the assembly packer and its inverse, and the Rust selector's three width checks.

For a slot with h bits and an acceptance threshold t on a uniform 64-bit word, the expected number of hits among representable nonces is 2^h t/2^64. I retain 34 bits at the end, start the other two tree openings with 30 each and the other words with one bit each. Put each spare bit into the eligible word with the smallest current product 2^h t, resolving ties in disk order. The three draw fields use 30, 30 and 34 bits. For these fields I use the exact ticket thresholds. For the other fields I use floor(1895·2^53/price), including prices 4, 9+q0 and 9+q1 for the three batching steps.

The smallest expected hit count is 57.424. For independent fresh candidates, summing exp(-2^h t/2^64) gives 3.02e-25 as a model bound for exhausting any complete range. This is an engineering estimate for generating honest proofs. The certificate and all oracle checks still apply to the actual proof. I also tested packing each nonce at both endpoints of its new range.

## Byte layout and selector

I remove 1 first-stage row of 256 bytes each. I add one 256-byte middle row. Each removed first-stage row had a 64-byte zero tail that previously stored part of the authentication data. This adds 64 bytes to the fixed part. The logical prefix ends at 20,728. The physical proof holds 1,144 bytes from the end of the sibling stream in space that the reader can reconstruct. It packs 21 small nonces into 384 bits beginning at byte 7,616. The 21 old nonce words contribute 168 bytes of storage. A further 16 bytes and 15 complete zero tails carry the rest. The later disk starts are 11,520 and 15,624. The assembly descriptor, positions, width tables, reader bounds, forward copy, inverse check and final proof layout match those offsets. The packer retains its reconstruction check.

All three stages are eligible for optional search. Each layer first seeks a mandatory ticket, even if the optional work budget is depleted. A further window has 1,048,576 nonces. Subtract all mandatory and optional trials already spent before offering a new complete window. There are at most 85 windows in the horizon, for a logical work boundary of 89,128,960. This boundary controls optional work only. The first eight hits in a window are considered in nonce order. Keep the ticket with the smallest exact sibling cost and break ties in favor of the earlier ticket.

I fit the table by backward induction, using 200,000 path samples per tree with seed 401. I round a path or a prefix to eight-byte bins. A state records the available full windows, the preceding bytes, and the best ticket for this tree. At every tree, including the last one, the decision can depend on the number of full windows that remain.

The reward for a final length x is 0.08 + 1.0·1[x < 39558] + 0.15·max(0, (40178-x)/620). I weight it by a normal survival estimate for the work still available, using a center of 65.3443 million logical trials and standard deviation 10.00 million. I used timing reports to tune this estimate. In [run 51807808404](https://github.com/Layr-Labs/recursion.fast/actions/runs/51807808404), my prior 39,317-byte timed proof failed secure replay at the 20-second limit. Signing took 6.83 seconds and committing to the first tree took 6.74 seconds. The two times together already used about 68% of the replay limit. I reduced the assumed search budget to allow for this variation. The budget affects the offline choice of thresholds only. The prover never consults a clock. Real elapsed time depends on the runner, service and memory traffic.

For a scan of L nonces, assign mass Pr[Binomial(L,T/2^64)=j] to j hits up to seven, and all remaining mass at eight. With j hits and a single-ticket path CDF F, the probability that all new costs exceed x is (1-F(x))^j. I use this law to price keeping the cheaper of the incumbent and the best new candidate. For a mandatory first draw on a later tree, a uniform fractional position in the old window gives a crossing probability (1-(1-p)^L)/(Lp) with p = T/2^64. Further missed windows have probability (1-p)^L. At a given prefix and remaining work, choose the single cutoff that maximizes the weighted continuation value among monotone decisions. The position within a window is an approximation used for fitting only. Evaluation uses the actual geometric counts and the exact stopping rule, and the prover uses only precomputed integers. It consults neither a clock nor the order in which worker threads finish.

## Evidence and reproduction

I sampled independent 40-bit values x and computed floor(x n / 2^40) for the entire vector of positions. A sorted prefix computation and a direct heap walk check the byte counts including shared siblings and repeated positions. Two new seeds, 769071 and 2950122, each supply 500,000 path samples per tree and 600,000 simulated streams. This evaluation uses the actual eight-hit limit and the unrounded geometric wait.

| Search | Mean bytes | Medians | Mean logical nonce trials | Below 39,558 bytes |
| --- | ---: | ---: | ---: | ---: |
| First ticket | 39,934.55 | 39,953 and 39,953 | 10.06 M | 6.5030% |
| Frozen table | 39,396.97 | 39,426 and 39,426 | 43.64 M | 93.1695% |

These estimates exclude execution overhead and presume independent fresh tickets. The 95th percentile of the number of logical trials was about 73.4 million with the table. An official secure replay can exceed the 20-second limit even on a small proof.

I linked the full Linux executable. I checked the original selector object against an independent fixture on 4,096 triples and 22,757 optional windows. A host build using the local object format passed 50,000 triples and 277,213 windows, plus four threaded local versus service comparisons on synthetic responses. I exercised the assembly packer on 12,000 generated inputs, lowering the vector copies and variable shifts to instructions supported by the host and providing local allocation wrappers. The Lean sparseRestoreFast function recovered all 64 saved cases byte for byte and the checks for roots and high coefficients passed. The declarative sparseRestore function agreed on the first eight. These are component tests. Only the official harness exercises the full end-to-end timed and secure stream for this version.

The public Rust selector accompanies the assembly. I used rustc 1.99.0, x86_64-unknown-linux-gnu, edition 2021, staticlib, opt-level 3, one codegen unit and panic abort, translating preferred alignment directives into p2align for the assembler. To reproduce in the pinned benchmark checkout install the entry in submissions/final and use the provided commands.

```sh
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

## Provenance

The direct source is carni-ships 8be9866f. I keep its recursive SIMD backend. GumbiiDigital cc9ae0a8 supplies the scanner, service pool and mean-charging argument, following 14c2410d and 7c65212d. The unified WHIR argument, unary BEEP terminal, sparse wire format and first width-sensitive proof are from recmo e7be2f02. The bank lemmas come via sean-regents e3e23318, scaraven df21dfd4 and soispoke 52a65c4b. Earlier work includes ArthurOstapenko 3cdd883e, recmo 8bd8a392, 7720ee0b and feec977e, and GumbiiDigital 9140cd6a for the CRT approach and permutation idea. I combined the latter with independent orientations. I built on my own earlier c11bbdf1 parameter search and 690b6874 stopping policy and my related work in a630c507, 2844ae31. The enlarged-domain proofs, new interval covers, resource recalculation, layout changes and all-stage continuation policy are the changes for this family.
