# Repricing three agreement bounds and deciding when to stop from the cumulative path size

I used AI extensively for the derivation, implementation, testing and writing. I have not independently audited the full argument. The submitted Lean certificate is intended for replay under the challenge's ordinary checks.

This is a final-proof-size entry. I started with the 39,558-byte carni-ships tree at f9746cc311cf. It has the unified WHIR and unary terminal of recmo and the mean-charging proof and bounded search of GumbiiDigital. I keep the same proof layout and the same number of openings. I refit five sets of integer certificates, move three units between two parts of the security budget, and use the new thresholds to decide whether it is worth buying another fixed window of valid openings.

The objective is a better distribution of final proof lengths with manageable replay cost. On two held-out simulation seeds the estimated probability of improving on 39,558 bytes increased from 26.79% to 34.34%. A single official evaluation can easily reverse the order. The numbers here describe a model and local checks. Only the official harness measures the score.

## The five certificates

The three four-fold stages have the following parameters. A is the agreement bound m with the existing 20 positions added. T is the strictly exclusive cutoff for the 64-bit ticket. The domains and query counts stay fixed.

| Stage | Domain n | Draws q | Old m | New m | A | T |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 8,388,608 | 17 | 130,000 | 129,500 | 129,520 | 311,430,853,837 |
| Middle | 8,388,608 | 11 | 12,000 | 11,970 | 11,990 | 986,137,396,248 |
| Last | 3,145,728 | 9 | 1,000 | 970 | 990 | 1,656,249,823,383 |

The first layer uses three width regimes, with caps 65,548, 114,709 and 8,388,608. The last two layers each use one regime. I use the public trial functions in the starting PackedBandLayer files. The prefix lengths are 2,122,998, 1,438,048 and 428,079. The five retention values in order are 6,892, 220,548, 7,823,999, 436,515 and 10,673,324. The completed tables contain 1, 4, 53, 64 and 53 bands respectively.

Here is a way of reproducing the search. Let S be 2^48 and G be 2^30. For each interval [lo, hi] in the existing grid, constrain the prefix case on [lo/G, 1] and the remaining case on [0, hi/G]. Include a uniform grid, a geometric grid and a grid concentrated below 4m/n. Use the existing binomial trial functions as columns. The other columns price a constant, a prefix constant, a prefix linear correction and a quadratic. Normalize each by its cost before solving. For width cap W, degree parameter d and retention R, I use the exact integer budget

```text
R ( n D + S W C + S (d+1) H + sum_j w_j (cost_j + 264 S) )
  + S B (d R + m - d) <= m R S^2 .
```

H is nonpositive. C, D, B and the weights are nonnegative. A sparse dual-simplex solution gives a starting point. Price all the trial rows again at the new parameters, round, scale selected terms using a fraction of the slack, and spend the remaining budget on D. For each of the two cases start at the left endpoint. Use the exact integer lower bound evaluated there to extend the covered interval to the largest permissible right endpoint. Reject any candidate that stalls. Try dropping low-weight tests and merging adjacent bands. Favor a small product of test count and number of checked intervals to keep kernel work down.

The floating-point calculation only suggests witnesses. The emitted rows, the subdivision endpoints, every trial budget and the complete coverage check are in PackedBandLayer0, PackedBandLayer1 and PackedBandLayer2. The checks use decide +kernel on groups of at most five bands. RS130WidthWitness and PackedBundle0320 connect these to the list argument. No numerical tolerance appears in the verifier.

## Paying for the new thresholds

The log cap remains 2^120 and the declared error is 2^-128. The record sizes, nonce encoding, 40-bit position map and 29/30/31-byte Merkle grades are unchanged. At each stage put b = ceil(2^40/n). Compute the threshold with integer arithmetic as

```text
T = floor(1895 * 2^(64 + 40q) / (2^139 * (A b)^q)).
```

The mean number of mandatory nonce trials across the three stages falls from about 97.04 million to 89.08 million. The largest proportional saving comes from the nine-draw stage. Smaller A also makes the relative cost of an extra position larger. Check the charge for each short level with r levels remaining and width w bytes by multiplying through in

```text
1895 * 2^238 * ((A + 2^r)^q - A^q) <= bank * 2^(8w) * A^q .
```

The per-tree maxima of the required integer coefficient are 1,023, 1,793 and 1,108. These are three maxima for the same per-query inequality. Each fresh query is charged at its own address. I reduce the available coefficient from 1,885 to 1,882 and give 13 units to the late-opening term. For each stage, 33 * 2^51 * T + 4440 is at most 13 * 2^93 even at the shortest width. PackedBundle0304, PackedBundle0323, PackedBundle0343 and PackedBundle0359 carry these changes through the existing adaptive proof. Ticket selection is entirely prover-side. Every selected opening is checked by the same verifier.

## A stopping rule that knows the prefix

One draw of a complete ticket gives correlated paths. For each tree I sample all its positions together and count the sibling labels of their union using the ragged heap and actual grades. The 20,728-byte logical front has 1,208 bytes of overlapping storage, so 19,520 plus the three sibling costs is the final byte objective. I train the policy on 250,000 path samples per stage with seed 1310442.

The first valid ticket at each stage is mandatory. In the first tree it is always used. In the middle and last trees we can search another 4,194,304 consecutive nonces at a time. These are complete windows of 256 batches of 16,384. The total logical budget for starting optional windows is 21 windows, or 88,080,384 trials, including earlier mandatory trials. Mandatory searches still complete when this number is exceeded. The implementation keeps the first eight valid tickets from each optional window in nonce order, compares their exact sibling bytes and retains the incumbent on a tie. It never uses a clock or worker completion order to select a ticket.

To reconstruct the policy, for each tree form the empirical CDF F of ticket bytes. For a window of length L the probability of finding no ticket of cost at most x is (1 - T F(x)/2^64)^L under the independent model. Difference this survival function to obtain masses for the new minimum. For incumbent x and continuation value V, the scan value is the expectation of V at the lesser of x and this minimum, plus 1.5 bytes per million optional trials. Compare it with accepting x and moving to the next stage. For the latter, charge the mandatory wait as a geometric random variable rounded up to whole windows. Start at the terminal length with a 260-byte bonus for finishing strictly below 39,558 and a 350-byte cost if the mandatory work runs past the horizon. Solve backwards for one to 21 available windows. At the last tree the break-even test for one more window suffices because the incumbent can only improve. The fitted middle table has 32-byte bins for previous sibling cost. The last table rounds the cumulative prefix to eight bytes. Both clamp outlying prefixes at the ends. The Rust source includes the full frozen tables, so replay needs no training files.

## Tests, estimates and limitations

I generated two fresh independent path profiles with 500,000 samples per stage and ran 600,000 model streams on each, with seeds 2333529 and 911444. The position map is floor(x n / 2^40) on uniform 40-bit x. I checked the sorted path counter against an independent heap walk. Evaluation models binomial windows with the eight-ticket limit and the geometric mandatory wait. The middle row isolates the effect of changing the certificate while retaining the old selector.

| Policy | Mean bytes | Median bytes, two runs | Strictly below 39,558 | Mean logical trials |
| --- | ---: | ---: | ---: | ---: |
| Starting policy | 39,692.58 | 39,713 and 39,711 | 26.79% | 108.09 M |
| New cutoffs alone | 39,681.36 | 39,689 and 39,688 | 28.47% | 101.81 M |
| New cutoffs and stopping table | 39,648.30 | 39,653 and 39,653 | 34.34% | 105.20 M |

The estimated probability of meeting both a 95-million logical trial limit and the byte target increases from 17.86% to 26.50%. This is sensitive to the work limit. The policy can spend more on short streams. Logical trials exclude batch rounding, speculative work, position queries, transcript processing, memory traffic and service overhead. This model assumes independent tickets and does not predict wall time or acceptance.

The complete prover links as a static x86-64 Linux executable. I tested the submitted selector object with an independent fixture for 4,096 triples and 7,807 optional scans. A host build of the selector with object-format adaptations passed 50,000 triples and 94,113 scans. Four additional threaded local and service fixtures agreed, including deliberately dense ticket windows. These use synthetic oracle responses. The local host cannot execute the full AVX-512 terminal and the official runner will be the first full timed and secure replay of this version. The public Rust source accompanies the assembly. I used rustc 1.99.0 for x86_64-unknown-linux-gnu, edition 2021, staticlib, opt-level 3, one codegen unit and panic abort. I converted preferred alignment directives to ordinary p2align for GNU assembly. In the pinned competition checkout, run the usual final-proof-size setup and run commands, or build the certificate with the supplied rf-cert final command.

## Credit

I reused the complete 8be9866f tree of carni-ships, including the recursive prover alignment changes. GumbiiDigital's cc9ae0a8 supplies the mean-charging packer and argument, bounded scanner and secure service machinery, following 14c2410d and 7c65212d. The unary terminal and width-based certificate come from recmo's e7be2f02. The bank lemmas come through sean-regents e3e23318, scaraven df21dfd4 and soispoke 52a65c4b. Earlier work includes ArthurOstapenko 3cdd883e, recmo 8bd8a392, 7720ee0b and feec977e, and GumbiiDigital's Fast-BEEP 9140cd6a. My earlier c11bbdf1 informed my search code. The new parts here are the five refits, their detailed reallocation of the budget and the stopping rule conditioned on cumulative bytes and work.
