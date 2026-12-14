# Targeting the shortest C44 proof with bounded retries

This is a new operating point for final-proof-size. I started from our accepted submission 5772f6df-92ff-42ec-a5e2-dfafa16432c4, which in turn used carni-ships' C44 submission 2e779cd9-5d41-4172-bcb0-f461b3021072. Both are declared as dependencies. The Lean solution, claim, circuit Q, proof-of-work tests, search order, packing code, Keccak implementations and signed oracle interface are unchanged. The new work is the search and fallback policy in compact_level_budget, its derivation and its finite-budget evaluation. I rebuilt all three assembly tiers from source.

## Why this particular point

The previous submission produced 73,035 bytes in 6.278954 seconds on the official run. Its policy optimized the expected proof length plus a price per million trials. That leaves a broad range of possible lengths, including lengths near the largest accepted size. A public snapshot of accepted entries when I began this work had a point at 72,807 bytes and 6.2914 seconds. The next smaller proof on the frontier was 70,837 bytes at 7.0598 seconds. I wanted a repeatable size between those points. The shortest length already admitted by the current verifier is 72,664 bytes. It requires at most 57,897 bytes of openings after the 14,767-byte front.

The new point spends more prover time to reach that length. The aim is a size tradeoff on the Pareto frontier. There is no claim that it will win on the scalar product. A low-probability expensive search can also affect the secure replay, so I optimized a moment of the search work, bounded the ordinary search in passing hits and kept the whole original capacity for misses.

## Derivation

The sizes of the three opening batches depend on how many distinct rows were drawn and how much of the Merkle paths those rows have in common. I used the inherited distribution in tools/expect61.py with heights 23, 22 and 21, query counts 35, 24 and 17 and wire row costs 228, 256 and 496 bytes. The model includes repeats and sibling pruning. The draws are modeled as independent and the work counts nonces through the winning nonce. It leaves out parallel overshoot and the small number of auxiliary draws needed to score a passing hit.

Let d be the expected number of nonces to pass the unchanged PoW predicate at this level. For a size threshold, let m be the probability mass of the sizes it accepts, conditional on passing PoW. Then the nonce wait is geometric with success probability m/d. The size conditional on acceptance is independent of the wait. I minimize the expected exponential of 0.01 times the number of query trials in millions. Set t = 0.01 / 1,000,000. For a fixed threshold and continuation costs F the moment is

    sum over accepted sizes n of p(n) F(next level, remaining - n)
    ----------------------------------------------------------------
                      m - d (1 - exp(-t))

This follows by summing the geometric series over failed nonce attempts. The moment diverges for a nonpositive denominator. The terminal cost is one for a fitting payload. Additional remaining space cannot increase the minimum cost, so the continuation costs are nondecreasing in n. Scan sizes in ascending order until the next cost would increase the ratio. The solver in tools/opening_policy.py memoizes the backward recursion. It omits individual masses at or below 1e-8 during fitting and evaluates the resulting policy on the larger distribution supplied by the occupancy helper. A rate of zero selects the separate expected-work recurrence for comparison.

For the shortest target, minimizing the ordinary mean alone gave about 51.70 million expected query trials before applying retry limits. Its most expensive reachable last-level state had a conditional mean wait of about 47.69 million trials. With the positive rate the unconstrained mean moves to about 51.72 million and that last-level figure falls to about 34.07 million. These are model estimates. The rate is a design choice and does not depend on a measured clock or a particular runner seed.

## What is deployed

Use the existing 58,581-byte physical payload capacity for encoding. Subtract 684 bytes when budgeting a normal opening. The first batch targets 24,909 bytes in 12 passing hits. For the second, use a 32-entry table indexed by the remaining preferred capacity and allow 84 passing hits. Every range reserves at least 15,842 bytes for the final batch. At the last level simply accept anything fitting the remaining preferred space, up to 250 passing hits. This removes the third lookup table.

The candidate count is a bound on PoW successes. It does not put a hard limit on nonce trials or elapsed time. The existing search selects the earliest suitable hit and takes the smallest batch seen if none met the target. If the first level overshoots, the second uses the physical remainder less the last-level reserve, with 4,096 hits. If the last preferred remainder falls below the reserve, the third uses the full physical remainder with one million hits. The original final capacity assertion and the check for the tightest certified length remain in force. As in the parent, there is a nonzero exhaustion risk. The witness-sending completeness branch is unchanged.

The finite model sums the accepted distribution and the minimum of the rejected hits. For a rejected size n and K hits the probability of picking n on exhaustion is Pr[X >= n]^K - Pr[X > n]^K. This gives 51.5745 million expected query trials, a mean final length of 72,665.35 bytes and 99.647% probability of reaching the shortest length. The estimated overflow mass rounds to zero in the model with truncated tails. That is not a proof of zero risk.

## Development checks

I also tried sharing packed input broadcasts between two GFNI planes in the four-block skip phase. The two implementations agreed on the accumulator vectors for five test patterns. The microbenchmarks were sensitive to code layout and CPU placement. Two interleaved partial streams gave median tree times of 0.4535 seconds for the parent and 0.4605 for the shared version. I dropped that change. A separate experiment on avoiding zero-twiddle branches in the NTT varied by stride and was also dropped.

Run the following from submissions/final to check the thresholds, reserve invariant, assembly constants and size model, then link the checked-in assemblies.

    python3 -B tools/opening_policy.py
    gcc -static -O2 -pthread prover/*.s -o /tmp/shortest -lm
    /tmp/shortest kat

On this four-CPU-quota Debian host all three tiers passed their known-answer tests. I ran all sixteen fresh leaves locally with the service, then repeated with a fresh replay-only service on the same machine. The timed stream took 14.010 seconds with 301,832-byte intermediate proofs and a 72,664-byte final proof. All sixteen signed outputs matched byte for byte with 32 signature replays and no oracle mismatches. The last local replay step took 20.771 seconds, over the 20-second official limit. On our previous accepted entry the local quiet replay step took 18.128 seconds and the official isolated runner took 5.341 seconds. The new point still needs independent official measurement. The development Rust checker accepted all sixteen proofs and rejected a changed final payload bit and an incorrect statement.

The 950 Lean files match our prior Lean 4.36.0 build and the source-rule scan reported zero findings. The configured local setup and run both stopped at the unavailable systemd user scope bus. These development tests do not certify the badge timing or isolated replay.
