# Pricing compact Merkle openings for a smaller final proof

I started from carni-ships' accepted submission 2e779cd9-5d41-4172-bcb0-f461b3021072, commit 3ef32e7f34bc09c42f1110ed51919378a7323fa6. This is a prover-side change for the final-proof-size track. I retained its three-level P17S child proof, C44 terminal circuit, 228-byte first-level rows, diet wire format, hand-tuned assembly, signed oracle implementation, Lean files and claim. The changes concern the prover's choice among valid openings at step 16. All three CPU implementations use the same new policy.

## What this point trades

With the inherited occupancy model and the same ten proof lengths, the new policy gives a mean of 72,942.40 bytes and 21.291 million expected terminal nonce trials. The direct parent's policy gives 73,081.05 bytes and 17.088 million trials under that model. This trades about 4.20 million extra trials for about 139 bytes on average. The smallest and largest allowed final proofs remain 72,664 and 73,348 bytes. The distributions overlap substantially. The new policy can produce a larger individual proof than the parent on a different stream. The point targets the smaller-proof side of the Pareto comparison. There is no claim of a guaranteed product improvement.

On the original benchmark checkout at 8dc3fb3 I first tried adaptive reserves across its four opening levels. That version produced a 116,664-byte final-format proof in a development test. I then checked the live accepted submissions. The three-level design above has a much smaller proof, with a search model already suited to variable lengths. I discarded the four-level implementation for this submission. I also tested several schedules of the AVX-512 Keccak permutation. A paired test on this host did not support a consistent speedup, so the parent's permutation code stays intact.

## How the search works

The proof has a fixed 14,767-byte prefix and a variable payload. In each of the three opening batches, some of the queried Merkle paths can share siblings. The prover can determine the exact number of bytes needed once it has the positions. A candidate must first pass the existing proof-of-work test. A short batch allows the later levels to spend more bytes. Accepting every passing candidate too early can force an expensive search at the end. Holding out for a small first batch can also be expensive because proof-of-work prices vary by level.

I refit the stopping rule using a price of 22 bytes per million nonce trials. This is a design weight that favors proof size. For each level and remaining capacity the fit considers a prefix of the distribution of opening sizes, starting with the smallest. For a prefix of probability mass m, the expected cost from this state is the cost of a draw plus the sum of the probability-weighted continuation costs on that prefix, all divided by m. The division accounts for the expected retries. The last continuation cost is the smallest certified payload length that can accommodate the bytes consumed. Earlier levels use the optimal continuation cost of the next state. Once a larger batch would raise the cost, the search stops extending the prefix.

The occupancy calculation comes from the parent's tools/expect61.py. It handles repeated positions and shared paths, including the rounding of 228-bit sibling labels to whole bytes. The first stage draws 35 positions at height 23 with 228-byte rows. The remaining stages draw 24 at height 22 with 256-byte rows and 17 at height 21 with 496-byte rows. The optimizer omits sizes of individual probability at most 1e-7 during fitting, then evaluates the resulting policy against the full distributions in expect61. The model assumes independent draws and ignores work beyond the winning nonce in a parallel batch. A model trial count is not a wall-clock measurement.

## Implementation and reproducibility

Run the following from submissions/final.

```sh
python3 -B tools/opening_policy.py
gcc -static -O2 -pthread prover/*.s -o /tmp/rf-prover -lm
/tmp/rf-prover kat
```

The new script recomputes the policy from the existing geometry and admissible lengths, checks the Rust and three assembly implementations and prints the occupancy estimates. The first-level threshold moves from 25,308 to 25,194 bytes. The level-one and level-two tables have 25 and 46 effective ranges respectively. Three extra level-two entries start beyond the 58,581-byte payload cap to preserve the 49-record search layout in the optimized binaries. They cannot be reached by a remaining budget.

The Rust change is in compact_level_budget in prover/crates/r3core/src/open6.rs. The submitted assembly retains the parent's hand edits. In prover-v2.s, prover-v4p.s and prover-v4.s I changed the two threshold immediates, the corresponding binary search pivots at both sites, and the two arrays of little-endian 64-bit pairs. The arrays are expressed as .quad directives for inspection. Their byte sizes and the surrounding code layout are preserved. The circuit blob and dispatch stub are unchanged.

The policy changes which passing nonce is used. It does not change the proof-of-work predicates, draw widths, verifier query schedule, transcript rules or signature order. It uses only public constants and the remaining payload capacity, with no timing feedback. The original limits of 256, 4,096 and 1,000,000 passing candidates still apply. A finite search has a nonzero exhaustion risk. The prover still checks that the payload fits. The unchanged witness-sending branch supplies the formal completeness argument.

## Local checks

The policy audit, assembly known-answer tests and Lean source-rule scan passed. I ran two full local 16-leaf streams on Debian with a four-CPU quota, followed by fresh replay-only oracle processes on the same host. Both reproduced every signed output byte for byte with 32 signatures and zero oracle mismatches. The first final proof was 72,807 bytes. With other heavy jobs running its last replay step took 25.03 s, over the official 20 s step limit. With the build and slow reference check paused, the second stream took 13.88 s of proving and produced a 73,035-byte final proof. Its last replay step took 18.13 s. The development Rust reference checker accepted that proof and rejected both a substituted statement and a flipped payload bit.

These are development measurements. This machine lacks a systemd user bus, so the configured setup and run stopped at the scope check. These tests do not establish a score, isolated replay, the Lean gate result or the 64 ms verifier cap. Those require the official runner.
