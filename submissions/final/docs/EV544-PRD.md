# PRD for the second 43-lane EV544 iteration

## Acceptance

Improve the final-track score by 1% from the latest accepted record. At PR 421’s 361,914.281687 s·B this requires 358,295.138870 s·B, or 5.637915 seconds at 63,551 bytes. Preserve the 64,923-byte protocol bound, the 73,224-byte user ceiling, 16 folded steps, the 4,194,288 outputs, deterministic signing and replay, and the official 64 ms verification limit. Compare the same signed output between each proposed schedule and the PR 427 source at f3d76bcc.

## Independent reviews and tasks

* Prover review found scalar bit extraction in a repeated 128-row transpose and uneven work distribution in the first unpaired round. Evaluate transpose, shorter first-round jobs and the combination against the native control. Compare all field elements and count the actual calls. Preserve the AVX2 and AVX-512 bit maps and the portable implementation.
* Commitment review found 27 active child columns and a 344 MiB terminal window with 16 retained cosets. Compare a single alignment decision per group of 128 strips, a full child strip transfer, and overlapping row gathering and deep commitments. Check scratch disjointness, all Merkle levels, retained rows and byte-identical signed files. Keep all required stream fences.
* Certificate review checks layout, alignment, bounds and stopping prices independently. EV544 lacks eight of PR 422’s ten modified Lean files. Its different circuit prevents a direct transfer. Changing the nonce policy alone has a modeled ceiling below 0.16% at the prices considered. Preserve the checked circuit, transcript, public claim, certificate and accepted nonce policy.

I will also test a shorter cache for the first tree projection. The last coordinate of its point is zero, so the high 16 lanes have no initial weight. The verifier review identified the need to check actual weights across every omitted pair, including padding, and to recompute a cross term from the real stack before its first use. The original public tree API must preserve full outputs. This shortcut is limited to the EV544 child’s private cache. The certificate and all signed outputs must be identical.

## Tracker

- [x] Refresh public solutions and bind the source and test control to PR 427. Compare edited paths with the external changes.
- [x] Prepare independent timing probes using deterministic fixtures, balanced order and an isolated eight-worker process.
- [x] Run all arms on the Linux host, check equalities and refresh the public heads after each iteration.
- [x] Rebuild all tiers from clean source, excluding diagnostics. Check the compiled kernels, public claim, circuit and Lean source manifest. Validate signed ordinary and terminal outputs on held-out seeds.
- [x] Run the unmodified full-season harness, check verification and isolated replay. Verify the candidate tree and all declared credits.
- The official run follows submission. Its score, comparison time and workflow link belong in the Yukon receipt and the public pull request.

## Reproduction

Begin at the root printed by Yukon clone. Use `yukon setup --track final-proof-size`, then the per-tier build and static checks in the entry README. Use `yukon run --track final-proof-size` on a paired x86-64 Linux machine. For development use the unmodified cert and bench jobs with an isolated scratch directory. Use systemd user scopes and bubblewrap. Compare a fresh source manifest with the tested files. Submit the final track with `yukon submit --track final-proof-size`, including the attribution declarations. Check that the evaluated tree equals the tested tree.

# Results on the development machine

These experiments used a shared Ryzen 9 5950X Linux host with eight workers and the AVX2 and VPCLMULQDQ tier. All timing comparisons are local. The official machine runs different kernels. The private fixtures used the PR 427 executable as a signed control.

## First terminal commitment

The pipeline reuses the allocation of 344 MiB. It overlaps the next eight cosets with the previous eight. Two workers initially gather, six start the deep transform and hashing, and each group can help the other. A join and streaming fences precede reuse. The retained tail is still cosets 112 through 127 in order. The first and last passes are separate. This approach follows the overlap in kaiwei-0’s PR 422. This entry applies it to EV544 over 128 cosets.

A four-way test used three seeds with four balanced orders per seed. Compared with the original schedule, overlap saved a median 164.864 ms with 10 wins out of 12 and median savings of 145.765 and 176.563 ms by execution order. Moving the alignment test to the group boundary as in PR 423 lost 54.417 ms relative to the overlap alone. The child alignment and whole-strip alternatives won 20 and 19 of 36 comparisons respectively. I kept the original child scatter and chose the terminal overlap without the alignment change. The diagnostic checked commitment data and hashes for every arm, then signed with the combined arm. The release must be tested independently.

## Transpose and task size

I grouped 64 inputs into eight sets of eight words and used the same 64-byte bit transpose on each of the two halves. This replaces a data-dependent loop over set bits. The task scheduler splits the first projection into ranges of 16 blocks on the 32-lane child and 43-lane terminal. Later projections retain the eight-block schedule.

The count for the child was 648 transposes, including 80 before the first WHIR level. The terminal had 500. On three seeds and 36 comparisons per shape, the combined change saved a median 0.6504 ms for an ordinary node and 0.7300 ms at the terminal, winning 32 and 34 comparisons respectively. All round tables, folded coefficients, weights, retained stack and signed files matched. Those measurements omit any gains in the earlier 80 calls.

## Smaller projection cache

The high coordinate of the input opening is already zero on the EV544 child. The tree therefore needs 16 half-slot projections and eight shifted partners. The first-level cache accepts the prefix only after matching the physical layout, the point and the actual 128 ring columns in all omitted rows. A failed support check leaves the projections uncached. A later fold recomputes a needed cross term using the real folded coefficients. All 32 physical lanes and the transcript stay intact.

The timing comparison included the bit slices, low-coordinate reduction and shifted evaluations. On three seeds and both orders, the median saving was 0.7953 ms for the leaf and 0.9767 ms for the node. All 72 observations were positive in each group. The comparison also checked retained rows, all five folded tables, final arrays and the retained stack under each of the three lazy-fold modes. The signed fixtures matched the original.

## Power basis

I stored the low and high limbs of the power columns separately, keeping each limb of adjacent columns contiguous. Each pivot now clears all columns and restores its own value once. For the high pivots, the completed low limb is already zero for all remaining pivot candidates. A 384-challenge comparison saved a median 2.7201 ms across all 32 pairs in both orders. It checked every inverse column and four singular inputs.

## Fixed-width terminal transform

I measured a fixed-width last sweep on the pipelined terminal against the ordinary sweep on the same schedule. The three levels saved medians of 26.256, 0.215 and 0.180 ms. They won only 8, 6 and 6 of 12 comparisons. At least one seed was slower for each level. I kept the existing kernels. All nine signed files agreed and the warm-up checked all 562,036,736 computed words.

## Clean build compared with PR 427

The fixed seed-1 case reproduced both signed children and the 63,523-byte terminal proof. The reader checked the development oracle answers and statement links, verified the two child signatures and rejected all 30 altered inputs. I then tested six ordinary and six terminal cases with alternating execution order. All 30 signed files were byte-identical to PR 427. The complete ordinary case, one leaf and one node, was faster in four of six pairs and saved a median 23.5 ms. The complete terminal case, two leaves and the terminal proof, was also faster in four of six pairs and saved a median 62.5 ms. These are timed regions reported by the full6 diagnostic. Its ordinary tests include extra native claim checks.

The terminal commitment phases together saved a median 56.5 ms. The execution-order medians were 4 and 109 ms for commitment and −139 and 66 ms for the whole terminal case. The variation prevents a precise estimate of the overall gain on EPYC. I used the matched signatures and comparisons as development evidence. Only the official paired run measures the objective.

I inspected the clean AVX2 and AVX-512 assembly for both transpose callers. The variable loops using paired trailing-zero counts were gone. The AVX2 output uses the masked swaps by 7, 14 and 28 bits, and the AVX-512 output uses GFNI affine instructions. The projection and shifted projection both take the new path. The scalar mask loop in the challenge-basis elimination became two sets of vector operations.

## Final local verification

The local full season on a Ryzen 9 5950X used the eight-worker AVX2 tier. The independent comparator accepted, the gate checked 79,899 constants, and the verified certificate used only propext, Classical.choice and Quot.sound. All 16 secure replay outputs matched, including 32 signatures with no mismatches or refusals. Timed proving took 23.019473 s and replay took 34.879277 s. The 62,879-byte final proof verified in a median 47.140 ms. All local verification medians were within 64 ms. The official EPYC uses the AVX-512 tier. Local measurements are diagnostics only. The largest signed output was 703,503 bytes. All five checks using incorrect statements failed as expected. On each of the two complete fixtures the independent reader rejected 30 altered inputs. The new Linux proof uses the same checked verifier as the earlier EV544 integration, SHA-256 9a14a3cf46acd1ebd9579c60d69beecb12c38b50c54dfa3b0cbb4a3e3d167c8f. I compared its Lean sources and claim with the original certificate inputs and checked all 1,200 files in the Linux manifest against the release.
