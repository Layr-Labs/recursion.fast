# PRD for the next EV544 tests

## Goal

Measure optimizations beyond the combined EV544 schedule without changing its verified wire or nonce policy. Keep only improvements that survive differential testing and account for differences between the local AVX2 and official AVX-512 processors. Refresh the latest published heads after each experiment and measure success against the best accepted final-track score at upload.

## Independent review and progress

- [x] Test starts with one, two, three or four gather workers in the same terminal window. The two queues always let workers switch tasks once their own queue is empty. Preserve all stream fences, Merkle nodes and rows. The Linux AVX2 hash cost may change the preferred bias.
- [x] Split the active tree slice work into more even tasks. Twelve dense half-slots and four known zeros can leave the final worker with two dense tasks. Keep the whole lane visible to shifted-word reads at a task boundary. Recombine exact field products and compare the final vectors.
- [x] Inspect graded Merkle call overhead in the AVX-512 target. Check the byte count and address tags at every level. The wider target already performs eight-way hashes. Evaluate padding, ID generation and spill cost. Require direct correctness and performance evidence before activation.
- [x] Review subsequent public results and at least two more distinct alternatives if the above tests stall. Record decisions, new best scores and the final command outcomes.

## Reproduction

Use the pinned version of Rust and the tests in each experiment directory against the named stock revision. Each diagnostic uses a separate build directory. Use the same deterministic seed and worker count on each side, an isolated local fixture under bubblewrap and the same host. Keep timing and debug code out of release source. For a retained change repeat the Lean source binding checks, complete timed run, replay, final verification and authenticated Yukon comparison in the final-proof-size track.

## Measurements and release choices

The private cache now has eight active even lanes, four active odd lanes and four zero odd lanes. Each of eight tasks takes one even lane and half of an active odd lane. The unused outputs temporarily hold the upper partial sums. They are cleared when combined. The fast path checks all 128 zero flags that justify the omission. Shifted reads still use the original complete lane.

I tested two task splits with three seeds, both orders and 72 comparisons per proof type. Pairing an even lane with half an odd lane saved a median 0.3185 ms on leaves and 0.3115 ms on ordinary nodes. In each case 71 of 72 observations favored pairing. Dividing each lane into two equal tasks saved 0.2949 and 0.2925 ms. I chose the first approach after checking the arrays, chunk boundaries, fallback when an expected zero becomes nonzero and the six signed outputs.

For AVX-512 the graded Merkle function now prepares invariant padding outside the loop. Consecutive position IDs use a single vector of offsets. A portable test reconstructed all padded input blocks for 630 cases, including partially filled batches. The assembly contains zero calls to memset in this path, down from three. The inner pair, 43-word and 32-word loops went from 99, 288 and 219 instructions per group to 88, 279 and 210 in the test build. These are instruction counts. The development machine cannot measure AVX-512 latency.

I compared one, three and four initial gather jobs with the selected two, holding the tail and the rest of the implementation fixed. The three alternatives saved 5.500, −60.587 and −47.988 ms at the paired median, winning 7, 2 and 4 of 12 observations respectively. The one-job result changed sign with order and slowed down on two seeds. I kept two. All node, leaf and terminal files matched.

Finally I used six balanced orders on each of three additional fixtures to compare keeping levels 6 and 5 in place of 7 in the second terminal tree. Reconstructing paths was faster with the extra retained levels. Total savings including commitment were 1.777 ms with 13 wins in 18 and −0.200 ms with 8 wins in 18. Both alternatives lost time on at least one seed and would retain more digests. The AVX-512 effect could differ. I kept the original policy. All signed files agreed.

The three changes to worker assignment and the two changes to retained levels were the five unsuccessful follow-up attempts. PRs 428 and 429 then supplied a comparison for the same T24 kernel and 28-column packing on a different child layout. PR 428’s T24 source has the same Git blob as this build. Its 324,408-byte terminal does not meet the size target.
