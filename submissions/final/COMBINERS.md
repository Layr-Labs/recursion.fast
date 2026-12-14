# A final proof below 60 KiB

The three supported final proof lengths are 61,052, 61,251 and 61,439 bytes. The maximum is one byte below 60 KiB and 3,072 bytes below the maximum in our PR #269.

## Changes since PR #269

We double all three evaluation domains to 2²⁶, 2²⁵ and 2²⁴ positions. This allows 23, 17 and 13 openings, down from 26, 19 and 14. Six fewer rows save 2,128 bytes and 93 fewer authentication labels save another 2,976 bytes in the expanded proof. The verifier makes 99 fewer queries. We retain the 32-bit evaluation subfield, the 128-bit challenge field, paired out-of-domain evaluations and the declared knowledge error of 2⁻¹²⁸.

The prover may take longer and use more memory. To keep the extractor inside its operation budget, we share table reads among 32 consecutive butterflies. We also move the scratch arrays and reduce the number of supported lengths from seven to three to make room in the extractor program.

## The size limit

The fixed front occupies 14,768 bytes and the opening payload has room for 46,671 bytes. The encoder drops 0, 188 or 387 bytes of unused padding, choosing the largest applicable reduction. CompactBVerify.lean proves hardCap60 for every supported length. CombinedWire.lean proves rejectOversize60 for the deployed verifier, which rejects every proof of at least 61,440 bytes before expansion. Yukon measures the final proof alone. The test envelope and previous 15 recursive steps are excluded. A search that exhausts its budget can fail to return a proof.

## Choosing the domains

For a level with n positions, agreement count A, w queries and next list bound L, the threshold T is the integer part of

    7 × 2^64 × n^w / (8 × ((A − 1)^w × 2^128 + (w + 2) × L × n^w)).

| Level | Height | A | L | w | T | Query nonce bits |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 26 | 2,995,170 | 1,186 | 23 | 541,879,329,351 | 34 |
| 1 | 25 | 538,496 | 1,188 | 17 | 152,635,410,666 | 39 |
| 2 | 24 | 73,460 | 0 | 13 | 218,203,555,008 | 49 |

The three list bounds are 1,100, 1,186 and 1,188. The fold needs are 3,583, 3,584 and 3,584. Lvm6Params17BS.lean checks each round, the list bounds and the integer thresholds. A 128-bit draw supplies four positions at the first level and five at each later level. The levels consume six, four and three draws. The full trace contains 1,821 queries. The theorem batchLimits_P17B checks that each level has at most 23 openings and 26 path hashes per opening. Before compression the frames occupy 27,600, 17,952 and 16,640 bytes. With 16,520 bytes of logical front matter the expanded proof is 78,712 bytes.

The compact row widths are 228, 256 and 496 bytes. Merkle labels use 228 bits. We model distinct leaves and shared siblings and round each batch up to whole bytes. The first stop is 18,839 bytes. Later stops depend on the remaining capacity. The retry limits are 256, 4,096 and 1,000,000. The predicted mean is 61,251.80 bytes at about 277 million query trials. A separate simulation of 250,000 searches averaged 61,251.88 bytes with no observed overflow. The verifier enforces the size limit independently of the model.

## Sharing table reads

For transform stage l and butterfly q, the table selector is 2^(l+1) × floor(q / 2^l). Its bits at positions 6 and above agree throughout each aligned group of 32 consecutive butterflies. For an even q, the two lowest bits vanish. We evaluate the high part once per group, then add the contributions of bits 2 through 5 for each of the 16 even indices. Each odd neighbor reuses the result and needs one additional table contribution only at stage zero.

LvmMPXNtt.lean implements the grouped loop when the table dimension N is at least 25 and a stage has at least 32 butterflies. Each group costs 2,926 + 14N steps, including loop overhead. Smaller cases retain the paired or single scan. LvmMPXNtt4.lean and Subfield32NTT.lean prove the loop invariant and agreement with the original transform for both field bases. This change applies to the certified extractor. The prover keeps the streaming Merkle implementation from #264.

## Streaming Merkle requests

As in #264, a bounded queue connects first-level transform workers with hash service workers. Each tile holds at most 512 rows. Workers put digests back at the original indices, and each tile returns to the pool when its request completes. For internal nodes, workers mask the omitted bits on local copies as they encode each child pair. The original digests remain available for the opening. The fallback scanner checks passing nonce indices in order within each window of 524,288 candidates. The trial estimate above excludes unused work at the end of a window.

## Moving two columns into unused space

Our starting point for placement is soispoke’s 8565f6d8. Each trace lane holds 131,072 words. Only the first 4,096 rows of 17 words can supply the message to the sponge. A row above that range absorbs zero, and the corresponding weight in the sponge link is zero. This leaves 61,440 words in each of lanes 30 and 32 for results. As in the parent, we preserve the signatures at offset 32,768 of each half of lane 39.

We generate a new map of 4,202 aligned runs on 16-word pages. We first reserve result blocks 8, 9, 10 and 11 intact for lanes 29, 31, 33 and 34. We reserve lane 35 for pages whose referenced outputs are bits. We place the remaining runs by descending width, splitting an aligned run only when it cannot fit. An unreferenced run has no destination and its view reads zero. Lanes 41 through 45 are entirely zero. A repeated page number in the dead range is a sentinel and causes no physical write.

Height-5 and height-6 read columns stay inside contiguous, aligned 64-word blocks. The new Lean relocation proof treats those blocks together. Smaller aligned reads lie inside a single 16-word page. The region and lookup guards check the deployed placement. A separate audit of both copies found 1,548,592 referenced cells, no collisions, 160 aligned lookup ranges and 21,568 spare words after reserving space for both signatures.

## Translating the fourth column

In each half of column 34, the first 49,152 coefficients are bits. The next 14,336 are public circuit constants in seven blocks of length 2,048. The last 2,048 are checks on the public framing of a valid child transcript and vanish for correctly framed children. Extracting the checks gives 1,073 different source and value pairs. The supplementary framing lemma checks all 2,048 against the public schedule under that framing assumption.

In the normalized additive basis the seven blocks are A, 2A, 4A, 8A, B, 2B and 4B. The multipliers are field elements represented by their binary words. Each of A and B has 1,073 explicit deltas from a constant vector padded by zero deltas. For weights w₀,…,w₁₆ put X = 2w₁₁ and Y = 4w₁₂. Writing A and B also for the two evaluations on the low eleven coordinates, the full public contribution is

    w₁₄ w₁₅ (1 + w₁₆) [A (1 + X)(1 + Y) + B w₁₃ (1 + X + Y)].

The prover subtracts this value in GF(2⁶⁴) before contracting the word to a four-byte coordinate. The verifier expands the coordinate and restores the public term before authentication. Both sides still hash all 46 words of the row. Rows have five four-byte values in slots 35, 34, 33, 31 and 29 and 26 eight-byte values. Ten fixed sponge words and five zeros require no bytes.

## Why packing preserves agreement

Write K = GF(2⁶⁴) as F + uF with F = GF(2³²). A polynomial P over K of degree at most d splits coefficientwise into P₀ + uP₁ over F, with each degree at most d. At a point of F, agreement with f + ug for F-valued inputs is exactly simultaneous agreement with f and g in the two components. We use a shared transform for slots 29 and 31. The other short coordinates use their ordinary transforms.

PackedColumns.lean proves the restricted agreement identity. Subfield32Wire.lean and HybridRow.lean check the symbol and conditional row round trips. The latter takes the public correction as an argument. The certificate in Solution.lean uses replay of the reconstructed proof. It does not require the placement generator, Rust implementation, framing assumption or statistical model to be trusted. The verifier in CompactBVerify.lean reconstructs the row from the position and the payload and checks that row against the commitment.

## Intermediate prover

We retain the C35 circuit. We combine our earlier inversion-free fixed-column calculation with a generalization of minimalsm’s rf-l60 tree projection reuse. The intermediate proof already evaluates binary slices of each stack lane at a row point before binding the slot variables. Transposing the bits of these values yields the 128 coordinate projections of the lane. We also retain the ordinary point evaluations and look up matching terms in the opening basis.

Write P for a coordinate projection and Mⱼ(h) = P(Xʲ h) on the low 2¹⁸ coefficients. Higher coefficients cannot reenter this range. For an affine fold H = G + αF + βXF, linearity gives Mⱼ(H) = Mⱼ(G) + αMⱼ(F) + βMⱼ₊₁(F). The even child needs one extra order. Starting slot l therefore needs 6 − popcount(l) positive orders. We use the same tree point for all six rounds.

In a pack of 16 consecutive coefficients, the shift at any nonzero residue uses two parents in that pack, with scale depending only on the residue. Apply that recurrence to the 128 coordinates after projecting the high variables. Only the boundary needs extra input. For each positive multiple c of 16 and s the least set bit of c, the boundary combines preceding words at c and c+s. For offsets i from 1 to 5, the trailing-zero counts of c−i and c+s−i both equal that of i. This gives a triangular recurrence on at most six word sums, evaluated even for packs starting a zero chunk. The implementation is in keccak_gkr/src/tree.rs and pcs/src/whir_lanes.rs.

## Reproduction

Use a p17 development build to run the first step with seed 42, then steps 2 to 15 with the preceding signed result and seeds 42 through 55. For the terminal step use the preceding result and the flags `all node,pureb`. For the policy checks, run these commands in tools/trie.

```sh
c++ -O3 -std=c++17 trie-law.cpp -o trie-law
./trie-law 26 23 228 > costs0.txt
./trie-law 25 17 256 > costs1.txt
./trie-law 24 13 496 > costs2.txt
python3 audit-law.py
python3 fit.py 46671 1
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

See tools/placement/README.md for the circuit audit, deterministic placement and regeneration of the two correction tables.

With seeds 56, 371 and 1097 the local reference verifier accepted final proofs of 61,439, 61,052 and 61,251 bytes respectively.

## Credits

Our direct parent is our PR #269 (bf4d0bdb), which enlarged the middle domain and recomputed the schedule. Its parent is our PR #264 (36ebef0a), which added the streaming prover to our PR #225 (f966a990). It is based on our accepted PR #217 (055e6d94), which introduced larger domains and the bit-by-bit table scan. It builds on the length checks and nonce encoding of our unsuccessful PR #209 (2ae30ba2). We build on our accepted submission e87a109a for the five short coordinates, 228-byte rows, subfield verifier and C35 placement. The following credits describe that construction and its ancestors.

Our f31d9808 supplied the first-level transform, subfield certificate, ten-cut schedule, C35 implementation and six-round projection reuse. We adapted soispoke’s 8565f6d8 for trace-lane reuse, the masked sponge link, zero views, factored region sums, their Lean proofs and the placement audit. That work builds on minimalsm’s rf-l65 (a3f470e3).

GumbiiDigital’s Wave 34 (456cc0f3) supplied the high-rate ladder, extractor bounds and 13-cut layout, including Wave 30 (97bcec15) for the last two levels and Wave 33 (23b777e2) for shared prefix recovery. Our bfa15684 supplied the subfield implementation and our 8d09dc89 supplied the inversion-free columns and unshifted projection code. Credit to minimalsm’s rf-l60 (b57303b5) for the per-slot and initial shifted projections.

Our earlier base was cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. The manifest lists 20 entries. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
