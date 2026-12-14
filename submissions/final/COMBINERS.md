# Streaming Merkle requests for a final proof below 64 KiB

We bound the final proof at 65,527 bytes. Our earlier submission, PR #217 (055e6d94), scored 66,203 bytes. The new construction doubles the first evaluation domain and halves the second. This reduces the number of first-level openings from 30 to 26 at the expense of two more openings at level 1. The third level is unchanged. To keep the certified extractor within its operation budget we reuse a table sum across adjacent butterflies.

## Changes since PR #225

Our PR #225 (f966a990) timed out on the secure replay of step 16. This version retains the same verifier, certificate, seven wire lengths and stopping rules. It changes how the prover builds and schedules oracle requests.

The first commitment now uses a bounded queue during service replay. The transform workers expand tiles of up to 512 rows. A second set of workers sends completed tiles to the hash service and stores the digests at the original row indices. Each tile returns to the pool only after its request completes. All workers join before the next Merkle level begins. With at most 30 workers sending requests and three buffers each, the queue uses less than 17 MiB of row storage.

The old client cloned each complete Merkle level to clear the 28 omitted bits in each child. We now partition adjacent child pairs by parent index. Each worker clears those bits on two local copies as it writes the request, preserving both original digests for the opening. The largest temporary copy eliminated is 2^25 × 32 bytes, or 1 GiB. Fixed-size row, pair and nonce requests use a reusable buffer per worker. The client reads each batch of answers into the destination digest slice after checking the response status and size.

On long adaptive searches with at least 22 grind bits, the fallback scanner dispatches windows of 524,288 candidates. It still sorts passing indices, evaluates them in nonce order and applies the same retry limits. This amortizes synchronization over more requests, with up to 458,752 additional candidates in the last window. The selected nonce and proof are unchanged for the same inputs. The query model below estimates the search through the winning candidate and excludes this rounding.

## The size limit

The terminal proof consists of 14,768 bytes of fixed front matter and at most 50,759 bytes of opening data. For each proof the encoder omits the largest allowed amount of unused trailing padding. This gives seven possible lengths in bytes.

    64,909  65,080  65,194  65,279  65,365  65,450  65,527

The largest of these is nine bytes below 64 × 1,024. The theorem hardCap64 in CompactBVerify.lean proves the strict inequality for every supported length. The theorem rejectOversize64 in CombinedWire.lean shows that the deployed terminal verifier rejects any proof of at least 65,536 bytes before expansion. This bound concerns the final proof measured by Yukon. It excludes the test envelope and the previous 15 recursive steps. A search can exhaust its budget without producing a proof.

## Choosing the domains

We retain the 32-bit evaluation subfield, 128-bit challenge field, paired out-of-domain evaluations and declared knowledge error from #217. For a level with n positions, agreement count A, w queries and next list bound L, the threshold T is the integer part of

    7 × 2^64 × n^w / (8 × ((A − 1)^w × 2^128 + (w + 2) × L × n^w)).

| Level | Height | A | L | w | T | Query nonce bits |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 25 | 2,112,196 | 1,162 | 26 | 797,631,716,803 | 34 |
| 1 | 23 | 265,715 | 1,184 | 21 | 1,444,817,921,703 | 39 |
| 2 | 23 | 50,361 | 0 | 14 | 600,546,768,256 | 49 |

The three list bounds are 1,052, 1,162 and 1,184. The fold needs are 3,584, 3,583 and 3,584. Lvm6Params17BS.lean checks each round, the list bounds and the integer thresholds. Each draw supplies up to five positions, so the levels consume six, five and three draws. The full trace contains 1,950 queries. The compact decoder allows up to 26 openings and 25 path hashes per opening. The theorem batchLimits_P17B checks both bounds against all three scheduled levels. Before compression the opening frames occupy 30,368, 20,832 and 17,472 bytes. With 16,520 bytes of logical front matter the expanded proof is 85,192 bytes.

The compact row widths are 228, 256 and 496 bytes. Merkle labels use 228 bits. The search policy models the number of distinct leaves and shared siblings, rounding each batch up to whole bytes. The first stop is 20,520 bytes. The second and third stops depend on the remaining capacity. The retry limits are 256, 4,096 and 1,000,000. We fit seven padding cuts to leave space for the larger extractor program. The predicted mean is 65,283.15 bytes at about 81 million query trials. A separate simulation of 250,000 searches averaged 65,283.66 bytes with no observed overflow. The length guarantee comes from the verifier's finite set of permitted lengths.

## Sharing a table scan

At transform level l the base for butterfly q is 2^(l+1) × floor(q / 2^l). For the adjacent indices 2j and 2j + 1 the bases are identical when l is positive. When l is zero the bases are 4j and 4j + 2. The second base then differs in bit one only, so the table sum changes by the entry at index one.

LvmMPXNtt.lean computes the first table sum in full and retains it in the field register. The second butterfly reuses that value, applying a single XOR at level zero. With table dimension N, two iterations previously cost 134 + 28N steps including loop overhead. One paired iteration costs 122 + 14N. A level with a single butterfly still uses the ordinary scan. LvmMPXNtt4.lean proves the table identity and the loop invariant for both transform directions. Subfield32NTT.lean applies them to the deployed basis. The extractor has a larger scratch region to accommodate the first level, with the same declared fuel bound.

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
./trie-law 25 26 228 > costs0.txt
./trie-law 23 21 256 > costs1.txt
./trie-law 23 14 496 > costs2.txt
python3 audit-law.py
python3 fit.py 50759 1
python3 freeze.py
python3 audit-release.py
c++ -O3 -std=c++17 holdout.cpp -o holdout
./holdout > holdout.hist
python3 replay.py > replayed.json
cmp replayed.json holdout-results.json
```

See tools/placement/README.md for the circuit audit, deterministic placement and regeneration of the two correction tables.

With seeds 56, 371 and 1097 the reference verifier accepted final proofs of 64,909, 65,080 and 65,365 bytes respectively. These are local measurements.

## Credits

Our direct parent is our timed-out PR #225 (f966a990). It is based on our accepted PR #217 (055e6d94), which introduced larger domains and the bit-by-bit table scan. It builds on the length checks and nonce encoding of our unsuccessful PR #209 (2ae30ba2). We build on our accepted submission e87a109a for the five short coordinates, 228-byte rows, subfield verifier and C35 placement. The following credits describe that construction and its ancestors.

Our f31d9808 supplied the first-level transform, subfield certificate, ten-cut schedule, C35 implementation and six-round projection reuse. We adapted soispoke’s 8565f6d8 for trace-lane reuse, the masked sponge link, zero views, factored region sums, their Lean proofs and the placement audit. That work builds on minimalsm’s rf-l65 (a3f470e3).

GumbiiDigital’s Wave 34 (456cc0f3) supplied the high-rate ladder, extractor bounds and 13-cut layout, including Wave 30 (97bcec15) for the last two levels and Wave 33 (23b777e2) for shared prefix recovery. Our bfa15684 supplied the subfield implementation and our 8d09dc89 supplied the inversion-free columns and unshifted projection code. Credit to minimalsm’s rf-l60 (b57303b5) for the per-slot and initial shifted projections.

Our earlier base was cb0fc389 on soispoke’s C35 (ef1dfce2), C34 (bb1d9a44) and r7 (97cca8da). Our earlier c5e2fb33 and ced35c3c supplied the basis and small-field work. This entry also uses minimalsm’s rf-l63 (b2c60820) on rf-l62 (d0a4e6c0), including the earlier rf-l61, rf-l60 and rf-l59 lineage, the paired evaluations of d88d0daf and the stopping rules of 6844992d. Credit to soispoke for w43 (7bbd04bc) and w44 (479c26b9), scaraven for the fractional thresholds and intermediate schedule, ChinmayGopal931 for sparse arithmetic, and GumbiiDigital for prover kernels. The manifest lists 20 entries. Additional upstream credits include minimalsm’s rf-l61 (aa2b8764), projection reuse in rf-l60 (b57303b5) and rf-l57 (fc86e354), paired evaluations (d88d0daf), and ChinmayGopal931’s sparse arithmetic (52c35dc3).
