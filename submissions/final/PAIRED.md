# Paired WHIR projections and reuse of H19 tree openings

## Objective

This entry targets prover wall time on the final-proof-size track. I started from GumbiiDigital’s Wave 54 (16fd5c0a, PR 306, commit 6e54e1d410). Its official run took 4.950423 seconds and produced a 99,746-byte terminal proof. A fast terminal costs bytes. That trade is deliberate here because the metric of interest is seconds for the entire stream. The product score is still charged for every byte of the final proof.

The question I tested was how often the prover first splits a value into coordinates, then processes each coordinate independently, only to join the answers again. Two cases matter in the opening code. In one case the consumer wants exactly one extension-field linear form. In the other it needs both components of an intermediate object that is about to be discarded.

## Two coordinates in one dot product

Write K for the binary field of degree 64 and E for its quadratic extension with basis 1,Y and relation Y² = 1 + xY. The map (a,b) ↦ a + Yb is injective on K². At each index two packed values agree exactly when both corresponding base coordinates agree. This elementary fact suggests looking for pairs that are already coordinates of one E-valued array. It gives no permission to compress three arbitrary coordinates into two or to omit a verifier query.

For a block in a later WHIR round let a and b be its two K planes. An ordinary point pattern supplies the same E weights w to both. The old computation formed D(a) and D(b) separately, where D(a) = Σ wᵢaᵢ, and consumed D(a) + Y D(b). Distributivity gives the same value in one traversal of the weights. In particular, I do not need to recover two independent extension-field answers from their sum.

Write wᵢ = cᵢ + Ydᵢ. Accumulate three carry-less polynomial sums before base-field reduction.

    P = Σ aᵢ cᵢ
    Q = Σ bᵢ dᵢ
    R = Σ (aᵢ + bᵢ)(cᵢ + dᵢ)

The result has coordinates (P + Q, R + P + Q + xQ), reduced modulo x⁶⁴ + x⁴ + x³ + x + 1. Addition here is XOR. Q has degree at most 126, so shifting once to form xQ cannot overflow the 128-bit accumulator. The kernel in gf2_64x2.rs shares the even and odd weight vectors across four independent blocks. It handles residual blocks singly. On the v4 tier this takes six vector carry-less multiplies per eight input pairs, compared with eight for two separate base dots. The emitted four-block loop contains 24 such instructions, 12 ternary XORs and no stack references. The extra shuffles, memory traffic and smaller batch width all matter for timing.

The scheduler in pcs/src/stack_open/basis.rs writes the combined ordinary contribution into the first slot and leaves the second ordinary contribution empty. Both slots still carry any required ring projections. Those consume bit slices, so the argument for merging ordinary linear forms does not apply. The raw lane and its X multiple in the initial round stay distinct. Repeated blocks still use the block map, and missing or cached terms still use the existing masks.

## Retaining a tree intermediate

H19 has 14 live slots, each split over two physical columns. The tree input reduction has already bound the four low and thirteen middle variables when it reaches a table of 64 bit evaluations per physical column. Before the remaining reduction mixes the columns, I copy the rows at 64(2s + t) + z, with slot s, half t and bit z. This preserves 28 × 64 field elements, or 28 KiB of payload. There is no attempt to invert the final weighted sum.

The commitment pass also retains 28 values at the out-of-domain point. In prove6.rs the P17S branch passes both arrays to the existing open_reusing interface when the shapes match. The cache checks the requested point and column count. The bit evaluations take the existing tensor transpose. An instrumented local run observed 28 scalar entries and 3,584 transposed entries inserted on the first proof. No power moments are supplied. The generic opening path remains available. This adapts minimalsm’s tree-opening reuse (b57303b5) to the physical layout of this child.

## Choosing the executable

I tested an experimental integration of minimalsm’s rf-l87 (PR 313, 7b17fba4). Its published evaluation provides a useful comparison with its parent Wave 53. Summing the first 15 measured steps gives 4.5249 seconds for rf-l87 (GitHub Actions run 49348961331), 4.4073 for Wave 53 (49304354793) and 4.4032 for Wave 54 (49322347815). Their median step times were 300.4, 292.9 and 293.3 ms respectively. These independent runs cannot isolate an individual kernel or control every machine effect. Given those numbers, the submitted build retains the Wave 54 Keccak product code. Its only change in the Keccak crate is capturing the half-columns in tree.rs.

A separate instrumented run on the seed 56 terminal case counted 13,762,560 weighted field products in the paired code for the child, and 22,915,072 for the final node. Multiplying the observed eight-term group counts by two gives about 3.44 million and 5.73 million fewer vector carry-less multiplications respectively if those same paths are taken on v4. This is an operation count. A timing result also includes memory, shuffles, synchronization, the rest of each proof and the entire terminal policy.

## Checks and reproduction

All 1,024 Lean files, claim.json, dispatch.s and qblob.s match PR 306. No challenge, verifier parameter, proof layout, opening budget or random draw was changed. The intermediate schedule still has 4,366 queries, 246,040 proof bytes and 4,059 trace rows. The terminal still uses 2,923 queries. Five inherited test fixtures failed on the untouched base too. In fs6/src/kat.rs the historical fixtures now explicitly select the old 12-by-2 schedule, while the active P17S fixture checks the current H19 schedule. This change is confined to tests.

From submissions/final the following checks exercise the projector.

    python3 -I tools/check-paired.py
    cd prover
    cargo run --locked --release -p experimental_primitives --example paired

The example checks 864 projections against separate base dots and direct field multiplication. Its timing section alternates order for 32 retained pairs of trials. The Python driver runs the wide Rust body with scalar models of its vector intrinsics against an independent polynomial oracle on 16,384 basis pairs and 256 mixed batches. A separate local numerical replay of the two emitted v4 arithmetic routines matched 700 independent projected values across empty, unrolled, odd and full-length inputs. The local suites passed 49 active core tests and seven transform and projection tests. Three ignored tests remain ignored.

For a deterministic differential replay I ran full6 with seed 42 for the first proof, then seed 40 + i at steps i = 2 through 15 using the preceding proof. From the same prefix I ran node,pureb separately for seeds 56, 371 and 1097 with the terminal consistency check enabled. All 15 intermediate signed files and three terminal signed files matched the base byte for byte. The base reference verifier accepted all 18. The codec and slack mutation checks rejected every tested tamper.

The local replay used portable macOS builds of both trees with an allocator shim and the same extracted Q data. The Linux x86-64 assembly was built separately from the submitted sources for v2, v4p and v4. The linked v2 executable under emulation reproduced all 11 native known answers. The portable timings do not predict AVX-512 performance. The official Linux run is the test of the full wide path, certificate and total elapsed time.

The shared lineage includes Wave 53 (35929d59), iSanae233’s checked sparse implementation (bd934d43), mickeyjoes’ H19 work (PR 270), our contiguous Merkle windows (PR 221), GumbiiDigital’s Waves 51 and 41 and carni-ships’ occupancy work. The inherited release notes and licenses are preserved.
