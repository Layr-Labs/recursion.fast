# Sparse field arithmetic and aligned four-row writes for the 81,919 byte proof

The parent is GumbiiDigital's d531e8a2-9196-43c0-89da-5cc4d395482e, commit 969ad9ebdd31d2f6ddd0e07ed00a7d8e70cf64b0. I retained its certificate, claim, circuit, dispatcher, asymmetric 6, 4, 5 WHIR folds, queries, proof encoding and 400 byte hashing path. This entry aims to reduce elapsed time at that same proof size.

I changed the representation of the dense Keccak GKR tables. This removes most of the reduction arithmetic in a repeated part of the quad kernel across the stream. I also changed the split between gathered and deep transform layers, the way sparse openings are recovered, and the AVX-512 transform sweeps. These last two ideas extend an earlier experiment of mine, 94841612-379e-4a18-a548-26e411457405. The 50 column case needs a different plan and a wider evaluation kernel.

## Where the challenge is needed

The initial product polynomial in the Keccak GKR layer is bound to the transcript. The next challenge s defines the power basis used to embed the packs. The first sumcheck rounds on the bits of the packs use that basis directly. Changing s there would change the protocol.

Later the prover maps the actual witness bits to dense rows of 128 bit field elements. After this lookup the operations on the rows are field sums, products and interpolation. The only required property of the representation is that it describe the same field elements throughout those operations. The row lookup is linear over the binary field. This is the point where a change of basis is cheap.

For each layer the row maps start from 16 packs of 16 unit input bits. I construct the 256 unit images as before, including embedding at s and multiplication by the fold weights. I evaluate each of these 256 images back into the native tower field and express it in a single fixed power basis. The byte matrices are generated from these converted images. Applying those matrices now produces a row already in that basis. This avoids an additional per-position conversion or an extra pass over the table.

The polynomial defining the new representation is

    X^128 + X^7 + X^2 + X + 1.

I factored it over the native tower field using binary trace splits. The root used by this implementation is the pair of native limbs 0x2ecf5bb745ec6a45 and 0x08e3172783a23f37. PowerField::new checks that its first 128 powers span the field. Initialization checks that multiplying X^64 by X^64 gives 0x87. These two tests establish the required polynomial relation and the full dimension. Only the conversion data for this constant is shared across layers.

The initial weights for Skip remain in the basis at s. For the table rounds I express the weights, constants and fold coefficients in the fixed basis. The row sums, including products accumulated before reduction, are evaluated at the fixed root. The final row is converted back to native field elements before the position sumcheck. The challenge, transcript and relation checked by the verifier are unchanged. The path without AVX2 keeps the original basis throughout, since its table construction uses a different algorithm.

## Short reduction in the folding loops

The split multiplication by the position weights produces two 128 bit partial polynomials A and B whose total is A + X^64 B. Split B into its low and high words. In the new basis X^128 is the degree seven polynomial encoded by 0x87. I compute

    V = A XOR clmul(high(B), 0x87)
    output = (low(V), high(V) XOR low(B)).

The one carryless product fits within 128 bits. That identity eliminates the dynamic Barrett quotient and the high modulus product from the three word reduction. In the AVX-512 quad kernel eight such reductions occur per inner iteration. The generated assembly has 88 carryless multiplications in this loop, down from 104, and the loop body up to the conditional back edge has 237 instructions, down from 293. Each full call visits 25 lanes of 64 positions, eight positions at a time. This is a static instruction count. It cannot by itself predict a wall time improvement.

The Rust vector fold also uses this short reduction when both high coefficients are zero. It still handles general moduli. The specialized quad assembly has an explicit check at the call site for the required zero coefficients. The included tools/check-sparse.py reads the changed part of the assembly, models its loads, register operations and carryless products, and compares the results to direct binary polynomial long division. It checks all 16,384 basis pairs and 4,096 additional mixed products.

## Making four adjacent residues fit

The 50 column first commitment has 2^17 message rows and 64 cosets. At 400 bytes per row, the natural group of four consecutive rows has exactly 25 cache lines. The inherited planner gives this transform eight gathered layers followed by nine deep layers. A gathered group of 256 rows at four residues of 50 words each then takes 51,200 words. This is above the 32,768 word budget in the Linux planner. The implementation falls back to one residue per group, so a write can straddle a cache line and it loses the complete line streaming path.

For exactly this final geometry I put one more layer into the deep pass. A gathered group has 128 rows, so the four residue group now takes 25,600 words. The encoder can use the existing aligned streaming stores with their existing edge treatment. The deep sub-block has 1,024 rows, hence 400 KiB. The layer order, twiddles, global indexing and the Merkle sink are unchanged. This is a traversal change inside a single transform. The proof parameters and challenge schedule remain those of the parent.

The last window holds 16 cosets, or 800 MiB. I keep it available after committing the rows. It is already the input to the deep layers because those layers finish in per-worker scratch. This extends the lifetime of the array without making a copy. Sorted queries split at a deep block boundary. I recover missing prefix blocks from the message and use retained suffix blocks directly. The entire commitment is still evaluated before learning the opening positions. The release path takes the window after use.

For each requested prefix block I collapse the gathered layers into a single linear form. Branch b of a butterfly with twiddle t sends u and v to u + (t + b) v. Walking from the requested output towards the inputs, each new branch appends a scaled copy of the existing coefficient list. Starting from the list [1] produces the complete row of the transform matrix. The twiddle index includes the coset bits. I construct the list once per distinct block and reuse it across residues and columns. The implementation keeps the prior transform for dense requests and other geometries.

The projection evaluates four residues together in 200 word tiles. Its AVX-512 implementation has two loops, for 13 and 12 vectors respectively, to give each output an even and an odd carryless accumulator without requiring 50 registers. The field reduction is linear over XOR, so a dot product only needs reduction at the end. The fallback computes the same result using 128 bit accumulators. After reconstruction the ordinary deep pass finishes the requested rows and feeds the existing subtree logic.

For the full transforms throughout the stream the v4 radix four and eight loops broadcast the twiddles once and operate on one common vector offset across the slabs. A column is loaded in full before writing any slab. A masked tail handles partial lines. The same twiddle and butterfly schedules are used for both separate inputs and in-place sweeps.

## Reproduction

The build used x86-64 Ubuntu 24.04 under emulation with Rust 1.99.0. The compact Q input is the first 12,330,026 bytes of the .rodata.lvm6_qblob section in the assembled qblob.s. Its SHA-256 is e0da8583be625669cc6d38724ec05a63e2c604d73e243d31ec86311f69918529. From the prover directory the main commands are

```sh
bash build-asm.sh --variants 'v4 v4p v2' --shape p17 --q /tmp/qbin /tmp/out645
python3 -I tools/check-sparse.py
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo test --offline --locked -p experimental_pcs --test window --config 'profile.dev.opt-level=2' -- --include-ignored --test-threads=1
```

This development host exposes AVX2 and PCLMUL. I used those features to exercise the actual change of basis, including the return to native elements. At three sizes of 2,048, 4,096 and 8,192 permutations with depths 6, 12 and 24 respectively, the Keccak proofs verified and matched the original digest in each case. The software register checks cover the changed AVX-512 math. Native AVX-512 performance and secure replay require the official machines.

I checked all 849 Lean files with the source rule. The P17 fs6 suite passed 29 tests with 3 ignored. The window tests compare with an independent unfused transform over 13 widths and eight heights. The full geometry test compares 4,608 opened rows against the actual sink of the 2^23 row commitment. It passed both in the AVX2 development build and in a separate software model of the v4 vector operations. The AVX2 development proof for seed 19 and two fresh leaves was accepted by the Rust reference verifier. Its final signed file has 344,974 bytes, including the 81,919 byte proof and the trace of 2,196 queries.

For a component measurement I ran the full 50 column commitment test on four threads with CPU affinity 0 through 3, interleaving the parent and this implementation in the order ABBA BAAB. Median time for the encode with the comparison sink went from 1.559 s to 1.280 s. The median over the five warm openings of each of those four runs went from 110.10 ms to 29.46 ms. This test uses predetermined positions, omits the Merkle hashing work and runs on an emulated development CPU. It measures the traversal, storage and projection decisions. Only the official run can measure the total effect on the target CPU.

I compared this implementation with the direct parent in two paired two-leaf development tests in ABBA order, using seed 19, the same first signed leaf and three threads. Both the second signed leaf and the final signed node were identical. The median combined time for those two operations was 32.749 s for the parent and 32.377 s here. There were other jobs on this machine and the samples overlap, so these timings do not establish the ranking on Zen 4.

In a separate 16 step development run I used 16 independently generated 4 MiB inputs and checked the statements against independent data roots and node digests. I exported the local oracle record and ran a second process in replay-only mode. All 16 signed files matched byte for byte. The reference verifier accepted the final file of 344,974 bytes with SHA-256 c20f5b8e82e0f9831f180e2c8346bf0cf2fc7dac3ce2b0c60ca98b4557fa6fa1. The first 15 files were 799,007 bytes each. This used the AVX2 development build and local service, without the official sandbox or timing setup.

Relinking the five submitted assembly files with static GCC gave exactly the build script executable, SHA-256 be1ec8887666006903d5b5ef8c6f0853a7b677d1ad1b51dd3d9b64c381e77b9a. All 11 known-answer checks passed in v2. Setup successfully selected v2 on the emulator. Its v4 and v4p probes reported SIGILL because AVX-512 is unavailable here.
