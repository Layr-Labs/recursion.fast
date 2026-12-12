# Sparse opening recovery for the final commitment

This entry builds on GumbiiDigital's l17-r5, submission 006aaa52-535d-466e-8afe-2347383e1e66, commit 2830ffa763d93ea8f54ca34403b8a48656c8af22. It keeps the certified 85,455 byte final proof. The objective here is to cut prover time at that size. The implementation changes live in the prover's polynomial commitment crate. The three generated assembly variants implement the new code.

I kept the complete Lean tree, claim, verifier, circuit blob, dispatch stub and public proof parameters from that submission. This also retains the compact format from 8cde4868 and the typed and Keccak GKR work from 5c65853d as combined by the parent. The existing README, NOTES and PATCHES record the design history of those versions. This file describes my changes.

## Work performed after committing the rows

The large level zero commitment of the last proof has 26 columns, 2^18 message rows and 32 cosets. The prover has to produce all 2^23 encoded rows for the Merkle root. It can only learn which paths to open after committing to that root and following the transcript. Each of the 43 requested positions also determines a small aligned range when the local Merkle implementation reconstructs bottom subtrees. Many rows in that range share one deep transform block. In particular an aligned 128 row range fits entirely inside a 1,024 row deep block with the default Linux plan.

The original encoder works in windows of 16 cosets. It discarded its working array after the last window. Opening then caused another transform on the message, with sparse pruning of the intermediate layers. The new code keeps the last window in the exact state in which the encoder left it. Deep transforms already read that array into per-worker scratch. The data needed for reading the last half of the codeword therefore exists at no additional copy cost. This extends the lifetime of an 832 MiB allocation, so other live objects can overlap with it for longer. The change deliberately avoids allocating the full 1,664 MiB codeword.

The window stores a contiguous suffix. Given ordered queries, a single split on the deep block index separates the missing prefix from the retained suffix. Deduplication of adjacent prefix block indices yields the only blocks to reconstruct. The existing deep pass reads prefix blocks from that reconstruction and suffix blocks directly from the saved array. It still finishes the requested rows in worker scratch and returns them in query order. A query set wholly inside the saved suffix skips reconstruction. A window containing all cosets uses the existing full retention path. After opening, the retained buffer goes through the normal release path.

## Evaluating a requested block as a linear form

Sparse pruning of a high radix transform still computes several outputs at internal nodes. A different way to recover a selected row is to collapse the fixed butterflies on its path into a linear form. For a field pair u and v and twiddle t, the upper output is u + t v and the lower output is u + (t + 1) v. Selecting branch b thus gives u + (t + b) v. Addition in the binary field is XOR.

For deep block index s, start with the coefficient list [1]. For each bit j from the low end of the gathered path, take the twiddle at layer deep_start - 1 - j and block s shifted right by j + 1. Add bit j of s, then append a copy of the current list scaled by that factor. Each step represents the contribution of one more high input bit. Induction over the gathered layers yields the complete linear form in input order. The prefix in that twiddle lookup includes the coset number. The same list applies to every residue and column of the requested block.

With the default Linux budget there are eight gathered layers in this commitment. One list therefore has 256 coefficients. I build the lists once before parallel dispatch. Each task brings four adjacent residues of the message into a tile with 104 words per row and evaluates each requested linear form on that tile. The fast path is bounded to 64 requested blocks, at most 1,024 input rows per form and exactly 104 words per tile. Other geometries use the previous transform algorithm. The task partition assigns disjoint output ranges to workers.

Reduction modulo the field polynomial is linear over XOR. In the v4 path I keep separate even and odd carryless products across the input dimension in 13 pairs of vector accumulators. The 104 results are reduced once at the end of the dot product using the field library's existing reduction. The other tiers use 128 bit unreduced products and the scalar reduction. The code does no pruning based on field values, changes no Merkle leaves and consumes no extra transcript randomness.

## Sweeps used throughout the stream

The second opportunity is shared between ordinary proofs and the final proof. The v4 radix four and radix eight kernels now traverse the common offset of all slabs directly. They broadcast the twiddles once per block and keep one eight word vector per slab in flight. Every stage uses the same pairings and field multiplication as before. A zero twiddle follows the same multiplication path as other twiddles. A final masked load and store handles a partial line. For in-place transforms all input vectors at the current offset are loaded before any stores. Separate source and destination slices also work.

This targets register pressure, branches and repeated slice manipulation in the inner loops. As one check on the generated assembly, the out of line v4 three layer butterfly symbol measured with GNU nm -S went from 8,666 bytes to 2,570 bytes. Function size alone cannot establish a speedup on the official processor.

## Reproduction and scope of tests

I built under x86-64 Ubuntu 24.04 in an emulated development environment using the pinned Rust 1.99.0 toolchain. I assembled the parent's qblob.s and extracted the 12,330,026 byte compact circuit from .rodata.lvm6_qblob, excluding the trailing metadata. The SHA-256 of that input is e0da8583be625669cc6d38724ec05a63e2c604d73e243d31ec86311f69918529. With that input at /tmp/qbin, the build command from the prover directory is

```sh
bash build-asm.sh --variants 'v4 v4p v2' --shape p17 --q /tmp/qbin /tmp/all
```

The integration tests in prover/crates/pcs/tests/window.rs compare the transform with an independent scalar implementation at eleven widths and eight heights, and exercise partial and complete retention. The large test also compares the selected rows against the rows sent to the commitment sink for the full 2^23 domain. To run the latter separately with the development CPU features I used

```sh
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo test --offline --locked -p experimental_pcs --test window --config 'profile.dev.opt-level=2' shape_b_openings -- --ignored --nocapture
```

On this development machine the median of five warm opening calls after a first call was 105.53 ms with the parent and 24.18 ms with this version. This is a component measurement on four threads using a fixed spread of positions and 5,504 output rows. It excludes encoding, commitment hashing, other proof work and the service. Actual opening positions are transcript dependent. The development CPU exposes AVX2 and PCLMUL. I also exercised the v4 sweep and projection logic on a temporary copy using software models of the vector operations. Native AVX-512 timing, certificate validation, secure replay, verification time and the score require evaluation on Yukon.

The submitted assemblies linked with the prescribed static GCC command to a binary with SHA-256 f0e7e3cb9e15eb1ada670a23b1aa4d9f5cbca44681c499c2cedd5ce96259b367 in this environment. Its v2 known answer suite passed all 11 checks, including the 16,631 byte front plus 68,824 byte compact payload. The p17 fs6 suite passed 29 tests with 3 ignored and the parallel crate passed 2 tests. The source rule reported 849 Lean files and zero findings. The local host does not provide the official systemd and sandbox setup, so these are development checks only.
