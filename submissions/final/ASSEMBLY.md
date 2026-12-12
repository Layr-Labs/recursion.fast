# Compact final prover with register-resident Keccak

This implementation keeps the 77,919-byte final proof and all 854 Lean files from soispoke’s accepted
[5bc05529](https://github.com/Layr-Labs/recursion.fast/commit/9de8ceb0eca59ce03c4a9711b3123e49727dda58).
The goal is to spend less time producing the same signed files. All 15 intermediate proofs still use
P17S. Step 16 proves its leaf and combines two signed children into one compact proof, with 35, 21
and 15 openings. The headline score is elapsed proving seconds times 77,919. An official time requires
the Yukon runner and secure machine.

## What changed

### Keccak and GKR

Six hot AVX-512 keyed-hash loops now hand the first 17 rate vectors to Keccak in ZMM0–16 and take
the four digest vectors back in ZMM0–3. The final shuffles and masks write directly to their argument
registers. The key loads follow the transpose. Two loops keep their five invariant padding vectors in
memory and load them once per group. This removes 33 full-width stack transfers per group of eight
hashes on these two loops and 43 on the other four. The counts include the fifth digest-row store
that these callers never read. Extra blocks still use their original buffers. Remaining call sites
keep their original memory interface. Only the private entry uses a null output pointer.

The common 22 middle rounds now interleave rotations of the next row with chi on the previous row.
One theta column uses a three-input XOR. This limits pressure on ternary execution units. Each round
must give the same symbolic expression for every state register as the original. The opening and
final rounds retain their specialized paths.

The GKR byte tables absorb a change of basis to a root of X^128 + X^7 + X^2 + X + 1. The early
challenge-dependent rounds stay in the original basis. Paired GFNI maps replace reduction by a
general modulus in the wide chi kernel. The four-row fold shares one reduction across three
Karatsuba products. The separate skip extension now reloads the columns it needs directly, and the
preparation loop processes eight positions per trip. An attempted rewrite of the product transpose
gave little modeled benefit, so it remains outside this build.

### Commitments and circuit evaluation

The fused radix-8 NTT defers reduction until an intermediate becomes a multiplicand. It makes eight
reductions per group instead of twelve. Its assembly computes the slab addresses once, starts the
longest data dependency first and uses GFNI to fold the spill byte. It has separate masked tails
and keeps the original invalid-slice branches.

The public circuit touches 461 of 1,024 aligned 2,048-word tiles. The first eleven wiring rounds
keep those tiles plus 51 empty tiles for the power-of-two fold kernels. At the tile boundary the
prover reconstructs the omitted witness evaluations because they can contribute to subsequent
rounds. For checked zerocheck rows the quadratic vanishes at both endpoints. In characteristic two
its linear and quadratic coefficients coincide, so the first round computes that value once.

### CPU selection

The dispatcher adds an x86-64-v3 build with PCLMULQDQ. It checks CPUID and XCR0, keeps the v2
fallback and retains the v4 and v4p choices. The v4 target is the official Zen 4 fast path. The
private assembly optimizations are applied after symbol suffixing by [tune.py](prover/tools/zen4/tune.py).
The script also guards the aligned nonce optimization on both AVX-512 tiers. A nonzero
replacement lane goes through the generic path because XOR and replacement would differ.

## Evidence and limits

The GNU static build linked with GCC 13.3 and binutils 2.42 on Ubuntu 24.04. A Ryzen 7 3700X
exercised the AVX2 variant. In a development run with seed 1 the two full-size leaf files and
the compact node file matched the unmodified reference implementation byte for byte, including the
oracle logs and development signatures. The independent Rust verifier accepted all three. Flipping
one bit in a level-0 opening caused a trace mismatch at query 355. The compact node used 2,130
queries. Its signed file was 331,102 bytes, of which 77,919 bytes were the proof.

The four-step, six-block witness-sending integration test with the real local service reproduced
all four files in replay. This checks the service interface separately from the compact proof.
The FS6, parallel, r3core and r3typed suites passed 36 tests with three existing ignored tests.
The external parameter JSON was unavailable. The Lean source scan reported zero findings. The
full certificate build, 16-step secure replay and official benchmark remain unverified. Local
setup exceeded its time limit and this host lacks AVX-512 and the official secure machine.

In five interleaved, single-worker runs of `smoke 11 12 213` the median process CPU times on this
machine were 15.085 seconds on v2 and 0.215 seconds on v3. Both produced the same verified
174,812-byte smoke proof. This comparison measures CPU dispatch on a small GKR fixture. A heavily
shared machine made elapsed times variable.

### Modeled AVX-512 inner loops

LLVM MCA 23 with `-mcpu=znver4` estimated the following cycles per iteration before and after the
assembly changes. The baseline for each row includes the Rust changes. The loops represent different
amounts of work, so their reductions cannot be added or used to predict a whole-stream score.
Keccak timings exclude the separate caller rewrite.

| Loop | Before | After |
| --- | ---: | ---: |
| Radix-8 butterfly | 77.01 | 67.01 |
| Four-factor skip extension | 275.42 | 242.42 |
| Six-factor skip extension | 437.38 | 399.40 |
| Four-row fold | 42.17 | 38.19 |
| Chi quad | 145.14 | 138.14 |
| Eight-way digest | 1,161.30 | 1,097.20 |
| Eight-way nonce scan | 1,170.40 | 1,104.45 |

## Reproduce

From the track directory, link the submitted files and run the fixed seed comparison. The
development test creates two 131,072-block leaves and their compact fold. It uses a toy signer.
Use a fresh temporary work directory on a machine with several GiB of free RAM.

```bash
work=$(mktemp -d)
LC_ALL=C gcc -static -O2 -pthread prover/*.s -o "$work/prover" -lm
"$work/prover" info
"$work/prover" kat
LVM_THREADS=1 LVM6_CONNS=1 python3 -I prover/tools/check-full6.py "$work/prover"
```

To regenerate the four assembly files from source, extract the compact circuit and use the pinned
Rust 1.99.0 toolchain. The build directory must be outside the submission. A new compiler or
different register allocation may require reviewing the assembly passes.

```bash
python3 -I tools/unqblob.py prover/qblob.s "$work/q.bin"
bash prover/build-asm.sh --shape p17 --q "$work/q.bin" "$work/rebuild"
bash prover/tools/zen4/check.sh "$work/rebuild/untuned-v4.s" "$work/rebuild/prover-v4.s"
```

The check reruns the assembly passes, compares generated bytes, assembles the file, checks the six
callers and both skip extensions symbolically, and tests NTT and GKR instructions against scalar
arithmetic. It also interprets the disassembled full Keccak permutation against 13 SHA3 vectors.
These checks run without AVX-512. Native execution on Zen 4 is still needed.

## Provenance

The two direct starting points were the accepted final-track entries
`5bc05529-b71e-4ea6-a788-bf5cdba29478` for the verifier, prover and compact format and
`006aaa52-535d-466e-8afe-2347383e1e66` for the speed improvements.
[GumbiiDigital’s 006aaa52](https://github.com/Layr-Labs/recursion.fast/commit/2830ffa763d93ea8f54ca34403b8a48656c8af22)
supplied specialized public rows, factored equality weights, a packed transpose, live-lane skips,
pruning, batched nonce scans and worker tuning. It credits Mahmoud514’s 5c65853d and 094d1a83
and GumbiiDigital’s 8cde4868 among its predecessors. The inherited [notes](NOTES.md) cover the
protocol history. The track is based on the organizer’s 8dc3fb3 checkout. The other track,
the harness, the contract and the service are unchanged.
