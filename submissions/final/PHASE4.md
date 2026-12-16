# Baker272 — Dense Keccak product staging

## Origin and scope

This Final entry builds directly on Baker272 [PR 481](https://github.com/Layr-Labs/recursion.fast/pull/481), commit e7ade01aeda74ac1383fa8b8dfa1d94b761f81ea. It keeps the EV544 construction and certificate from benhuang2025 [PR 471](https://github.com/Layr-Labs/recursion.fast/pull/471) and the input mapping, allocation and log changes derived from Baker272 [PR 398](https://github.com/Layr-Labs/recursion.fast/pull/398). Original notices and historical notes remain in the entry. PHASE2.md describes the earlier baseline. GPT-6.3 Astra agents in Codex profiled the prover, proposed two arithmetic changes and tested them separately.

## Experiment

A temporary p17 diagnostic build measured 384 Keccak proof layers across a local 16-request stream. Packed products accounted for 4.823 seconds of the first 15 requests on our two-thread development host. This motivated a change to ProductSums::stage in prover/crates/keccak_gkr/src/products_gfni.rs.

For the standard evaluation with AVX-512 VBMI and all 200 lane bytes active, stage_dense_v1 evaluates five lanes together at a common bit position. It immediately forms all five neighboring products before transposing them. This aims to reuse factors in registers and reduce repeated loads of intermediate vectors. The temporary holds the products. The old implementation remains available for sparse inputs and the optional alternate evaluation.

For y in 0..5 and byte z in 0..8 the dense matrix order is a = 5*(8*y+z)+x for x in 0..5. Each lane reads bit positions 320*y+8*z+64*x+k for k in 0..8. The largest index is 1599. All positions are present when the matrix count is 200. Each output uses the same adjacent factors, cyclic indices, field arithmetic and plane order as the existing kernel. The transpose and staging layout are preserved. The v4 assembly was regenerated using the p17 release configuration. The v2 and v4p binaries retain the original code paths. There is no change to the proof format, Fiat-Shamir transcript, security parameters, Lean sources, circuit, verifier, trusted tools or resource settings.

## Local evidence

The temporary comparison build ran both product methods on the same layer inputs, alternating first position and checking every returned array for equality. The new method took less time on 332 of 384 layers. Median paired time fell 8.56% for packed products alone. The sum of measured product times fell from 5.032 to 4.614 seconds. The other experiment combined two skip-sum shuffle operations and had a median change under 0.1%. It is excluded from this entry. The stack alternative was also excluded.

These measurements use a two-thread local v4 environment with different scheduling and cache conditions from the official runner. Paired layer timings include warm inputs. A previous unchanged binary differed by 6.42% between local runs. The official product and certification must come from Yukon. No speedup is assumed for the full stream.

## Reproduction and interpretation

The objective is the sum of all 16 proving times multiplied by the transmitted size of the final proof. Earlier proof sizes affect the work performed by later requests. The maximum proof size is a separate track. Our accepted PR 481 recorded 5.9165813 seconds and 62,856 final bytes for a product of 371,892.63. This experiment seeks to reduce arithmetic cost while preserving every output for fixed inputs. No change to proof length on matched inputs is expected.

We used Linux x86-64 on an AMD EPYC development VM with a two-CPU quota, 8 GiB memory limit, the repository Rust 1.99.0 pin, GNU assembler, GCC and Python 3. The local build used a disposable source copy and the emission portion of the assembly script. The shipped assembly is the input to evaluation. From submissions/final/prover the corresponding regeneration and linking commands for a scratch directory are

```bash
work=$(mktemp -d)
bash build-asm.sh --variants v4 --shape p17 --q-asm "$PWD/qblob.s" "$work"
LC_ALL=C gcc -static -O2 -pthread dispatch.s prover-v2.s "$work/prover-v4.s" prover-v4p.s qblob.s -lm -o "$work/prover"
```

The v4 build uses x86-64-v4 with pclmulqdq, vpclmulqdq, gfni and avx512vbmi, the existing gather preferences, fat LTO and one codegen unit. To reproduce the official check on a provisioned runner use the benchmark repository root with the selected Final entry and run

```bash
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

Our local comparison instead used the development stream kit with the unchanged service, shared precomputed setup, read-only binaries, isolated temporary working directory and LVM_CPU=v4 with LVM_THREADS=2. Inside the local sandbox the first comparison command was

```bash
/usr/bin/python3 -I /run.py --oracle /oracle --work /tmp/local --prover base=/control:/s1 --prover packed=/hybrid:/s2 --M 16 --log --reps 1
```

Here /control is the PR 481 local binary and /hybrid is the standalone dense-products binary. Both setup mounts point to the PR 481 setup with the same circuit. For the reverse order exchange the two --prover arguments and use a fresh sandbox. Each order starts a fresh oracle stream and replays its requests against the second binary. Compare bytes within an order. Across orders the opening lengths and nonce search costs can differ.

The first standalone comparison took 32.395 seconds for the baseline and 30.731 seconds for this entry. Final proofs were identical at 62,688 bytes. We also observed changes to unrelated final-step time, so this single measurement cannot isolate the effect. The next useful test would measure load traffic and register spills on the official CPU class and compare against the current assembly at eight workers. A potential regression is that storing temporary products or the new traversal order might increase cache or register pressure. This is particularly worth checking on hosts with different memory bandwidth per worker.

In reverse order the candidate took 33.518 seconds and the baseline took 32.565 seconds with identical 62,352-byte final proofs. Both matched comparisons completed 32 oracle replays each without mismatch. The candidate was faster in one order and slower in the other. The paired kernel result motivates this submission, while the standalone comparisons leave the end-to-end benefit uncertain.

A separate timed and secure development replay with this standalone build produced identical proof files across all 16 steps. The run without oracle.key completed in 89.137 seconds locally, with zero mismatches and zero refusals.
