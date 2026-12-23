# Compact43 Fast timing reference

The [competition run](https://github.com/Layr-Labs/recursion.fast/actions/runs/50786717091)
used submission tree `63de0f0d946b64855332547492ba76b3b359cf9b`.
The [diagnostics](https://github.com/Layr-Labs/recursion.fast/actions/runs/50786717091/artifacts/17434915582)
have SHA-256 `523eeacb267d4c4939d7c435f8476d180138db779935caba0319ef6ee3b90f6c`.
The benchmark rejected the submission at secure step 16. The certificate passed.

## 75% timing targets

The [calibration sheet](calibration.csv) keeps the 90% reference and adds
the 75% target in O, the candidate margin in P and the basis in Q.
Use 75% of the adjusted cap when both local and Yukon reference times
are available. A raw target is provisional. The original Yukon run
never got to the verifier, so no local-to-Yukon conversion is available
for its 48 ms target. Secure step 16 has only a timeout on Yukon.

| Phase | Local observation | 75% target | Margin | Basis |
|---|---:|---:|---:|---|
| Verifier, worst median of three | 43.256 ms | 48 ms | 4.744 ms | Raw |
| Kernel replay | 410.950 s | 402.435 s | −8.515 s | Adjusted |
| Secure step 16 | 13.423 s | 15 s | 1.577 s | Raw |
| Timed step 16 | 10.203 s | 13.842 s | 3.639 s | Adjusted |
| Verifier startup | 4.987 s | 12 s | 7.013 s | Raw |
| Secure startup | 2.871 s | 8.391 s | 5.520 s | Adjusted |
| Timed startup | 2.915 s | 8.160 s | 5.245 s | Adjusted |
| Badge compile and link | 50.093 s | 135 s | 84.907 s | Raw |
| Gate | 42.492 s | 127.993 s | 85.501 s | Adjusted |
| Setup | 12.890 s | 139.856 s | 126.966 s | Adjusted |
| Source rule | 13.131 s | 90 s | 76.869 s | Raw |
| Assembly build | 3.073 s | 90 s | 86.927 s | Raw |
| Render | 0.017 s | 22.5 s | 22.483 s | Raw |
| Cold Lean build | — | 1,081.899 s | — | Adjusted |
| Whole entry clock | — | 1,500 s | — | Raw |
| Runner overhead | — | 675 s | — | Raw |

The historical measurements below give the baseline for this pass.
Individual request targets and measurements are in rows 24–87 of the
sheet. An incremental Lean build does not establish a cold-build time.
The standalone stream test omits the official runner and its overhead.

### Certificate and packaging

The signed trace uses a checked permutation of the 3,340-entry plan.
Static layout proofs reuse the plan, schedule and prefix offsets. The two
output-size checks now share one proof. [Module index](lean-modules.csv)
lists the 244 single-consumer modules folded into their importers. Each
former module has its own section. The Rust workspace is in `prover-src/`,
with the assembly and its build script in `prover/`.

Kernel replay improved from 434.257 to 418.285 s after the shared plan and
offset changes, then to 410.950 s with the consolidated modules and layout
proofs. The comparator and gate passed. The [second paired comparison](verifier-merged.csv)
used the allocation-optimized build as the baseline and this 768-module
build as the candidate. All 324 valid checks accepted. The candidate's
fresh medians in milliseconds were 38.551, 38.687, 39.369, 38.343, 37.803
and 43.256 for A–F. Two of 18 individual checks exceeded the 64 ms cap,
on C and F. Neither stream exceeded the cap on its median of three.

### Cold build calibration

The original submission tree built in 1,047.759 s locally versus 871.6 s
on Yukon. The local/Yukon ratio of 1.20211 gives a local cap of 1,442.532 s
and a 75% target of 1,081.899 s. The local command was
`LEAN_NUM_THREADS=8 taskset -c 0,2,4,6,8,10,12,13 lake build +Challenge +Solution`
with a fresh entry build directory and the organiser dependencies already
built. The local calibration is one sample. Kernel replay has its own ratio.

### Verifier allocation changes

[Paired measurements](verifier-blocks.csv) use the six independent streams
from the 47-opening prover. Each pair alternates the checkpoint verifier
and the revised verifier on core 10 with default transparent huge pages.
Each fresh process rejects the organiser warm-up, then accepts the final
proof nine times. Only the first check counts toward a stream median.
All 324 checks accepted. Times below are milliseconds.

| Stream | Checkpoint median | Revised median | Margin to 48 |
|---|---:|---:|---:|
| A | 37.925 | 38.057 | 9.943 |
| B | 65.619 | 37.781 | 10.219 |
| C | 40.605 | 39.884 | 8.116 |
| D | 38.543 | 39.023 | 8.977 |
| E | 38.592 | 37.724 | 10.276 |
| F | 39.737 | 38.712 | 9.288 |

The pooled fresh median fell from 39.120 to 38.191 ms. The slowest
individual revised check was 40.925 ms. Repeat medians increased from
36.623 to 36.838 ms. The median minor fault count fell from 792 to 724.
Host-wide huge-page allocation fallbacks during the checks dropped from
five to one or two. The counters include other processes, so the timings
are stronger evidence than the attribution. Six passing medians cannot
rule out future stalls.

In [Lvm6VPhi2L](lean/Lvm6VPhi2L.lean), the generated C passes the same
pointer twice to `mapLo2L` for the weights and their array view. Pattern
results now use blocks of at most 4,096 pointers. Both generated loops
use a shift and mask for the extra lookup. A separate single-buffer trial
still missed 48 ms on two streams. The final candidate also skips the
empty side index at startup and decodes two additional LZ4 layers for
the three pair tables. Median startup including warm-up changed from
4.585 to 4.626 s. The [regeneration tool](tools/pack-pairs.py) accepts
the original single-layer Lean directory at `de339ee` and an empty output
directory. It checks the three decoded SHA-256 digests and prints the
output lengths used by `expandPairTable`. With liblz4 1.10.0, all seven
modules reproduced byte-for-byte.

## Original submission

Times are seconds except where indicated. Each ratio is local time divided by
Yukon time. Divide a new local measurement by the ratio for that phase to get
a rough Yukon estimate. These are observations on one Yukon stream and two
independent local streams, with different keys and inputs. They cannot establish
a prediction interval. The local column uses the mean of the two runs, except
for worst-case rows and the historical [submitter measurements](https://github.com/Layr-Labs/recursion.fast/pull/857)
for Lean and the verifier. A dash means the measurement or a comparable limit
is unavailable.

### Converting limits

The [formula table](calibration.csv) includes each phase and all 64 request and
startup rows. Open it in a spreadsheet with formulas enabled. Column L contains the worst candidate time for each measured phase
in the six-stream comparison.
Replace it with a new local time to estimate Yukon time in M and remaining margin in N. Empty
results indicate missing evidence. The CSV retains the unrounded Yukon values.


- **Ratio** = local baseline time ÷ Yukon baseline time.
- **Adjusted local limit** = Yukon cap × ratio.
- **Local time left** = adjusted local limit − measured local baseline.
- **90% target** = 0.90 × adjusted limit. This optional planning margin is
  independent of the official rules.
- **Estimated Yukon time** = new local time ÷ ratio. Use the same hardware,
  compiler, affinity and phase. Ratios are calculated before rounding.

| Phase | Yukon cap | Yukon | Yukon left | Local | Local/Yukon | Local limit | 90% target | Local left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lean build | 1,200.000 | 871.600 | 328.400 | — | — | — | — | — |
| Kernel replay | 600.000 | 599.600 | 0.400 | 536.222 | 0.894 | 536.580 | 482.922 | 0.358 |
| Gate | 120.000 | 43.900 | 76.100 | 62.432 | 1.422 | 170.657 | 153.591 | 108.225 |
| Badge build | 180.000 | 63.400 | 116.600 | — | — | — | — | — |
| Challenge render | 30.000 | — | — | — | — | — | — | — |
| Source rule | 120.000 | — | — | — | — | — | — | — |
| Assembly build | 120.000 | — | — | — | — | — | — | — |
| Setup (approx.) | 240.000 | 16.088 | 223.912 | 12.500 | 0.777 | 186.474 | 167.827 | 173.974 |
| Timed startup, worst¹ | 10.000 | 2.504 | 7.496 | 2.724 | 1.088 | 10.880 | 9.792 | 8.156 |
| Timed 1–15, sum | — | 4.281 | — | 14.735 | 3.442 | — | — | — |
| Timed 1–15, worst | 20.000 | 0.298 | 19.702 | 1.470 | 4.941 | 98.814 | 88.932 | 97.344 |
| Timed 16 | 20.000 | 15.040 | 4.960 | 13.878 | 0.923 | 18.456 | 16.610 | 4.577 |
| Timed total | — | 19.320 | — | 28.613 | 1.481 | — | — | — |
| Secure startup, worst¹ | 10.000 | 2.565 | 7.435 | 2.870 | 1.119 | 11.188 | 10.069 | 8.318 |
| Secure 1–15, sum | — | 9.573 | — | 20.490 | 2.140 | — | — | — |
| Secure 1–15, worst | 20.000 | 0.799 | 19.201 | 1.831 | 2.291 | 45.821 | 41.239 | 43.990 |
| Secure 16 | 20.000 | ≥20.000 | exhausted | 20.742 | ≤1.0371 | unknown | unknown | unknown |
| Secure total | — | — | — | 41.233 | — | — | — | — |
| Entry clock at failure | 2,000.000 | 128.907 | 1,871.093 | — | — | — | — | — |
| Runner overhead at failure | 900.000 | 38.361 | 861.639 | — | — | — | — | — |
| Verifier startup, worst | 16.000 | — | — | 5.589 | — | — | — | — |
| Verifier median (ms) | 64.000 | — | — | 39.333 | — | — | — | — |

¹ The secure startup comparison uses the 15 steps with published startup times.
The local limits above translate relative speed only. They are not additional
time allowed by the harness. For example, a 20 s request cap always applies on
Yukon. Ratios of sample maxima are especially sensitive to machine load.
The complete [per-request table](#per-request-calibration) includes both local samples.

The kernel ratio puts the local equivalent of the 600 s cap at roughly 536.6 s.
Allow extra room for run-to-run variation. For example, 10% reserve corresponds
to about 483 s locally. The secure step 16 ratio is only an upper bound because
Yukon killed the process. Do not use the early-step or timed ratio to predict
secure step 16. The official run never reached the verifier.

Yukon used AMD EPYC 9R14 machines with 8 CPUs for timed proving and 16 available
on the secure host. The harness limits secure requests to 8 CPUs. The local
Intel i5-14500 used the v4p tier on six performance cores and two efficiency
cores, with the service sharing those CPUs. Yukon selected v4. The original
local setup self-test ran without the eight-core affinity restriction. Historical
kernel and gate measurements used performance cores.

| Resource | Yukon usage | Cap | Remaining |
|---|---:|---:|---:|
| Kernel peak | 3,800,817,664 B | 14 GiB | 10.46 GiB |
| Timed step 16 peak | 7,702,003,712 B | 8 GiB | 0.83 GiB |
| Setup with executable | 130,866,976 B | 4 GiB | 3.88 GiB |
| Largest reported work directory | 819,200 B | 4 GiB | 4.00 GiB rounded |
| Largest proof field | 281,976 B | 1 MiB | 766,600 B |
| Final proof field | 47,074 B | 1 MiB | 1,001,502 B |
| Largest signed file | 697,583 B | 64 MiB | 66,411,281 B |
| Signatures | 32 | 65,536 | 65,504 |
| Lean files | 1,024 | 1,024 | 0 |
| Prover files | 256 | 256 | 0 |
| Lean source | 29,833,109 B | 32 MiB | 3,721,323 B |
| Prover source | 127,069,516 B | 256 MiB | 141,365,940 B |
| Entry files | 1,350 | 2,048 | 698 |
| Entry bytes | 157,673,076 B | 512 MiB | 379,197,836 B |

The failed secure request has no peak memory record. The diagnostics also omit
service and badge memory peaks and individual source-rule, render and assembly
build times. Neither stream clock above represents a completed stream.

## Oracle calibration

The harness throughput workload sends batches of 1,024 queries, each 64 bytes,
for two seconds. Throughput ratios go in the opposite direction from duration
ratios. The time column uses seconds per fixed number of calls.

| Threads | Local calls/s | Yukon calls/s | Local/Yukon throughput | Local/Yukon time |
|---|---:|---:|---:|---:|
| 1 | 3,391,342 | 2,412,530 | 1.406 | 0.711 |
| 8 | 21,336,029 | 19,071,595 | 1.119 | 0.894 |

The original secure step 16 took 22.706 s and 18.778 s locally. The first
stream had 9,589,389, 117,256 and 1,104,955 trials across the three opening
searches. The second had 14,979,151, 76,338 and 93,736. The final layer's
4,200-byte queries cost 32 Keccak permutations apiece including the key.
The two earlier query types cost two each. These counts come from the
first passing nonce in trace entries 282, 335 and 356, plus one. Batching
can cause additional service work. The official artifact omits the proofs,
so the cause of the particular Yukon timeout cannot be isolated further.


## Per-request calibration

All values except ratios are seconds. Startup runs separately from the request.
The local mean is the arithmetic mean of A and B at each step. A and B used
the original submitted assembly. A timeout gives a lower bound on Yukon duration
and only an upper bound on the ratio, so no passing local cutoff can be inferred.
File counts, bytes, memory, query limits and signature limits retain their
original units and caps on both systems. CPU timing ratios do not apply to them.

| Request | Cap | Yukon | Local A | Local B | Local mean | Local/Yukon | Local limit | 90% target |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Timed startup 1 | 10.000 | 2.496 | 2.461 | 2.624 | 2.542 | 1.019 | 10.187 | 9.168 |
| Timed startup 2 | 10.000 | 2.470 | 2.471 | 2.644 | 2.558 | 1.036 | 10.355 | 9.320 |
| Timed startup 3 | 10.000 | 2.476 | 2.513 | 2.682 | 2.598 | 1.049 | 10.491 | 9.442 |
| Timed startup 4 | 10.000 | 2.492 | 2.492 | 2.646 | 2.569 | 1.031 | 10.308 | 9.277 |
| Timed startup 5 | 10.000 | 2.485 | 2.431 | 2.634 | 2.532 | 1.019 | 10.190 | 9.171 |
| Timed startup 6 | 10.000 | 2.488 | 2.412 | 2.553 | 2.482 | 0.998 | 9.977 | 8.979 |
| Timed startup 7 | 10.000 | 2.487 | 2.412 | 2.575 | 2.494 | 1.003 | 10.025 | 9.023 |
| Timed startup 8 | 10.000 | 2.487 | 2.442 | 2.724 | 2.583 | 1.039 | 10.387 | 9.348 |
| Timed startup 9 | 10.000 | 2.479 | 2.452 | 2.666 | 2.559 | 1.032 | 10.321 | 9.289 |
| Timed startup 10 | 10.000 | 2.477 | 2.476 | 2.695 | 2.585 | 1.044 | 10.438 | 9.394 |
| Timed startup 11 | 10.000 | 2.504 | 2.474 | 2.657 | 2.566 | 1.025 | 10.247 | 9.223 |
| Timed startup 12 | 10.000 | 2.483 | 2.439 | 2.644 | 2.542 | 1.024 | 10.235 | 9.212 |
| Timed startup 13 | 10.000 | 2.496 | 2.492 | 2.673 | 2.583 | 1.035 | 10.347 | 9.312 |
| Timed startup 14 | 10.000 | 2.503 | 2.442 | 2.569 | 2.506 | 1.001 | 10.008 | 9.008 |
| Timed startup 15 | 10.000 | 2.475 | 2.502 | 2.617 | 2.559 | 1.034 | 10.342 | 9.308 |
| Timed startup 16 | 10.000 | 2.477 | 2.459 | 2.555 | 2.507 | 1.012 | 10.121 | 9.109 |
| Timed 1 | 20.000 | 0.280 | 0.821 | 1.205 | 1.013 | 3.613 | 72.269 | 65.042 |
| Timed 2 | 20.000 | 0.279 | 0.912 | 1.470 | 1.191 | 4.269 | 85.376 | 76.839 |
| Timed 3 | 20.000 | 0.287 | 0.852 | 1.053 | 0.952 | 3.320 | 66.401 | 59.761 |
| Timed 4 | 20.000 | 0.292 | 0.791 | 1.163 | 0.977 | 3.345 | 66.902 | 60.212 |
| Timed 5 | 20.000 | 0.283 | 0.814 | 1.105 | 0.960 | 3.394 | 67.889 | 61.100 |
| Timed 6 | 20.000 | 0.282 | 0.811 | 0.954 | 0.883 | 3.126 | 62.521 | 56.269 |
| Timed 7 | 20.000 | 0.294 | 0.827 | 1.312 | 1.070 | 3.641 | 72.814 | 65.533 |
| Timed 8 | 20.000 | 0.280 | 0.905 | 1.062 | 0.984 | 3.516 | 70.326 | 63.294 |
| Timed 9 | 20.000 | 0.285 | 0.892 | 1.058 | 0.975 | 3.425 | 68.503 | 61.653 |
| Timed 10 | 20.000 | 0.286 | 0.894 | 1.032 | 0.963 | 3.368 | 67.368 | 60.631 |
| Timed 11 | 20.000 | 0.298 | 0.889 | 1.013 | 0.951 | 3.196 | 63.926 | 57.534 |
| Timed 12 | 20.000 | 0.285 | 0.879 | 1.039 | 0.959 | 3.361 | 67.222 | 60.499 |
| Timed 13 | 20.000 | 0.281 | 0.916 | 1.047 | 0.982 | 3.496 | 69.915 | 62.923 |
| Timed 14 | 20.000 | 0.287 | 0.906 | 1.000 | 0.953 | 3.323 | 66.468 | 59.821 |
| Timed 15 | 20.000 | 0.283 | 0.858 | 0.990 | 0.924 | 3.264 | 65.274 | 58.747 |
| Timed 16 | 20.000 | 15.040 | 13.657 | 14.100 | 13.878 | 0.923 | 18.456 | 16.610 |
| Secure startup 1 | 10.000 | 2.470 | 2.559 | 2.563 | 2.561 | 1.037 | 10.368 | 9.331 |
| Secure startup 2 | 10.000 | 2.473 | 2.589 | 2.642 | 2.615 | 1.058 | 10.576 | 9.519 |
| Secure startup 3 | 10.000 | 2.559 | 2.493 | 2.652 | 2.572 | 1.005 | 10.052 | 9.047 |
| Secure startup 4 | 10.000 | 2.486 | 2.551 | 2.562 | 2.556 | 1.028 | 10.282 | 9.254 |
| Secure startup 5 | 10.000 | 2.484 | 2.548 | 2.615 | 2.582 | 1.039 | 10.392 | 9.353 |
| Secure startup 6 | 10.000 | 2.491 | 2.608 | 2.686 | 2.647 | 1.063 | 10.627 | 9.565 |
| Secure startup 7 | 10.000 | 2.474 | 2.583 | 2.611 | 2.597 | 1.050 | 10.499 | 9.449 |
| Secure startup 8 | 10.000 | 2.481 | 2.595 | 2.575 | 2.585 | 1.042 | 10.421 | 9.379 |
| Secure startup 9 | 10.000 | 2.565 | 2.548 | 2.603 | 2.575 | 1.004 | 10.040 | 9.036 |
| Secure startup 10 | 10.000 | 2.489 | 2.540 | 2.554 | 2.547 | 1.023 | 10.234 | 9.210 |
| Secure startup 11 | 10.000 | 2.484 | 2.562 | 2.552 | 2.557 | 1.029 | 10.293 | 9.264 |
| Secure startup 12 | 10.000 | 2.473 | 2.604 | 2.524 | 2.564 | 1.037 | 10.367 | 9.330 |
| Secure startup 13 | 10.000 | 2.476 | 2.614 | 2.491 | 2.553 | 1.031 | 10.310 | 9.279 |
| Secure startup 14 | 10.000 | 2.482 | 2.677 | 2.475 | 2.576 | 1.038 | 10.381 | 9.343 |
| Secure startup 15 | 10.000 | 2.475 | 2.870 | 2.500 | 2.685 | 1.085 | 10.846 | 9.762 |
| Secure startup 16 | 10.000 | — | 2.770 | 2.500 | 2.635 | — | — | — |
| Secure 1 | 20.000 | 0.568 | 1.344 | 1.436 | 1.390 | 2.447 | 48.941 | 44.047 |
| Secure 2 | 20.000 | 0.606 | 1.127 | 1.608 | 1.368 | 2.256 | 45.116 | 40.605 |
| Secure 3 | 20.000 | 0.640 | 1.207 | 1.528 | 1.368 | 2.135 | 42.707 | 38.436 |
| Secure 4 | 20.000 | 0.710 | 1.170 | 1.281 | 1.225 | 1.727 | 34.542 | 31.087 |
| Secure 5 | 20.000 | 0.587 | 1.332 | 1.588 | 1.460 | 2.488 | 49.764 | 44.787 |
| Secure 6 | 20.000 | 0.663 | 1.317 | 1.831 | 1.574 | 2.375 | 47.503 | 42.753 |
| Secure 7 | 20.000 | 0.648 | 1.292 | 1.658 | 1.475 | 2.276 | 45.518 | 40.967 |
| Secure 8 | 20.000 | 0.585 | 1.407 | 1.361 | 1.384 | 2.365 | 47.294 | 42.564 |
| Secure 9 | 20.000 | 0.620 | 1.357 | 1.339 | 1.348 | 2.174 | 43.486 | 39.137 |
| Secure 10 | 20.000 | 0.688 | 1.363 | 1.311 | 1.337 | 1.944 | 38.879 | 34.992 |
| Secure 11 | 20.000 | 0.799 | 1.235 | 1.300 | 1.268 | 1.586 | 31.719 | 28.547 |
| Secure 12 | 20.000 | 0.630 | 1.290 | 1.186 | 1.238 | 1.965 | 39.298 | 35.368 |
| Secure 13 | 20.000 | 0.606 | 1.347 | 1.191 | 1.269 | 2.096 | 41.914 | 37.723 |
| Secure 14 | 20.000 | 0.661 | 1.400 | 1.177 | 1.288 | 1.950 | 39.004 | 35.103 |
| Secure 15 | 20.000 | 0.562 | 1.782 | 1.216 | 1.499 | 2.665 | 53.300 | 47.970 |
| Secure 16 | 20.000 | timeout | 22.706 | 18.778 | 20.742 | ≤1.0371 | — | — |

## Revised submission against 90% targets

The table uses the slowest of six streams for each prover metric, one
certificate replay and the slowest of six tmpfs verifier medians. A positive
margin is the time left **before the 90% target**. Asterisks mark provisional
targets computed directly from the cap because there is no usable ratio.

| Local phase | Observed | Target | Margin |
|---|---:|---:|---:|
| Challenge render | 0.017 s | 27 s* | 26.983 s |
| Source rule | 13.131 s | 108 s* | 94.869 s |
| Assembly build | 3.073 s | 108 s* | 104.927 s |
| Lean kernel replay | 434.257 s | 482.922 s | 48.665 s |
| Gate | 43.552 s | 153.591 s | 110.039 s |
| Badge compile and link | 50.137 s | 162 s* | 111.863 s |
| Setup | 12.890 s | 167.827 s | 154.937 s |
| Timed startup | 2.915 s | 9.792 s | 6.877 s |
| Secure startup | 2.871 s | 10.069 s | 7.198 s |
| Timed step 16 | 10.203 s | 16.610 s | 6.407 s |
| Secure step 16 | 13.423 s | 18 s* | 4.577 s |
| Verifier startup | 4.816 s | 14.4 s* | 9.584 s |
| Verifier median | 65.713 ms | 57.6 ms* | **−8.113 ms** |

Lake rebuilt the changed modules and dependents in 469.087 s using cached
dependencies. That leaves the cold-build target of 1,080 s untested. The
independent comparator accepted the full certificate. The historical ratio
would put replay at about 486 s on Yukon, with 54 s to spare before 540 s.
One observation cannot separate proof changes from machine load. The gate
passed with the three permitted axioms. The badge time adds the C compile
and Lake link. Both the gate and secure startup also fit 90% of their raw caps.

Before the checkpoint optimization, the compiled badge checked each final proof in three fresh single-threaded
processes with the harness warm-up and the larger of external and internal
times. On CPU 10, with each proof staged on tmpfs after warm-up, the medians
for A–E were 42.948, 40.034, 41.938, 40.226 and 41.413 ms, respectively.
Stream F took 94.819, 39.874 and 73.429 ms. Its median exceeded
the cap by 9.429 ms. The CSV now uses the worst optimized median from the [paired comparison](#checkpoint-verifier-optimization).
An earlier CPU 0 pass using workspace files gave 49.243, 43.243, 91.293,
59.094 and 74.372 ms in the same order. Three exceeded 57.6 ms and two
exceeded 64 ms. Both CPU and staging changed. The [fixed-proof experiment](#why-local-verifier-times-vary) below isolates the memory setting.
All 33 checks accepted. Six further diagnostic processes on F took
39.41–40.76 ms each on the first check after warm-up, with 39.27–40.61 ms
of CPU time and at most 0.53 ms of recorded scheduling delay. They did
not reproduce the slow checks and do not replace the original median. These local runs omit the official badge sandbox.

### Checkpoint verifier optimization

The baseline here is the revised 47-opening prover and its original Lean
verifier. The new verifier accepts the same proof format. There are no
changes to the benchmark or to the prover in this comparison.

A 1 ms CPU timer sampled 160 repeat checks of stream F after warm-up.
Of 6,160 samples, 36.6% landed in `m2B`, 6.7% in the paired slot table
loop, 3.8% in the `evalGK2L` fold and 3.2% in the `mapLo2L` fold.
Small-object allocation and `mi_free` accounted for 3.1% and 3.0%.
These are exclusive samples. They do not include callers' descendants.

[Carried rows](lean/FourCheckpointMessage.lean#L116),
[high rows](lean/FourCheckpointState.lean#L96) and
[segment products](lean/FourCheckpointEvaluator.lean#L15) now accumulate
unreduced products with the existing `sumU` loop. The proof of `rowSum_eq`
connects that loop to the previous sum. The product still does 96 integer
multiplies. The reduction and construction of a field element now happen
once per sum. [Cycle tables](lean/FourCheckpointExits.lean#L219) map over
an array of indices, avoiding an intermediate linked list of results.

A separate baseline diagnostic sampled the interrupted instruction after
gaps longer than 2.5 ms in a 1 ms CPU timer. Eight long gaps in nine
fresh processes all landed on the same store in mimalloc's
`mi_page_free_list_extend`. A follow-up recorded the interrupted stack.
The allocation paths included the harness's `parseSigned` and `traceBytesB`
and the submission's `unpackFront` and `evalGK2L`. These instrumented
observations locate stalls. They are excluded from the timing comparison.

The gate emitted 494,926 lines of C (SHA-256
`e8c3008ebb1fd35d7d2df6dcc5e66c0e4d954ca428c5fc0ac26b920b9d0847d4`).
All six specialized `goSumU` loops carry six separate `uint64_t` values
and have one 48-byte payload constructor on exit. Each loop has 96
`lean_uint64_mul` sites and no direct `m2B` call. Counting constructor
requests in a separate instrumented copy confirmed 6,016 loop result
allocations per proof. Total direct constructor requests fell by 113,792
on every proof, from 821,683–821,719 to 707,891–707,927 (13.8%).
Of those savings, 77,184 came from `m2B` result allocations, which fell
from 256,591 to 179,407. Startup remained at 117,219,645 requests.
These counts measure cumulative traffic, not peak memory.

[Paired measurements](verifier-comparison.csv) used CPU 10, default memory
settings, one thread and the same six signed proofs on tmpfs. For each
proof the order was baseline, candidate, candidate, baseline, baseline,
candidate. Each process rejected the harness warm-up and accepted the
proof nine times. Only check zero counts toward the fresh median. Repeat
columns pool the other 24 times per proof and binary. All times are ms.

| Stream | Fresh baseline | Fresh candidate | Margin to 57.6 | Repeat baseline | Repeat candidate |
|---|---:|---:|---:|---:|---:|
| A | 68.184 | 63.394 | −5.794 | 37.639 | 36.419 |
| B | 39.453 | 38.473 | 19.127 | 38.271 | 36.644 |
| C | 39.295 | 65.713 | −8.113 | 38.162 | 36.516 |
| D | 41.157 | 38.889 | 18.711 | 38.652 | 36.993 |
| E | 43.532 | 37.841 | 19.759 | 38.276 | 36.897 |
| F | 39.921 | 39.515 | 18.085 | 38.217 | 36.781 |

All 324 proof checks accepted. Pooled repeat medians fell from 38.245 to
36.715 ms (4.0%). Pooled fresh medians fell from 40.321 to 39.452 ms.
Each binary had four individual fresh checks over 64 ms and one stream
median over 64 ms. The candidate missed the 57.6 ms target on two streams.
The host recorded five THP fallbacks during each fresh check for both
binaries. This comparison supports a CPU saving, with no demonstrated
improvement in the frequency of stalls.

A separate C-only diagnostic reserved 14,200 bytes for the decoded front
before copying its header. On stream F, this reduced minor faults from
792 to 750 with default settings, but all four fresh checks in each arm
still showed five huge-page fallbacks. Three of four preallocated checks
exceeded 64 ms. I left this change out of the Lean submission.

To reproduce the comparison, use the same mounts as below and pass
`--compare "$candidate" --checks 9` to `bench-verifier.py` for each saved
stream, with the original executable as the first positional argument.
The comparison uses three pairs and leaves THP at the system default.

### Stream measurements

Six fresh streams used the same compiler as the original release (Rust 1.99.0
with LLVM 23.1.1). Each had 16 independent leaf seeds, a fresh signing seed
and a fresh oracle key. Every one of the 96 secure outputs matched the timed
file, with 192 signature replays, zero refusals and zero replay mismatches.
All times below are seconds. The 18 s secure target is an uncalibrated local
check. The adjusted timed step 16 target is 16.610 s.

| Stream | Timed total | Timed 16 | Secure total | Secure 16 | Below 18 s | Proof bytes | Final queries | Last-layer trials |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 22.671 | 9.731 | 31.651 | 13.423 | 4.577 | 49,746 | 1,330 | 751,190 |
| B | 22.651 | 9.664 | 30.923 | 13.017 | 4.983 | 49,394 | 1,319 | 494,360 |
| C | 23.685 | 10.203 | 30.891 | 13.104 | 4.896 | 49,554 | 1,324 | 251,908 |
| D | 23.642 | 9.926 | 31.109 | 13.053 | 4.947 | 49,810 | 1,332 | 165,506 |
| E | 22.854 | 9.717 | 30.941 | 12.343 | 5.657 | 49,426 | 1,320 | 113,314 |
| F | 22.798 | 10.076 | 30.040 | 12.791 | 5.209 | 49,426 | 1,320 | 293,697 |

Streams A–E used the local static link. Stream F used the same assembly
linked by `rf-cert final --quick` with Ubuntu GCC 13.3. All 1,024 Lean files
passed the source rule. Setup took 12.890 s locally and 12.602 s with the
Ubuntu link. The local CPU selected v4p and lacks AVX-512 for the Yukon v4
tier. The worst startup was 2.915 s. The slowest steps 1–15
were 1.094 s timed and 1.922 s secure. Peak child RSS was 4.099 GiB.
RSS excludes some charges included in Yukon's cgroup measurement.
The largest observed proof field at step 16 was 49,810 bytes. The mean grew
by 2,517 bytes (5.4%) versus the two original local runs. Six successes
are limited evidence about rare slowdowns. No revised Yukon run has been measured.

A separate LLVM 21 build with CPU contention took 16.814 s timed and 12.869 s
secure at step 16. Its timed result exceeded the 16.610 s target. It is
excluded from the six-stream comparison because the compiler differed.

## Why local verifier times vary

The same final proof from stream F can take twice as long on its first
check in a fresh process. **Transparent huge pages (THP) explain most of
the local outliers.** When Linux tries to allocate a large anonymous page,
it can spend time moving memory to make contiguous space. On this host the
attempts often failed and fell back to ordinary pages. The time spent in
the kernel varied considerably even when the number of faults stayed the
same.

### Memory used by one proof

In a separate CPU 10 process, RSS was 537.76 MiB while waiting for the
first input and had already peaked at 781.36 MiB. The warm-up added 176 KiB.
The first valid proof added 3.49 MiB of resident memory, including 3.05 MiB
of anonymous memory. A second check added 0.32 MiB. Neither raised the
startup peak. These are changes in resident memory, not cumulative allocation
volumes. The [badge initializes reachable top-level constants at startup](../../RecursionFast/Badge.lean#L19).
A small amount of first-touch memory can still trigger expensive attempts
to obtain contiguous 2 MiB pages.

### Startup memory attribution

The verifier initializes a complete Lean submission before receiving a
proof. In three fresh processes on CPU 10, startup ended at 537.9–538.0 MiB
RSS and peaked at 773.5–781.7 MiB at the sampled checkpoints. A separate
unmodified process peaked at 781.4 MiB. The [checkpoint data](startup-profile.csv)
records the timing and memory readings.

**What stays resident.** After initialization, a pointer walk from the 687
persistent object roots in the generated module found 15,510,787 distinct
Lean objects with 409.0 MiB of runtime-reported storage. The table counts
shared objects once, visiting the layout first, then the program and class
table, then the final submission and its predecessor. The first four rows
together comprise [base6](lean/Lvm6VGuard6.lean#L22), 322.9 MiB or 79% of
the measured object graph.

| Reachable data | MiB |
|---|---:|
| [Auxiliary blocks](lean/Lvm6NodeLayF.lean#L299) in the deployed layout | 191.7 |
| Rest of [layQ6](lean/Lvm6NodeLay.lean#L73) | 20.9 |
| [Loop program](lean/Lvm6VGuard6.lean) | 60.7 |
| [Class table](lean/Lvm6VPhiP6.lean#L53) and remaining base data | 49.5 |
| Final extractor specification and machine program | 25.7 |
| Additional data reachable from [submissionCompact](lean/CombinedCert.lean#L203) | 23.3 |
| Other persistent objects | 37.1 |

The layout's 12,788 auxiliary blocks contain 455,728 rows represented by
8.1 million objects. The [layout builder](lean/Lvm6NodeLay.lean#L54)
expands the auxiliary rows into nested lists. The runtime keeps these
globals alive even when a check uses only a projection. The final
[submission](lean/CombinedCert.lean#L15805) also inherits fields via
[probe and candidate](lean/CombinedCert.lean#L1268). The predecessor's
23.3 MiB is additional reachability, not a guaranteed saving from removing
one definition. The 409.0 MiB figure is not total RSS. It excludes code,
allocator overhead and data outside the measured roots.

**What drives the peak.** The [static guard](lean/Lvm6VGuard.lean#L205)
checks the deployed layout and program. Its [class-table check](lean/Lvm6VPhiChkG.lean#L184)
took 1.47–1.69 s of 4.73–5.10 s of instrumented initialization. In run 1,
the following intervals account for almost 293 MiB of temporary RSS growth.

| Checkpoint | RSS (MiB) | Change (MiB) |
|---|---:|---:|
| Before the class-table check | 488.8 | — |
| [Build 3,568,370 keyed rows](lean/Lvm6VPhiChkG.lean) | 694.3 | +205.5 |
| Extract the keys | 721.5 | +27.2 |
| [Build the slot index](lean/Lvm6VPhiChkQ.lean) | 768.4 | +46.9 |
| Map coefficients and fold the table | 781.7 | +13.4 |
| After the subsequent node layout check | 497.1 | −284.7 |

The row array grew from a requested capacity of 3,000,000 to 6,000,002.
Unused capacity is not necessarily resident. The final side array was empty.
The 20-element subfield root list took 0.064 ms in run 1. The preceding
Boolean guard accounted for the apparent spike at the next object initializer.

**Where to optimize.** For retained memory, investigate a compact representation
of the auxiliary rows. For peak memory and startup time, target the keyed
rows and their index, preserving the guard's checks and proving equivalence.
Neither change is known to improve the timed proof check or its THP stalls.

**Method.** A separate diagnostic copy of the gate-generated C recorded
monotonic time and Linux process RSS after module initialization calls,
object and scalar initializers, and individual guard stages. The executable
used the original Lake linker inputs with the diagnostic object substituted.
The third run rejected the harness warm-up and accepted stream F. The
pointer walk ran after the final RSS sample and used Lean's object sizes,
deduplicating by address. The CSV assigns bytes to the first initializer
that reaches each object, so it differs from the grouped walk above.
Elapsed times are per interval. Sum nested checkpoints 707–719 for the
class-table check. Blank object columns indicate no object root at that
checkpoint. The harness and submitted executable were unchanged.

### Generated C review

These counts describe the baseline before the [checkpoint optimization](#checkpoint-verifier-optimization).

I counted calls in a diagnostic copy of the gate's `RFBadgeVerify.c`
(SHA-256 of the original
`c9e0cca32225d234ae5fef947663d71a693401bee118100ae337789f383ab085`).
All six saved final proofs passed separately. The counts below are dynamic
calls from this translation unit. They exclude allocations inside separately
compiled libraries. The second phase includes command-line handling and one
verification per fresh process. Counter instrumentation changes timing, so
these runs do not replace the timing experiments.

| Generated operation | Startup | After startup, one proof |
|---|---:|---:|
| Constructor allocation requests | 117,219,645 | 821,683–821,719 |
| Constructor storage requested | 2.49 GiB | 21.90 MiB |
| Closure allocation requests | 8,764,542 | 33,542–33,555 |
| Calls to `m2B` | 19,584 | 367,656 |
| Fresh `m2B` result objects | 19,008 | 256,591 |

Constructor bytes count the 8-byte header, pointer fields and scalar data
rounded to 8 bytes at each executed `lean_alloc_ctor` site. These are
cumulative requests. Freed storage can be reused. They are neither peak RSS
nor a count of calls to the OS.

**Timed path.** [m2B](lean/Lvm6VMulB.lean#L65) reads each operand's two
64-bit coordinates directly. The emitted C tests whether the second operand
is exclusive (line 118746) and reuses it 111,065 times per proof. The
remaining 256,591 products each allocate a 24-byte result (line 119288),
5.87 MiB cumulatively and 31% of direct constructor allocations. This is
the first place to test a change to operand lifetimes or an unboxed
accumulator. The count was identical on all six proofs and does not by
itself explain occasional 90 ms checks.

**Startup path.** The following costs occur before the first proof.

- [Auxiliary rows](lean/LvmTypedLayout.lean#L196) are nested lists of
  tuples. The row builder allocates small objects separately. In the
  [keyed table](lean/Lvm6VPhiChkG.lean), an array holds contiguous
  pointer slots. One hot branch allocates a coefficient and a pair
  separately (C lines 318572 and 318603), 2,115,084 times each. The two
  coefficient limbs are inline inside the coefficient object. Small
  natural numbers can be immediate values.
- [bOff6](lean/Lvm6QLinkBridge.lean#L31) maps the entire plan to lengths,
  takes a prefix and sums it (C lines 230033–230047). It ran 4,408 times.
  The shared `lens6` map allocated 14,726,060 list nodes across its callers
  (line 229935). Precomputed prefix offsets could remove repeated scans.
- [Row.w](lean/LvmLoopIR.lean#L148) creates an equality closure and a
  `some` value 6,027,588 times each (lines 230664–230670). Matching the
  operation and comparing the type directly could avoid both.
- [phiChkG](lean/Lvm6VPhiChkG.lean#L184) retains the source array while
  mapping its keys (lines 323695–323703). A separate diagnostic link of
  the original object traced `lean_copy_expand_array_nonlinear` and
  confirmed one copy of 3,568,370 pointer slots (27.2 MiB) here. This is
  a shallow copy. It does not duplicate every coefficient. Producing
  separate key and coefficient arrays directly could avoid it.
- The same check unconditionally calls [mkIx](lean/Lvm6VPhiChkQ.lean)
  on the side array (C line 323778). That array was empty. The
  implementation still visits 1,048,576 slots and copies a 1,048,577-slot
  count buffer. The second index took about 90 ms in startup profile 1.
  A proved empty-array case could bypass that work. The main index fill
  loop also allocated 3,568,370 state pairs (line 306010).

The Lean source is the place to test these changes. The gate regenerates
the C, and any change to a certified definition must preserve its proofs.

### Fixed-proof experiment

The badge and the signed proof stayed fixed throughout. Each fresh process
ran single-threaded, rejected a fresh harness warm-up and then checked the
same valid proof three times. The file was staged on tmpfs after warm-up.
Only the first proof check matches the competition's fresh-process pattern.
The next two checks diagnose reuse. Times use the larger of elapsed and
badge-reported time. The 64 ms rule applies to the **median of three fresh
processes**, so individual misses below are not submission rejection rates.

In the baseline, 7 of 24 first checks exceeded 64 ms on CPUs 0 and 10.
All seven spent 30–60 ms in kernel mode. Across the 24 checks, the largest
measured CPU scheduling delay was 0.366 ms. The slowest of the 48 immediate
repeats took 42.309 ms. The badge starts its own timer after reading the
proof file ([timedCheck](../../RecursionFast/Badge.lean#L122)). Slow checks
were also slow on that internal timer.

For the comparison, each four-process block ran default, THP disabled,
THP disabled, default. Only the diagnostic child received
`PR_SET_THP_DISABLE` before exec. The host setting and harness were unchanged.
Each CPU ran six blocks. The host used `madvise` for THP and
`defer+madvise` for defragmentation.

| First checks | Median | Slowest | Above 57.6 ms | Above 64 ms |
|---|---:|---:|---:|---:|
| Default, CPU 0 | 40.457 ms | 100.698 ms | 2/12 | 2/12 |
| THP disabled, CPU 0 | 38.510 ms | 41.113 ms | 0/12 | 0/12 |
| Default, CPU 10 | 53.598 ms | 96.001 ms | 5/12 | 5/12 |
| THP disabled, CPU 10 | 38.968 ms | 40.427 ms | 0/12 | 0/12 |
| Default, pooled | 41.024 ms | 100.698 ms | 7/24 | 7/24 |
| THP disabled, pooled | 38.951 ms | 41.113 ms | 0/24 | 0/24 |

All 216 proof checks accepted, including the baseline and repeats. Every
default first check in the paired experiment had 789 minor faults and no
major faults. During each such check the host recorded 15 failed compaction
attempts and five THP fallbacks. Both counts were zero with THP disabled.
The counts alone did not identify slow checks. The seven misses spent
30–60 ms in kernel mode, with at most 0.047 ms waiting to run. Host memory
pressure increased by 14.056–29.944 ms during those checks, compared with
0.173–8.850 ms for the other 17. These measurements overlap and should
not be added together.

Lean uses reference counting. The observed cost is consistent with the OS
handling allocation requests, with no evidence of a tracing garbage
collection pause. The comparison used the same executable and proof in
both arms. It did not profile individual allocation sites.

The [raw observations](verifier-timings.csv) include all first and repeat
checks. Identify a row by experiment, core, process and check, with check 0
the first verification. CPU and run-queue times come from Linux schedstat.
System time has 10 ms resolution. Counters prefixed with `host_` cover the
entire machine, so they can include unrelated work. Empty fields were not
sampled in the baseline.

**Competition implications.** Keep the default-memory measurements for
release decisions. The disabled arm estimates verification cost without
these stalls. It does not change what Yukon runs. The
[badge launcher](../../harness/rfh/checks.py#L260) sets the environment,
and the submission cannot select a memory policy for it. Yukon's original
run stopped before verification. Its published `thp_shmem_enabled` describes
shared memory, not the anonymous heap. Local outlier rates cannot be
extrapolated to the EPYC host from that setting.

### Reproducing the comparison

Use a trusted compiled badge and one saved stream from the local test below.
In the Nix dev shell, set `verify` to the absolute path of the Ubuntu
badge executable and `stream` to the absolute path of the run directory
containing `secure16/`. Both must be in the checkout for these mounts.
Set `core` to an available performance CPU. Run once per CPU and redirect
stdout to a different JSON Lines file each time. This uses the same Ubuntu
libraries as `rf-cert`. It does not run the full competition sandbox.

```sh
noble=$(sed -nE 's|.*--ro-bind (/nix/store/[^ ]+-yukon-noble)/usr /usr .*|\1|p' "$(command -v rf-cert)")
test -d "$noble/usr"
bwrap --unshare-net --unshare-pid --die-with-parent --proc /proc --dev /dev \
  --ro-bind /nix/store /nix/store --ro-bind "$PWD" "$PWD" --tmpfs /tmp \
  --ro-bind "$noble/usr" /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --chdir "$PWD" -- python3 -B submissions/final/tools/bench-verifier.py \
  "$verify" "$stream" --core "$core" --tmpfs /tmp --blocks "${blocks:-6}"
```

On a compatible native Linux system, run
`python3 submissions/final/tools/bench-verifier.py "$verify" "$stream" --core "$core"`
directly. The diagnostic requires readable procfs counters. It leaves all
host settings unchanged.

### Repeating the local test

From the repository root in the Nix dev shell, use a fresh working directory.
The CPU list below is specific to the i5-14500 host. The released assembly
already includes all three tiers. The local script uses fresh processes,
the real oracle, the ready/go handshake and byte comparisons. It measures through process exit without the official
sandbox, badge or scoring machinery. After each stream it regenerates the data
from the seeds and checks both runs’ statements against the harness.

```sh
work=$(mktemp -d .lake/secure16.XXXXXXXX)
mkdir "$work/setup"
cargo build --manifest-path service/Cargo.toml --release --locked --offline
"$GCC" -static -O2 -pthread submissions/final/prover/*.s -o "$work/prover" -lm
taskset -c 0,2,4,6,8,10,12,13 "$work/prover" setup "$PWD/$work/setup"
taskset -c 0,2,4,6,8,10,12,13 python3 submissions/final/tools/bench-secure.py \
    "$work/prover" service/target/release/rf-oracle "$work/setup" "$work/runs" --streams 5
```
