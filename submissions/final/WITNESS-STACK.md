# Pre-zero the tree stack and avoid copying into dead scratch

This entry optimizes witness construction. It does not change the proof format: the final compact Shape B proof is **116,752 bytes**, and each P17S intermediate proof is **247,528 bytes** in the local season-shape integration test. The objective is lower prover time at the same point on the proof-size axis. Proof-size figures here exclude the oracle transcript and signature; byte equality in the regression tests below compares the **whole signed files**.

## Provenance and scope

The starting point is the bundled `submissions/final` in the official benchmark checkout at `58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13`. It supplies the entire protocol, verifier, extractor, certificate, embedded circuit, Rust workspace, dispatcher and assembly build recipe. The production tree identifies the Compact B baseline update at `5e12d7f` (development frontier `7c795c1c`), and the final-entry certificate update for the current log cap at `87c9dac`. No separately downloaded submission was used. In particular, the performance numbers and the older proof sizes in the historical entry README are not measurements of this patch. The active compact proof length comes from `CompactBVerify.lean` and `fs6::params::PB_COMPACT_LEN`, and is confirmed by the unsigned length prefix of the step-16 file.

Changes are confined to `prover/crates/keccak_gkr/src/tree.rs`, `prover/prover/src/prove6.rs`, the three regenerated prover assembly tiers, and this note. `claim.json`, the entire `lean/` tree, `qblob.s` and the CPU dispatcher are unchanged. The existing certificate is the entry's certificate; this is not a new proof of soundness. There is no new cryptographic assumption, dependency, custom setup artifact, or change to oracle traffic. The submission makes no change to the evaluator, the startup deadline, the stopwatch, or the boundaries between requests.

## Implementation

`Tree::fill_tree_slots` writes the raw tree words in slots 0 through 7 and the middle-state words in slots 8 through 32 of a caller-supplied stack. It leaves the higher slots alone. `Tree::witness` remains available to callers that do not preload: it supplies its own buffer, zeroes the tail and calls the same tree routine. The streaming prover now sets aside a zeroed tree buffer during `preload`, in addition to the pre-existing upper witness scratch. The tree buffer contains no statement, oracle answer or data block. The stream consumes it once with `Option::take`, checks the shape in `fill_tree_slots`, and never returns filled memory to the zero-buffer slot. A repeated proof in a development process without a fresh preload therefore uses the normal allocation path. No assumption about an allocator returning already-zeroed memory is needed.

At `2^17` data blocks the stack has `2^18` words per slot and 64 slots. The tree-only routine previously cleared slots 33 through 63 on the timed path. The prepaid zero buffer removes a `31 * 2^18 * 8 = 65,011,712` byte fill from that path. The early initialization is real work: it uses the startup budget and it changes allocation lifetimes. It does not make the entire prover allocate 62 MiB less, nor do we claim that the full cost of a cold fill is saved in elapsed time.

The second change is at the join between the tree and the independently produced upper witness. For a one-step process, its upper scratch is dead after the join. Copy the ten live upper slots into the destination instead of swapping them, avoiding `10 * 2^18 * 8 = 20,971,520` bytes of writes back into that disposable scratch. Keep the original swap if the buffer is to be reused, including when preparing the compact final node, or when the development diagnostic requests verification that scratch is zero. Neither path skips populating the destination, which is the memory actually committed by the proof. Neither path skips the tree permutations or any transcript checks.

## Build and correctness checks

The three assembler variants were generated with Rust 1.99.0, GNU as 2.42 and gcc-13 on Ubuntu x86-64. Starting with the bundled `qblob.s`, the compact data for `build-asm.sh` can be recovered without a separate circuit export (all temporary outputs below belong in an external build directory):

```sh
as -o "$WORK/q.o" prover/qblob.s
objcopy -O binary --only-section=.rodata.lvm6_qblob "$WORK/q.o" "$WORK/q.bin"
truncate -s 12330026 "$WORK/q.bin"
sha256sum "$WORK/q.bin"   # e0da8583be625669cc6d38724ec05a63e2c604d73e243d31ec86311f69918529
GCC=/usr/bin/gcc-13 bash prover/build-asm.sh --variants 'v2 v4p v4' \
  --shape p17 --q "$WORK/q.bin" "$WORK/tiers"
"$WORK/tiers/build/prover" kat
```

The rebuilt static binary passed the Keccak-256, streaming hash, Merkle root/statement, signature, signed-file codec, schedule, position and keyed-PRF known-answer tests on the available v2 tier. The development machine is an EPYC Milan VM without AVX-512, not the official EPYC 9R14; it could assemble and link the v4 tiers but not execute them. For the larger differential tests we built both versions from Rust with `--release --offline --locked --features p17,embedded-q`, linking the same `q.o` and enabling `target-cpu=x86-64-v3` and `+pclmulqdq` in **both** builds. The season-size `full6 OUT 42 all node` test first compared the deterministic leaf and node signed files, both identical byte for byte.

For the integration test the baseline signed a complete stream with the service's key supplied at `go`. The candidate then ran on the same inputs and key with signatures replayed at their original indices. Finally the candidate ran with signatures replayed again **without the key**. Each pass used eight threads, fresh request processes, `2^17` blocks each step, the dev runner's deterministic per-step data, a locally built release `rf-oracle`, and a fresh verification key for the stream. All 16 files compared equal in both differential passes. There were 32 signatures, 64 replayed signatures across the two comparisons, zero mismatches and zero refusals. The source-rule scan covered 827 Lean files with zero findings. Rendering the declared claim succeeded; neither a source scan nor a development-mode byte comparison is kernel certification.

## Isolated witness timing

In a separate comparison, `full6` was instrumented outside the submission to set `ONE_STEP = true` (the streaming request lifecycle) and print the `witness` phase timer before its built-in `LVM6_STOP_AFTER=witness` exit. We loaded the same signed leaf with `LVM6_LEAF_FROM`, used seed 42, `all node`, and ran six blocks in baseline/candidate/candidate/baseline order, a fresh process each time. The median for node witness construction was **38.794 ms baseline vs 37.022 ms candidate** (12 samples per version). That is about 1.77 ms less in this phase on Milan, not a projected improvement for the entire stream or for the official v4 tier.

## Limits of the measurements

The local comparison was not an official score run. It used the real service on the same host, not a paired secure machine. It did not time the badge verifier, and the sequential passes did not control machine load (assembly compilation overlapped part of the baseline). Absolute or relative integration times are therefore not evidence of an official score improvement. The deterministic quantities are the proof length and the displacement of timed stores. The main tradeoff to check on the official runner is whether the avoided writes dominate any change in allocation layout, cache locality, page faults and process teardown. Review `ready` latency and peak memory as well as `P_total`. No claimed score is supplied. Locally, the configured `yukon setup` and `yukon run` reach the sandbox preflight and stop because the required bubblewrap network namespace setup is not permitted. No sandbox override was used.
