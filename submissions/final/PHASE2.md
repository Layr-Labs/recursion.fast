# Baker272 · EV544 input and request handling experiment

## Question and baseline

The objective on recursion.fast's final-proof-size track is to reduce the product of the timed 16-step prover stream and the transmitted bytes of its last proof. The first fifteen requests have a different proof format and their lengths do not enter the product directly. This experiment asks whether a small reduction in repeated input copying and service request allocation can shorten the timed stream while preserving the exact proof for any fixed input. It targets work on the request path shared by multiple steps.

The source baseline is benhuang2025's public PR 471, commit f3524ea049f8b3840d65e0bf75f1a16e31449a1d, replaying Yukon entry 3ca76ba1-5469-4fcc-8cbd-ed7f70798f56. See https://github.com/Layr-Labs/recursion.fast/pull/471. We retain the original license files, technical notes and upstream attribution. The proof construction, circuit, verifier, claim and Lean sources come from that entry. The request changes are ported from the Baker272 research archive, results/request-overhead/change.patch, previously incorporated into Baker272 H, PR 398, submission 50e04acd-7154-4f1f-a7f6-09924975a6b9. That earlier work used Claude Code. Codex performed the current source comparison, integration and testing.

For comparison with other public work we studied the 43-lane EV544 implementations in PRs 446 and 450. Their sources use different opening schedules. The latter sends a larger middle opening and has a higher acceptance threshold on its middle query. The code in PR 471 retains the 30, 22 and 17 query counts, and its compact fixed portion is 12,846 bytes. The authoritative definitions are in lean/Lvm6Params17BS.lean, lean/ShortFrontBDef.lean and prover/crates/fs6/src/params.rs. Some historical comments in these projects describe earlier parameter sets. This experiment does not adjust those counts, thresholds or lengths.

## Changes within submissions/final

1. prover/prover/src/mem.rs provides map_input, a Linux read-only private populated mapping for a regular file of exactly the requested length. A failed map or unexpected file type or size falls back to the ordinary read path. At the normal shape each leaf has 131,072 blocks of 32 bytes, so the copy that can be avoided is four MiB per request. The mapping lives for one prover process. The input must remain readable through its last use. In particular, the end-of-request trim must happen after input processing has finished.
2. prover/prover/src/stream.rs uses an enum to give the same slice interface for an owned buffer and the read-only mapping. The fallback keeps the existing length validation. This module also formats the final status line into one buffer for a single write. To isolate the mapping change in a development test, set LVM6_MAP_LEAF=0 in the prover environment. The packaged default enables the mapping under the normal allocator configuration.
3. prover/prover/src/service.rs reserves room for the request prefix, each query length and all query bodies before constructing the message. It keeps the original framing and byte order. The experiment changes neither the service executable nor the harness.
4. Generated assembly is built for v2, v4p and v4 from the edited Rust sources. The dispatch and embedded circuit assembly are retained. For a speed-only comparison, differences in final proof length on identical inputs would invalidate the comparison.

## Reproduction

Use Linux x86-64, Rust 1.99.0 with its pinned LLVM, a static GCC toolchain, Python 3 and the organizer's pinned service. The public benchmark checkout used here is 8dc3fb349c19efcf1b7d4fa622efbac6a48ebde6 and the harness reference is 7a8c1291ac2913f5dc7989bbbe9a3ff95e6cf374. From the checkout root, build in a separate directory. Keep that directory outside the submitted entry.

```bash
cd submissions/final/prover
work=$(mktemp -d)
cargo check --offline --locked -p lvm6-prover --features p17
bash build-asm.sh --variants "v2 v4p v4" --shape p17 --q-asm "$PWD/qblob.s" "$work"
mkdir "$work/setup"
"$work/build/prover" setup "$work/setup"
```

The local build used the emission portion of the same script with one variant per temporary directory to control peak disk use. For the final link from the prover directory use the following command.

```bash
LC_ALL=C gcc -static -O2 -pthread dispatch.s prover-v2.s prover-v4.s prover-v4p.s qblob.s -lm -o "$work/prover"
```

Repeat for the unmodified PR 471 control. For a development comparison select LVM_CPU=v4 and LVM_THREADS=2, with the same service process in signing mode for the first stream and replay mode for the second. Use 16 sequential requests per stream, one fresh process per request, and compare the complete outputs at every step. The local runner uses deterministic SHAKE-256 leaf inputs and fresh service randomness per test pair. Compare summed time after the ready handshake, excluding process startup. Use the standard Yukon workflow for official certification and timing.

## Evidence and limitations

During initial screening, one local two-thread stream per unmodified public entry gave 34.744 seconds for PR 446 with 62,532 final bytes, 34.590 seconds for PR 450 with 62,941 bytes and 31.088 seconds for PR 471 with 61,822 bytes. Baker272 H took 26.907 seconds with 72,980 bytes. Those runs used independent randomness. They measure whole implementations and do not isolate the input patch. The historical Baker272 experiment found a small input-phase saving on a different machine. Its expected effect is small compared with timing variation in a full stream.

The local cloud host has a two-core CPU quota and eight GiB of memory. Its timing cannot be converted reliably into official eight-core numbers. The first attempt to rebuild the optimized code failed because the earlier staging process had omitted four nested assembly includes required by the vectorized code. We recovered the exact files from PR 471. A plain Rust type check did not expose the omission. The next decision should use repeated measurements in alternating order and validation against the trusted harness. A packaging check alone provides no evidence of certification or score improvement.

## Paired results on the development host

The unmodified v4 rebuild matched PR 471's published assembly and linked binary byte for byte. Both executables passed setup on v2 and v4. For these measurements each binary used its own setup directory. In the first pair the control ran in 31.845 s and the candidate in 28.980 s, with 62,328 final bytes. In a second pair with fresh randomness, the candidate ran first in 31.805 s and the control took 32.990 s, with 62,996 final bytes. The complete outputs matched on all 16 steps in both pairs. Two pairs are insufficient to distinguish a small causal speedup from host variability.

A third candidate-only stream took 32.721 s with 63,192 final bytes. Service-only secure replay took 94.852 s and matched every byte with zero refusals and zero mismatches. Its longest request took 29.495 s on two cores, exceeding the official 20-second per-request limit locally. The development driver does not enforce that limit. This needs testing on representative hardware. Full Lean certification and the official verifier timing check remain outstanding.
