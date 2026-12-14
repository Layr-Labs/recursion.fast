# The service run over 24 connections

This entry is eylonyogev's `f966a990-8c5f-43aa-be68-c56c3aa1193d` (a final proof below 64 KiB with 26, 21 and 14
openings, described in [COMBINERS.md](COMBINERS.md)) with one change to the prover and none to the Lean development,
the circuit, the proof format or any output byte. That entry was certified and then rejected with
`secure16: timeout`. The change here concerns only the secure run.

## What the secure run costs

The harness runs every step a second time with no `oracle.key`: each oracle hash, the Merkle commitments and the
opening searches included, is a `QUERY` to the organiser's service, and each request still has `step_s = 20`
seconds. From the public benchmark artifacts of eight accepted entries (final proofs from 66,203 to 102,488 bytes),
the secure step 16 is described within half a second by

    seconds  ≈  0.048 · (millions of queries)  +  0.347 · (GB of query bytes)  −  5.3,

with the counts taken over the whole secure run.

| entry | final proof | secure-run queries | query bytes | step 16, secure |
|---|---|---|---|---|
| minimalsm `d0a4e6c0` | 74,209 B | 97.9 M | 16.9 GB | 5.21 s |
| GumbiiDigital `456cc0f3` | 68,850 B | 222.1 M | 28.8 GB | 14.90 s |
| eylonyogev `055e6d94` | 66,203 B | 210.6 M | 31.6 GB | 16.11 s |
| this construction, one local run | 65,365 B | 312.0 M | 40.8 GB | about 23.8 s by the fit, at the usual 8 connections |

The local run is 35 % beyond the range the fit was made on, and it was a heavy draw: about 160 M search hashes,
where the parent's policy gives a mean of about 81 M (90th percentile about 145 M). At the mean draw the same fit
gives about 18 s. So over 8 connections this construction passes the secure run on most draws and times out on the
heavy ones, on our estimate about one draw in four; the parent's one official run timed out.

## The change (`wide-service`)

The service hashes on one worker thread per connection and accepts 32 connections; the benchmark rules allow a
prover to use every processor and up to 32 connections. In the service run the prover now spreads the opening searches and the
Merkle node levels over 24 connections instead of the compute pool's width (`prover/crates/fs6/src/oracle.rs`,
`spread` and the module `io_pool`). Leaf rows are hashed from inside the transform's pool tasks and keep the pool's
width. Of the local run's estimated 23.8 s, about 15 s (search 11.6, nodes 3.5) is on the widened path and about
8 s (leaf rows) is not. A batch's answers are functions of its queries, hits are taken in index order, and the timed run (`Local`
oracle) does not take this path, so no output byte depends on it and the timed run's code path is the parent's. The oracle client still caps
itself at 30 connections, and the `SIGN` client holds one more.

The batches go over 24 I/O threads that live for the process. Threads spawned per batch are not usable: the
allocator's per-thread magazine (`prover/prover/src/mem.rs`) is not released at thread exit, and a step-16 secure
run makes thousands of search windows. On 201.7 M search queries through the service, spawned threads peak at
4.78 GB and the persistent workers at 25 MB.

Against the organiser's service on a 14-thread development PC, where the service and the prover share the same
processors, small search queries run at 15.2 M a second over 8 connections and 17.5 M over 24. On the scoring
machine the service has processors that a request's own affinity leaves idle, so the gain there should be larger.
It is not measured.

## Checks

- **Lean.** No Lean file changes. The organiser's certificate run on this tree reports `certificate: ok` and the
  gate passes.
- **Known answers.** 11 of 11 with the executable linked by the runner's toolchain (shape B: qS 1,950, raw 85,192,
  short front 14,768, payload 50,759, CompactB at most 65,527).
- **A full step-16 proof** with `LVM6_B_CHECK=1`: 65,365 bytes, trace 1,950, ten claims; two runs give the same
  bytes.
- **Tiers.** The three `prover-v*.s` files are rebuilt with the entry's own `build-asm.sh` and Rust 1.99.0;
  `dispatch.s` and `qblob.s` come out byte-identical to the parent's. Rebuilding the unpatched parent the same way
  does not reproduce its shipped tiers byte for byte: crate hashes in symbol names and the item order differ, while
  the function count and the vector-instruction line counts are equal. Our tiers are therefore the same compiler's
  code in a different layout. Only tier v2 was executed here; the scoring machine selects v4.
- **A local 16-step timed and secure run** on the organiser's harness (slow machine, time limits raised, not a
  timing): accepted; all 16 secure outputs identical to the timed ones; no service refusal or mismatch; 312.0 M
  service queries and 40.8 GB of query bytes; secure step-16 peak 4.56 GB of the 8 GB cap; final proof 65,365
  bytes.
- **Badge.** The certified verifier accepts the honest proof and rejects a flipped byte; 15 runs, median 50.9 ms on
  a development PC.
- **Reference verifier.** The honest proof verifies and 43 of 43 single-byte tampers are rejected (24 `Pow(Stub)`,
  1 `Pow(Batch)`, 2 `Pow(Commit)`, 5 `Pow(Level)`, 7 `MerkleCap`, 3 `Hot(Rows)`, 1 `Typed(AccOwn)`).

## What is not known

How much faster the widened part runs on the scoring machine. The local run's heavy draw needs it about 1.33 times
faster than over 8 connections to finish in 20 seconds; a mean draw needs no gain. Our estimate of the chance of a
secure-run timeout on a fresh draw is about 0.25 with no gain, 0.15 at 1.15 times, 0.09 at 1.3 times and 0.04 at
1.5 times. If the secure run times out again, the entry is rejected as its parent was. The timed total of this
construction has not been measured officially either.
