The current prover adds Rice compression after the shared sumchecks.
See [the current entry notes](../NOTES.md) for the final byte layout and tests.
The following sections describe the underlying shared sumchecks before this compression.

# Shared sumchecks for the Yukon final proof

## Status

The candidate reduces the terminal front from 6,208 bytes to 4,864 bytes.
The prover and verifier both use tag 3 for the new format.
Use the matching prover and verifier together.
The verifier keeps the existing field and the three opening trees.
The [leaderboard](https://www.yukon.org/recursion.fast?objective=proof_size_bytes) listed 39,160 bytes on 26 December 2026.
The comparison uses submission `fa775574-c4e9-46cc-a011-4a7c6e20cf0e` and commit `ac56026f3f138f0145d9c23ffe6aa291f2efd0c2`.

Lean checks `RecursionFast.Challenge.certified` for the shared verifier and extractor.
The claim file keeps the pinned knowledge error, completeness error, query limit, and fuel.
The proof uses only `propext`, `Classical.choice`, and `Quot.sound`.
The claim covers the verifier and the extractor.
The benchmark separately checks the native prover.

## Full season result

The private run of Yukon's season harness returned `ACCEPT` for the final-proof track on 26 December 2026.
The final proof used 37,442 bytes.
That saved 1,718 bytes (4.39%) against the smallest published proof.
The format change accounts for 1,344 bytes.
The authentication data used 374 fewer bytes on this input.
Different inputs can change that saving.

| Measurement | Private season run |
|---|---:|
| Stream | 16 × 131,072 blocks |
| Signed file | 167,916 bytes |
| Verifier queries | 1,038 |
| Total timed proving | 20.009117906999933 s |
| Secure step 16 | 16.665982805999988 s |
| Final verification median | 44.457971 ms |
| Time × proof size | 749,181.3926738915 s·B |

The harness used `harness/season.toml` without changes.
The first attempt on a `c3d-standard-16` exceeded the 20-second limit on secure step 16.
The successful run used a `c4-highcpu-24` with the same certificate and prover binary.
Both passes produced identical outputs at each step of the successful run.
The service matched all 31 signatures.
The verifier rejected all five incorrect statements.
Outputs 2 through 15 exceeded 64 milliseconds, so the entry does not qualify for the `every` track.
Only Yukon's designated machines can produce an official score.

## Byte count

| Quantity | Pinned protocol | Candidate |
|---|---:|---:|
| Field elements in the front body | 329 | 248 |
| Bytes per field element | 16 | 16 |
| Nonces | 140 | 86 |
| Nonce bits in use | 989 | 624 |
| Nonce bytes after field elements | 120 | 72 |
| Front bytes including the header | 6,208 | 4,864 |
| Other fixed bytes | 13,264 | 13,264 |
| Fixed bytes | 19,472 | 18,128 |
| Total bytes with 19,688 path bytes | 39,160 | 37,816 |
| Total bytes with 21,024 path bytes | 40,496 | 39,152 |

The 37,816-byte calculation holds the original path length constant.
A changed transcript changes the oracle queries and can change that length.
The upper bound uses the three heap models in [SharedPaths.lean](../lean/SharedPaths.lean).
The models allow 16, 12, and 9 distinct leaves.
They bound the combined authentication data by 168,191 bits.
The verifier rounds the combined length up to whole bytes.
[SharedSize.lean](../lean/SharedSize.lean) proves the size equation for the actual sparse restoration and polynomial repair.
The theorem requires the heap opening hypotheses and the final cursor equality.
The complete verifier still needs a proof that its accepted paths satisfy those hypotheses.

The gate and wire sumchecks previously sent 82 coefficient values.
The candidate shares those rounds with Keccak.
It sends one additional full witness value at the wire endpoint.
The original bit-plane value remains necessary for the Frobenius check.
The net saving equals 81 field elements and 48 trailing nonce bytes.
This corrects the earlier 39,144-byte estimate.

## Implementation

- [src/lib.rs](src/lib.rs) computes both shared blocks and the last Keccak layer.
- [src/sponge.rs](src/sponge.rs) computes four-round segments and forward and inverse chi polynomials.
- [src/arithmetic.rs](src/arithmetic.rs) folds the gate and wire tables.
- [src/wiring.rs](src/wiring.rs) reads the actual `rowsKG` matrix from [Export.lean](Export.lean).
- [src/transcript.rs](src/transcript.rs) takes an oracle callback and checks the search limits.
- [src/codec.rs](src/codec.rs) packs the nonces and rejects overflow.
- [src/native.rs](src/native.rs) uses the committed stack, Keccak tables, matrix, and native oracle transcript.
- [native.py](native.py) links those rounds with the accelerated terminal and the existing opening prover.
- [Spans.lean](Spans.lean) exports the query lengths for the polynomial recovery trace.
- [PackedBundle0308.lean](../lean/PackedBundle0308.lean) selects the shared terminal for the existing dispatch.

The first block shares 15 weighted cubic rounds and five ordinary quartic rounds.
An explicit equality factor raises the gate polynomial degree from two to three in the five ordinary rounds.
The prover then sends the three gate evaluations.
Four Keccak rounds remain in that layer.

The next block shares 15 weighted quadratic rounds and six ordinary cubic rounds.
The verifier changes the evaluation point for the public matrix only.
The witness retains its original evaluation point.
The prover sends the full witness evaluation before the last three Keccak rounds in that layer.
Each fresh mixing draw uses a one-bit work check and a six-bit nonce.
The verifier rejects singular coordinate changes and zero mixing values.
The compact prover reports an error on nonce exhaustion.

## Lean coverage

[SharedCodec.lean](../lean/SharedCodec.lean) proves both nonce round trips and the bit count.
[SharedSpec.lean](../lean/SharedSpec.lean) proves closure of the two polynomial families and the local mixing bound.
[SharedBlock.lean](../lean/SharedBlock.lean) proves the initial draws, the five extra draws, gamma batching, and block composition.
[SharedInstances.lean](../lean/SharedInstances.lean) applies these results to the Keccak, gate, and wiring families.
[SharedWire.lean](../lean/SharedWire.lean) proves the change of coordinates and the transition between wire modes.
[SharedTwin.lean](../lean/SharedTwin.lean) connects the executable blocks and public matrix evaluator to their algebraic definitions.
[SharedJoined.lean](../lean/SharedJoined.lean) joins the gate, matrix, and Keccak reductions.
[SharedGrid.lean](../lean/SharedGrid.lean) proves the complete terminal reduction.
[SharedGridTwin.lean](../lean/SharedGridTwin.lean) connects the executable verifier to that reduction.
[SparsePack024.lean](../lean/SparsePack024.lean) restores the sparse rows and omitted coefficients.
[PackedBundle0335.lean](../lean/PackedBundle0335.lean) proves the layout for 279 replay queries.
The extractor reads 2,067 dense words.
[SparsePack029.lean](../lean/SparsePack029.lean) proves the terminal requires 453,402 program words.
The complete extractor requires 1,014,137 words.
[Solution.lean](../lean/Solution.lean) proves the contract certificate for this implementation.
[Audit.lean](Audit.lean) checks the dependencies of 26 declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` appeared in the audit.

## Reproduction

Use the repository's pinned Lean toolchain and Lake dependencies.
The local build requires the Mathlib cache and CompPoly sources.
Keep Git object `58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13` available for the Rust primitives.
The test script extracts those primitives under `.lake/fusion/baseline`.
On macOS it adds the missing `libc` build dependency to that local copy.
Offline Cargo needs a cached copy of that dependency.

Run these commands from the repository root.

```sh
python3 submissions/final/fusion/check.py --lean-only
python3 submissions/final/fusion/check.py --live
```

The second command also runs the Lean checks.
It exports 2,104,722 matrix entries and runs the Rust tests.
[Replay.lean](Replay.lean) replays the two transcript fixtures with local unkeyed Keccak.
The dense fixture uses a separate closed-form matrix.
The second fixture uses the actual terminal matrix and 9,613 columns that affect only the B input.
The homogeneous gate equations hold for that fixture.
It does not represent a valid signed recursive node.
The tests supply synthetic segment inputs, headers, and final batching values.
They check the Frobenius batching formula separately.
The production service uses keyed oracle answers.

## Native build

The repository includes the generated GNU assembly in `prover/`.
The harness uses those files directly.
The following commands regenerate the modified assembly from the repository root.
First run the local checks above.
Keep the pinned commit available in Git.

```sh
rustup target add x86_64-unknown-linux-gnu
python3 submissions/final/fusion/native.py
```

The generator reads the original assembly at the pinned commit.
The optimized assembly uses Rust 1.97.1 and targets Zen 4.
The first Keccak round computes the Boolean coefficients on 64 bits together.
Later rounds use eight workers for the larger tables.
The test transcripts match the dense reference byte for byte.
The bridge uses its exact frame layout and calling conventions.
Review those offsets again if you change the base revision.
The bridge transfers ownership of four state tables and two endpoint arrays per claim.
The original terminal computes the Frobenius values and openings.
It uses 1,344 bytes of temporary space for its existing opening offsets.
The prover removes those bytes before the service signs the trace.

[Trace.lean](Trace.lean) replays the final verifier queries on a native proof.
Supply a directory with `step16.bin` and 32-byte files `vk` and `stmt`.
The harness checks the signature, timing, and replay limits separately.
