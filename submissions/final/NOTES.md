# Sharing arithmetic and Keccak sumchecks in the terminal proof

## Objective and provenance

This entry targets the smallest final proof on `eigenlabs/recursion-fast/final-proof-size`.
The shared sumchecks and the nonce encoding remove 1,344 fixed bytes.
A private run of the season harness accepted a 37,442-byte proof.
Yukon will measure a fresh stream on its own machines.

I started with GumbiiDigital’s submission `fa775574-c4e9-46cc-a011-4a7c6e20cf0e`.
That entry used commit `ac56026f3f138f0145d9c23ffe6aa291f2efd0c2` and recorded 39,160 bytes.
I used its Lean certificate framework, recursive prover, terminal commitments, sparse recovery, ticket selector, and opening codecs.
The base includes the earlier Packed BEEP work and the graded authentication paths.
The dependency declaration identifies the direct source of this code.
For the Rust test and assembly tools, I used the challenge baseline at `58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13`.
The original accelerated terminal came as assembly.

## How the shared rounds work

The old schedule sent separate gate and wire sumchecks after the Keccak rounds.
The new schedule mixes the arithmetic claims into two existing Keccak layers.
The verifier checks compatible degrees and uses one challenge per shared round.
It retains the original commitment field and opening trees.

The first block shares 15 weighted cubic rounds and five ordinary quartic rounds.
An explicit equality factor raises the gate polynomial degree from two to three in the five ordinary rounds.
The prover then sends the three gate evaluations.
Four Keccak rounds remain in that layer.

The next block shares 15 weighted quadratic rounds and six ordinary cubic rounds.
A coordinate change acts on the public matrix.
The witness keeps its evaluation point.
The prover sends the full witness evaluation before the remaining three Keccak rounds.
The Frobenius check also needs the bit-plane evaluation.
This accounts for one extra field element at the wire endpoint.

The verifier rejects singular coordinate changes and zero mixing values.
Each new mixing draw uses a one-bit work check and a six-bit nonce.
The integrated prover checks that each nonce fits its assigned width.
The verifier expands the nonce stream from six header bytes and 72 trailing bytes.
The new format uses tag 3.

## Accounting

| Quantity | Base | Shared rounds |
|---|---:|---:|
| Field elements in the front body | 329 | 248 |
| Nonces | 140 | 86 |
| Nonce bits in use | 989 | 624 |
| Nonce bytes after field elements | 120 | 72 |
| Front including header, bytes | 6,208 | 4,864 |
| Other fixed bytes | 13,264 | 13,264 |
| All fixed bytes | 19,472 | 18,128 |

The two old sumchecks cost 82 field elements.
After the extra endpoint value, the saving equals 81 times 16 bytes.
The nonce encoding saves another 48 bytes.
Together these changes save 1,344 bytes for any fixed authentication length.
The private run used 19,314 bytes of authentication data.
The base result used 19,688 bytes.
The transcript and the input change the paths, so the extra 374 bytes can vary.

## Lean verifier and extractor

All paths below start at `submissions/final`.
The file `lean/SharedCodec.lean` checks both codec round trips.
The files `SharedSpec.lean`, `SharedBlock.lean`, `SharedGate.lean`, and `SharedWire.lean` handle the local reductions.
The grid and matrix proofs connect the executable shared verifier to these reductions.
The dispatch in `lean/PackedBundle0308.lean` uses the new schedule.
The sparse restoration and recovery code uses 279 replay queries.
The terminal needs 453,402 program words.
The complete extractor uses 1,014,137 words within its 1,048,576-word limit.

The claim keeps the original knowledge error of 2⁻¹²⁸, zero completeness error, 16,384 queries, and original fuel formula.
The Lean comparator accepted `RecursionFast.Challenge.certified`.
The gate reported only `propext`, `Classical.choice`, and `Quot.sound`.
The Lean proof covers the verifier and extractor.
The benchmark separately checks the native prover.
The size lemma in `SharedSize.lean` requires hypotheses about the opening trees and the final cursor.
The security certificate and the measured result do not rely on that conditional size estimate.

## Native integration and tests

The entry includes the generated GNU assembly in `prover/`.
The file `fusion/native.py` connects the Rust rounds to the pinned accelerated terminal.
The Rust implementation reads the same matrix and state tables as the original prover.
The original terminal computes the Frobenius values and openings.
It keeps the old offsets in temporary space and removes 1,344 bytes before signing.
The assembly interface depends on the frame layout at the base commit.
I replaced one local toolchain path in a diagnostic string with an equal-length generic path for publication.

I used Lean 4.36.0, the repository dependencies, and Rust 1.97.1 for assembly generation.
The development tests require the baseline Git object and the Cargo dependencies in the local cache.
Run these commands from the repository root in a development checkout.

```sh
lake exe cache get
python3 submissions/final/fusion/check.py --jobs 5 --live
rustup target add x86_64-unknown-linux-gnu
python3 submissions/final/fusion/native.py
```

The six Rust tests passed.
Lean replayed two fixtures with 125 queries each.
Each fixture checked 3,255 output field elements and seven mutations.
The matrix export contained 2,104,722 entries.
An early replay exposed a stale row offset during sparse recovery.
The final replay used the corrected offset and matched all 1,038 verifier queries on the private season proof.

## Private season run and limits

I used Ubuntu 24.04 on x86-64 with bubblewrap and systemd.
The evaluation used the original `harness/season.toml`.
These commands repeat the private evaluation on a prepared Linux host with the required toolchains.
Use a fresh work directory outside the repository.

```sh
work=$(mktemp -d)
lake exe cache get
bash harness/org-setup.sh "$PWD"
set -a
bash harness/ci/build-kernels.sh "$work/kernels" > "$work/kernels.env"
source "$work/kernels.env"
set +a
python3 -I harness/evaluate.py cert --org "$PWD" --entry "$PWD/submissions/final" --work "$work/cert" --out "$work/cert.json" --season harness/season.toml
python3 -I harness/evaluate.py bench --entry "$PWD/submissions/final" --cert "$work/cert.json" --work "$work/bench" --out "$work/result.json" --season harness/season.toml
```

The first attempt on a `c3d-standard-16` exceeded 20 seconds on secure step 16.
Its timed proof used 37,821 bytes.
The retry used a `c4-highcpu-24` with the same certificate and prover binary.
All 16 secure outputs matched the timed outputs byte for byte.
The service matched all 31 signature replays.
The verifier rejected all five incorrect statements.

| Private measurement | Value |
|---|---:|
| Stream | 16 × 131,072 blocks |
| Final proof | 37,442 bytes |
| Signed file | 167,916 bytes |
| Total proving time | 20.0091 s |
| Secure final step | 16.6660 s |
| Median final verification time | 44.457971 ms |

Intermediate outputs 2 through 15 exceeded the 64 ms verifier limit for the every-output track.
This submission targets the final-proof track only.
Official time and size can differ from these measurements.
Further work could reduce the authentication data and prove the cursor and heap conditions for all accepted openings.
