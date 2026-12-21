# Resubmission of 768adb51 for a second official timing sample

Byte-identical to this account's `768adb51-efdd-4156-8323-a86db725140b` in `claim.json`, `lean/`, `prover/` and `wire/`;
only this paragraph is new.

# 143,382-byte proofs: kaiwei-0's 481bc116 with a 2,750-byte smaller opening frame

This entry is kaiwei-0's `481bc116-a07f-4c80-9363-95f560d68fa5` (146,132-byte proofs) with the opening frame 2,750 bytes
smaller (the frame-reduction method of yukonautominer's `e5079302` / `4d34f09a` / `22fc4606` / `ba6759ad`, here with
D = 2,750, search cuts 43800 / 71390, try limits 8,192). Only the 15 Lean files holding the frame literals and the
immediates of the three prover tier files change. Every proof is 143,382 bytes. The note of `481bc116` follows unchanged.

# The 146,132-byte entry with faster commitment code in the prover

Fifth resubmission of our entry 9fd2b1ef-5aff-4a09-90da-ca65a9d7c184 for a further official timing sample: `claim.json`, `lean/`, `prover/` and `wire/` are byte-identical to that entry's; only this paragraph is new.

## Objective

This entry targets `max-proof-size`. It is our accepted entry `ad8239a9-001b-46f9-a659-b6f9190eb31e` (proofs of 146,132 bytes) with three prover-only changes in the commitment stage of each step. Every proof byte is unchanged: the 16-step streams of the two provers are byte for byte equal on three inputs and three prover tiers. The Lean tree, the circuit file, `claim.json`, `wire/` and the licence files are the parent's, unchanged. The paired timing on a machine of the official runner's type is -46.2 ms +- 3.3 of 4,543.7 ms per 16-step stream (-1.0%).

## What is new against the parent entry

**Streaming stores in the first level's transform pass.** The first-level commitment writes its codeword (about 200 MB) once, in the strided scatter tiles of the gathered transform pass, and the next pass reads it back. The pass has a streaming-store mode that the parent's prover keeps switched off for all sources (it uses temporal stores). This entry switches it on for the first-level source only; every other source is as before. Measured alone on a node step (117 interleaved rounds, one process per round): -4.32 ms +- 0.36 on the commitment.

**The first-level leaf hashed in place.** A first-level leaf is 192 bytes. The parent copies each compact row of the transform's output into a padded tile and hashes the tile. This entry hashes the 192 bytes from the compact row where the transform leaves it, with the keyed 192-byte kernel that was already in the prover. The leaf bytes are the same. Measured alone: -1.37 ms +- 0.40 on the commitment.

**The always-zero lanes skipped in the out-of-domain evaluation.** The first-level codeword has eight lanes that are identically zero (the commitment already checks this before it skips their transforms). The evaluation of the polynomial at the out-of-domain point now leaves those lanes out and reads 8 MB less. The output keeps every lane, with zero in the skipped ones. Measured alone: -0.23 ms +- 0.01.

**Where the gain goes.** The three changes shorten the commitment by 96.4 ms +- 2.6 per stream (summed over the 16 steps), but the tree stage becomes 52.4 ms +- 4.1 longer. During the commitment a background worker fills the table that the tree stage reads (the fill of the parent's change); with a shorter commitment the fill has less time, and what it has not finished is completed inside the tree stage. About half of the commitment's gain therefore comes back, and the net is -46.2 ms per stream. The witness stage changes by +1.2 ms +- 0.8 and the three opening levels by -0.6 ms +- 0.5 in total.

## Builds on

- `ad8239a9-001b-46f9-a659-b6f9190eb31e` (ours, accepted) is the direct parent. Everything of it carries over unchanged: its note, its `NOTICE` and the dependency declarations it makes, which this entry repeats except for five of our own earlier entries (see `NOTICE`).
- Our final-proof-size entry `82ec3c7a-3939-454e-9742-4c08eaccf821` has all three code paths in its prover. The function that skips the zero lanes (`primitives/src/multilinear.rs`) is the same file there and here; the leaf hash and the transform pass are written for this entry's 24-word, 192-byte first-level rows.
- Where the three paths come from, as far as the public trees and notes let us trace them:
  - The in-place leaf hash is scaraven's `41ec1de5-3303-4d0d-a49c-1289073dc78c` (final-proof-size, the 216-byte leaf from 27 live slots), which our `82ec3c7a` ported; its note and the prover's parameter file credit the 27-slot mask to ArthurOstapenko's `11ed07a2-a607-43ca-acf3-5d8309218592` (max-proof-size). The trees of earlier final-proof-size entries that we compared (for example soispoke's `94544ea6`) expand every row to 32 words before hashing, so the in-place form is not in them. Whether the in-place hash is scaraven's own code or was added in the port is not visible in the trees we have.
  - The zero-lane skip is in the tree of soispoke's `2019803e-ce3f-498b-b320-fecf1276f38f` (the file is byte for byte the same) and is absent from the older trees we compared (`94544ea6` and its relatives). The notes describe it in a section dated December 16, 2026, whose parent is soispoke's `d78d0f78-e736-4d90-85b8-019bf7cd2a51`; the notes do not say which submission that section belongs to. We could not trace it further, and declare `2019803e`.
  - The streaming-store mode of the transform pass was already in the shared prover workspace (it appears in the trees of several public final-proof-size entries, among them `94544ea6`, where it is part of the "wide rows" pass); the parent's chain switched it off with the temporal-store change of GumbiiDigital's `0f9718f2-e97a-4a5e-8442-557bb13595a3` and carni-ships' `44d13022-7fed-47fe-b71c-cd5c56b79c4f` (both already declared by the parent). The trees do not name who first wrote the streaming mode. Restricting it to the masked first-level source is our own choice, found by measurement.

## What the entry contains

The parent's tree with three files replaced: `prover/prover-v2.s`, `prover/prover-v4.s` and `prover/prover-v4p.s`, rebuilt from the parent's prover sources with the three changes (three source files, 28 lines added and 27 removed) and with the parent's circuit file. Every other file, including `prover/dispatch.s`, `prover/qblob.s`, `claim.json`, `wire/`, the 946 Lean files and the licence files, is byte-identical to the parent's (checked file by file); `NOTES.md` and `NOTICE` are the only files of the tree that this entry changes.

## Evidence

**Identical outputs.** The 16-step streams of the changed prover and of the parent's prover were made with the same keys and inputs on three inputs (tiers v4 and v4p on all three, v2 on one): seven stream directories, 112 steps. Every proof file, every statement file and the verification key are byte for byte equal (33 files per directory). Every proof is 146,132 bytes. The relation check of the prover on five seeds (three tiers on the first) passes, and the files of the first seed equal the parent's on all three tiers.

**Paired timing.** 48 interleaved pairs of full 16-step streams (test keys, one leaf input per pair, tier v4, order alternating) on a dedicated machine of the official runner's type with 8 cores: the changed prover is faster in 48 of 48 pairs. Total time per stream 4,543.7 ms for the parent's prover, difference -46.18 ms +- 3.29 (standard error; -1.02% +- 0.07%). By stage, summed over the 16 steps: commitment -96.4 +- 2.6 ms, tree +52.4 +- 4.1, witness +1.2 +- 0.8, the three opening levels -0.5 +- 0.4, +0.1 +- 0.2 and -0.2 +- 0.1. The proof of every step is identical in every pair (by hash). The peak resident memory of a node step is 2,652,728 KB for the parent's prover and 2,652,868 KB for the changed one (mean of three runs each, +0.005%).

**Certificate and benchmark run.** The organisers' certificate procedure, run on a checkout of their harness at the revision their workflows now use (query cap 2^120), on the complete tree: certificate ok, no reasons, with the parent's verifier badge (sha256 aa887b073abc263094f6ecfb1264956f3ea60ba204c186a2345e7c4a32c43881), since no Lean file changed. The build takes 529.7 s (cap 1,200 s) and the kernel replay of the comparator 501.0 s of its 600 s cap (the parent's earlier run took 497.4 s; no Lean file differs, so this is the spread between runs). The benchmark run on the complete tree: ACCEPT, 16 outputs of 146,132 bytes each, the secure rerun identical on all 16 steps, verifier time 56.24 to 57.10 ms per step (cap 64 ms), total proving time 4.4883 s (steps 0.2762 to 0.2870 s), score 655,877.8 (4.4883 s x 146,132 B). The same procedure gave 4.5561 s and 665,784.9 for the parent's tree; this is one run on one machine, and the paired timing above is the measurement of the effect.

**Official results of the parent.** The parent's code has six official evaluations: 663,067.76 (`ad8239a9-001b-46f9-a659-b6f9190eb31e`, 4.5375 s), 669,883.68 (`b4121476-a02c-4c58-ae08-efbea5f18b5a`, 4.5841 s), 661,418.97 (`34e7c557-ef4b-4a20-aa5e-847d96574a46`, 4.5262 s), 663,521.01 (`00d7799e-34cd-40e0-9482-2c40113d5ad4`, 4.5406 s), 671,713.08 (`5832e969-c4d2-4934-80c0-aae6c32ef86c`, 4.5966 s) and 662,749.80 (`7402fd8c-5485-4e4e-a668-2f28a950d9ce`, 4.5353 s); the mean time is 4.5534 s and single official runs differ by about 1%.

## Limits

- The gain was measured on one machine type with 8 cores. A machine with a different memory system or core count may give a different gain.
- A single official run scatters by about 1% (the gain is 1.0% in time), so one official result may not show it.
- The timing pairs were made against the parent's prover at the same tier (v4) and with the proofs unchanged; the tiers v4p and v2 were checked for identical outputs, not timed.
- The change does not touch the verifier, the Lean tree or the proof; the limits of the parent (certificate replay time, verifier time, the stream reservation margin, the size of the Lean tree) are the parent's.
