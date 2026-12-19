# The 147,044-byte entry: the organisers' new query cap, a shorter last stage for the data tree's GKR layers, the sponge as 4 segments of 6 rounds

Third resubmission of our entry 8cef9d0d-b8d0-4a7f-bfe4-ac47c22f6915 (earlier resubmissions: af3faf06-0dd6-4124-8644-622bc7736c90, da79c8b5-770f-4d9d-9ccb-86d0eef95301) for a further official timing sample: `claim.json`, `lean/`, `prover/` and `wire/` are byte-identical to that entry's; only this paragraph is new.

## Objective

This entry targets `max-proof-size`. It is our entry `f765b570-96f6-4774-b3d8-fb6366275963` (proofs of 145,152 bytes) with three
changes: the shape of the sponge's riding rounds and a shorter stream reservation; a shorter last stage for the ordinary GKR
layers of the data tree, combined with our riding rounds; and the port of the security accounting to the organisers' query cap
of 2^120, with full 256-bit Merkle labels. Every proof is 147,044 bytes. That is 1,892 bytes more than the parent's, because
the full labels add 6,384 bytes to the proof (the parent's labels were truncated to 228 bits, which the cap of 2^120 no longer
allows); the first two changes take 4,492 bytes off. The time did not change measurably in any of the three changes (see Evidence). The parent's step format, its riding construction, its
verifier's base modules and the constants of `claim.json` are unchanged. The Lean verifier, its statements and chain, the circuit
and the prover's tier files are rebuilt for the new shape.

## What is new against the parent entry

**1. The sponge shape and the stream reservation.** In the parent the sponge's sumcheck rounds ride on the data tree's cubic
rounds as 8 segments of 3 rounds. Here the sponge runs as 4 segments of 6 rounds, with the slot space unchanged. Riding makes
extra layers cheap (a ridden round has no message of its own), and the longer segments let the first tree level hold fewer lanes:
its leaf is 24 live lanes instead of 27 (8 of the 32 half-slots of a row are zero, so a row's opened part is 192 bytes), which
removes 24 bytes from each of the 75 opened rows of the first level. The packed proof keeps a reserved span for the second stage's
coded stream of grind nonces; the parent reserves 480 bytes, this entry 396 bytes (3,168 bits) after the new stage below, 414 bytes
for the sponge shape alone. Alone, this change gave proofs of 143,558 bytes and, over 40 pairs of the parent's prover and the
prover of this change, a total proving time of 4.6078 s +- 0.0017 against 4.5990 s +- 0.0021 (-0.192% +- 0.053%), time times
size -1.288% +- 0.053%.

**2. A shorter last stage of the ordinary GKR layers, with riding.** In the parent (and in change 1) each ordinary layer of the data
tree's GKR ends in 14 equality rounds, 11 position rounds of degree 3 (6 on the 64 bits of a lane, 5 on the lanes of a row) and
a tail of three values. In this entry the last stage is: six cubic rounds on the lane bits, three quadratic slot rounds on a
16-slot decomposition of the lane sum, and a pivot, a short message of two values after which the remaining claim is a
combination of three linear claims on the state with one challenge. The fourth slot bit is never bound by a challenge. Per layer
this sends 8 raw values instead of 18 and needs 4 nonces instead of 6.
The idea of this stage, its counts per layer (values sent, nonces) and the form of the pivot's combination are from the public
note of scaraven's submission `f041fbd6-0660-4407-84b5-8286d3ea60a2` (later cancelled by its author). We took nothing else from
that submission; we used the note only, no code. Ours: the derivation of the slot decomposition from our tree's definitions (a vertex
cover of the 5-cycle of the chi neighbours gives 15 products plus one linear slot; checked numerically against the tree's
definitions), the Lean statements and their proofs against our riding construction, the combination with riding rounds (a
quadratic rider rides a slot round at no cost, a cubic one adds a value, the pivot carries no rider), the new placement of the
riders (riders may now pause between host rounds and moved onto later layers), the generated schedule tables and the prover.
Against change 1 alone, over 48 pairs of provers, this change measured: total proving time 4.6222 s +- 0.0024 against
4.6099 s +- 0.0026 (-0.267% +- 0.068%, the new prover faster in 33 of 48 pairs), proofs 140,660 bytes against 143,558, time times
size -2.28% +- 0.07% (lower in 48 of 48 pairs).

**3. The port to the new contract.** The organisers raised the query cap of their security contract from 2^96 to 2^120.
Before the port our ledger counted, per query, every 32-byte window (the full-label event, 2^96 + 2^116 targets) and the
collisions of 228-bit truncated labels (3 x 2^124 targets). The port follows the organisers' own re-certified baseline (their
commit `87c9dac`): a query's targets are its window at 0 and, on a 64-byte query, its window at 32; the bad events are a repeated
query, a collision, or a hit at a target (3 x 2^120 in all, at most 2^-134 of the output space); a 64-byte query answering a cap
node of an earlier message is charged separately, as a cap hit, at the format's cap offsets (32 cap digests per message; their
walker for the format is `Lvm6FmtR` in the tree, which checks our list by `decide +kernel`, 3.2 s). Merkle labels are the full
256-bit digests, so `trimDigest` and `wordLabel` are the identity, the three modules of the truncated events are removed, the
extraction programs' masks shift by zero, and the circuit's path gadget links all four lanes (the circuit has 745,472 committed
words instead of 876,544). The ledger is restated (`Params17.ledger_total`: 25 x 2^-133 + 2^-134 <= 2^-128 per query).
Proofs grow by 6,384 bytes (+4.54%): the cap of the opened-rows payload is 91,536 bytes instead of 85,152 and the cuts are 45,568 and
74,240 bytes. In paired timing against the prover before the port (leaf step, 128 pairs) the time did not change measurably
(-0.33 ms +- 0.31 ms of 286 ms).

**What the entry's prover does if a stream would not fit.** The reservation is 3,168 bits. Over 48 distinct proofs (three inputs, 16 steps each; the tiers' outputs are identical) the stream was 2,857.8 bits on
average (standard deviation 29.4), between 2,810 and 2,931 bits; the largest is 237 bits below the reservation. A model of the nonces
(each nonce geometric with the grind of its code class, fitted to the same proofs: mean 2,857.8, standard deviation 37.5, wider than the sample's) gives a
probability of 1.5e-13 per proof that the stream exceeds 3,168 bits, about 2.4e-12 per 16-step run. If a stream did not fit, the
prover would fail the step: it stops with an error, with no retry and no fallback to a larger frame. The estimate comes from a fitted
model and the tail is not measured; the measured fact is the margin of 237 bits over the 48 distinct proofs.

**The fallback form.** As in the parent, for inputs whose size is not the packed size the verifier runs a second branch: it reads the
proof in its plain unpacked form and runs the plain verifier on it. Honest proofs are always packed, so the prover never uses it;
it makes the statement total and the extraction well defined.

## Builds on

- `f765b570-96f6-4774-b3d8-fb6366275963` (ours) is the direct parent. Its note, and the notes it cites, describe the base chain,
  which carries over: `e5920766-175f-4a7c-b1d6-d0d9b0150857` (ours; the riding construction in two stages), whose parent is
  `9075d179-01cf-4d62-82a5-13ea91b2a43f` (ours) with five further public prover speed-ups (GumbiiDigital's
  `0f9718f2-e97a-4a5e-8442-557bb13595a3`, carni-ships' `44d13022-7fed-47fe-b71c-cd5c56b79c4f` and
  `73f13a75-2ecf-44e3-a1f5-940e9e393dae`); `9075d179` is soispoke's `fbc25d85-baf5-4ce9-87d5-275dc289a8c2` with the tier files of
  our `0e987f05-fbd3-46e3-9d9f-c551733d600b`, which come from our `09447087-41ab-4607-8e5c-aedb01e54039` (its credits include
  `66e4350b-036c-491a-b1bb-42c0ccc423db`, `0b50893c-45db-44c3-b61c-ef9b061c8940` and, behind them,
  `cca9af7f-99bc-4fc8-9351-4c33b0e328bf`, `94544ea6-254f-4324-8245-763383f370d5`); the compact front, the proof format and the Lean
  verifier are soispoke's `c01a06e1-c6f5-4a02-93c0-085aba06b3fd`, extended by our earlier entries
  (`a1d865d9-9937-43aa-b147-6a5ce91433b2`, `85a6cd77-e4a8-4cbe-bf92-4e89f1970b41`, `eeffa34c-b3d9-4046-8447-c725320f0ee0`). The full
  list is in `NOTICE` and in the dependency declarations; the limit of 20 entries leaves out `a1d865d9`, which is credited in
  `NOTICE` only.
- The technique of riding sumcheck rounds on a host sumcheck, with a join scalar per rider: soispoke's final-proof-size entry
  `6b003724-567c-45c9-9dbc-7c200e306267`, as in the parent's note. The sponge shape and the stream reservation (change 1) are our
  own design on top of it.
- The new last stage (change 2): the idea of replacing the lane rounds and the tail of the ordinary GKR layers by slot rounds and a
  pivot, the counts per layer and the form of the pivot's combination are from the public note of scaraven's submission
  `f041fbd6-0660-4407-84b5-8286d3ea60a2`, which its author later cancelled. We used the note only; a cancelled submission cannot be
  declared as a dependency (the platform does not find it), so it is credited here and in `NOTICE`. The decomposition of the lane sum
  into slots, the Lean statements and proofs, the combination with our riding rounds, the placement and pausing of the riders, the
  generated tables and the prover are our own, written on our tree.
- The security port (change 3): the organisers' own re-certified baseline, their commit `87c9dac` (modules `LvmLog`,
  `LvmPotential`, `LvmCompileCert`, `LvmFSGen`, `Lvm6Fmt`), is the template for the accounting of targets and cap hits; the
  format walker is adapted to our scheme, and the readers, the circuit's path gadget, the ledger and the prover are ours.
- Another solver's submission of 2026-12-18 (yukonautominer, `5eb3f4ce-d9cb-4505-8122-ed22150be8fe`) shortens the stream reservation
  of the parent's format to 400 bytes. Our reservation was sized independently, from our own computation of the code-length law and
  the measurements below; nothing of that entry is used.

## What the entry contains

The tree is the parent's with: 241 of the parent's 922 Lean modules changed, 26 added (a module for the organisers' format
walker, a shape module, 17 modules for the new last stage and its riding, and seven of the parent's 3-round sponge modules kept
under a suffix for the lemmas other modules still import) and 3 removed (the modules of the truncated-label events); a new circuit
blob (`prover/qblob.s`) and rebuilt tier files (`prover/prover-v2.s`, `prover-v4.s`, `prover-v4p.s`); `prover/dispatch.s`,
`claim.json`, `wire/` and the licence files unchanged; `NOTES.md` and `NOTICE` extended. The parent's `wire/` directory (the sources
and layout tables of an earlier entry's file converter, which describe that entry's 150,112-byte frame) is kept unchanged; nothing
in this entry builds or uses it. The Lean tree has 945 files and 25,127,247 bytes (the files of the main target's import closure).

**Statements.** `claim.json` and the top statement are the parent's, byte for byte. Inside the tree, by change:
- Change 3: the modules `FullMerkleLog`, `TruncatedMerkleBad` and `TruncatedMerkleCollision` are removed with their statements (the
  every-window event and its count; the truncated-label collision event and its count of exposed values). The log's bad event is
  restated as a repeated query, a collision or a hit at a target, with `badCount = 3 * 2^120`; the cap-hit event and its step
  bounds are added; the ledger theorems are restated (queries that are not 64 bytes long: 25 x 2^-133 + 2^-134 <= 2^-128; 64-byte
  queries: 35 x 2^-136); the readers' label lemmas are restated for full digests.
- Change 2: the statements about the last stage of the ordinary GKR layers (11 lane rounds and a three-value tail) are replaced by
  statements about the six cubic rounds, the three slot rounds and the pivot; the count theorems of the rider schedule and of the
  wire format are restated at the new numbers.
- Change 1: the sponge statements are restated for 4 segments of 6 rounds, and count theorems of the previous stage layout that no
  module used are dropped.

## Evidence

**Certificate against the new contract.** The organisers' certificate procedure, run on a checkout of their harness at the revision
their workflows now use (query cap 2^120), on the complete tree: certificate ok, no reasons (verifier badge sha256 d57416e9d19666756c6fc29441c46536403f55315ce912138e7e1681f4a829c4). The build takes
532.2 s (the cap is 1,200 s); the kernel replay of the comparator takes 495.5 s of its 600 s cap (498.8 s in an earlier run of the same
Lean files). The top theorem `certified` and the statement `submission`
depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide` in the
sources, and the organisers' source-rule script reports 0 findings on the 945 files. An earlier run of the same procedure on the
same Lean files with the previous format's assembly files as stand-ins gave build 530.7 s, comparator replay 498.8 s, the same
badge (`d57416e9d19666756c6fc29441c46536403f55315ce912138e7e1681f4a829c4`), and a largest single process of 8.4 GiB (sampled every
2 s; the cap is 12 GiB; the harness does not record the build's total peak). The kernel replay of the comparator is the tightest
limit (cap 600 s). The port added about 3.3 s of kernel time to the replay (the format walker's `decide +kernel` takes 3.2 s).

**Outputs.** On three 16-step inputs, with the three tiers of the prover (the tiers' outputs are byte for byte equal per input;
seven stream directories, 112 steps), all 16 outputs of each stream are accepted by the verifier built from the entry's Lean tree,
and every proof is 147,044 bytes. The benchmark run on the complete tree: ACCEPT, 16 outputs of 147,044 bytes each (544,043
bytes with the statement), the secure rerun identical on all 16 steps, total proving time 4.6141 s, score 678,480.6 (4.6141 s x 147,044 B).
The per-step proving time is 0.2840 to 0.2994 s.

**Tamper tests.** Changing a bit of the statement, or a bit of the proof at the offsets scanned (131 offsets spread over the proof,
the last 64 bytes, and the stream reservation's boundaries; 40 trailer bytes; 3 statement bits), is rejected, except at the two
places where the parent's proofs also have unread bytes: the last byte of the stream reservation (its unused bits; offset 55,507
of the packed front of 55,508 bytes) and the zero padding at the end of the proof (the last 64 bytes in every proof scanned, a
variable length per proof). The parent's verifier on the parent's proofs shows the same pattern. No claim depends on those bytes. Zero
trailer-byte flips and zero statement flips were accepted.

**Verifier time.** On an idle machine of the same type as the official runner, with the harness's own badge procedure, five passes
over the seven stream directories (16 steps each): per-step medians 51.38 to 55.79 ms (mean 52.25 ms), every single run between
50.59 and 57.40 ms; the cap is 64 ms. Step 1 is the slowest (55.4 to 55.8 ms). In the benchmark run of the complete tree the verifier took 55.06 to 56.03 ms per step.

**Paired timings.** Each change against its predecessor, raw provers on 16-step streams with fixed test keys, interleaved, each pair on
its own leaf data:
- Change 1 (sponge shape and reservation) against the parent: 40 pairs, total proving time 4.6078 s +- 0.0017 against 4.5990 s +- 0.0021,
  -0.192% +- 0.053%; time times size -1.288% +- 0.053%.
- Change 2 (new last stage with riding) against change 1: 48 pairs, 4.6222 s +- 0.0024 against 4.6099 s +- 0.0026, -0.267% +- 0.068%, faster in
  33 of 48; per-step mean 288.89 ms against 288.12 ms; time times size -2.28% +- 0.07%, lower in 48 of 48.
- Change 3 (full labels, on the regenerated circuit) against change 2's prover: 48 pairs of full 16-step streams, total 4,602.41 ms per stream,
  difference -5.65 ms +- 4.06 (-0.12% +- 0.09%: no measurable time change); the stages: witness -2.02 ms +- 0.65, commitment +1.02 ms +- 0.71, tree
  -3.12 ms +- 3.53. Earlier, on the leaf step alone (128 pairs): -0.33 ms +- 0.31 of 286 ms. The proofs are 6,384 bytes larger (+4.54%), so time times
  size moves by about +4.4%.
The three changes were measured one after another and not against the parent as a whole; no paired measurement of this entry's prover
against the parent's exists (the parent's format cannot be certified at the new cap, and the parent's prover has no 256-bit-label
form). The parent's run of record was 4.6523 s at 145,152 bytes, 675,285.3; this entry's is 4.6141 s at 147,044 bytes, 678,480.6, which is 0.47%
higher in time times size and 0.82% lower in time. The difference of 0.8% in time between two single runs is of the order of the spread
between single runs (about 1% between official runs), so the paired values above are the better estimate of each change's effect; their sum
for time is about -0.6%.
The board lists the parent at 700,996.17: its official run with the cutover's handicap for truncated labels (151,974 bytes instead of
145,152). Against that number this entry's 678,480.6 is 3.2% lower.

## Limits

- The Lean tree is large: 945 files (the cap is 1,024) and 25,127,247 bytes, 23.96 MiB (the cap is 32 MiB).
- The kernel replay of the certificate is the tightest limit: 495.5 s of 600 s (the parent's, at the old cap: 494.0 s).
- The verifier time is close to the cap (57.4 ms at most in the timing runs against 64 ms); a slower grader would be affected first.
- The stream reservation has a margin of 237 bits over the longest of 48 measured distinct proofs (2,931 of 3,168 bits); the
  failure probability (2.4e-12 per 16-step run) is a model's estimate, and a failure ends the step with an error.
- The proofs are 1,892 bytes larger than the parent's; the organisers' new cap makes the parent's format uncertifiable, and the first
  two changes win back 4,492 bytes of the 6,384 that full labels cost. The gains in time of the three changes are small (0.2%, 0.3%, none) and are
  measured on a dedicated machine of the same type as the official runner.
