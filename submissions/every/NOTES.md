# The 145,152-byte entry: sponge and typed-column sumcheck rounds ride on the data tree's cubic rounds, in two stages, 4,960 bytes smaller proofs at about 0.7% more proving time

Fourth resubmission of our entry 028a42e4-a5ee-4662-b8e9-d14ebb32a4ee (earlier resubmissions: ea73a538-b9ad-46cf-9134-befc82e3063f, d5926b5e-d85b-4af6-9007-65ef5a5809a5, 3244ddcb-faeb-4348-a7ea-395042d16a72) for a further official timing sample: `claim.json`, `lean/`, `prover/` and `wire/` are byte-identical to that entry's; only this paragraph is new.

This entry is our entry `f765b570-96f6-4774-b3d8-fb6366275963` with one file changed: `prover/prover-v4.s`, the tier file the
official machine runs, has 76 loop-alignment directives (`.p2align 5`) inserted before the loop headers of six hot kernels.
No instruction is changed, and the proofs are byte-identical to those of `f765b570`'s code (16 of 16 proofs equal on a
16-step stream). The technique and the choice of loops are those of carni-ships' entry
`77efe990-3776-42e5-9310-5e326153c904`, which applied it to an earlier entry of ours; here the directives are re-derived by a
script of ours on this entry's rebuilt tier file. The effect is small: in 42 interleaved pairs on a machine of the official
type the aligned file ran 0.095% +- 0.073% (standard error) faster, within the spread of official runs (about 1% between
runs); the same change on the earlier entry measured 0.162% +- 0.074% in 42 pairs. The official results of `f765b570`'s code
so far are four runs, with scores 669,528.97, 673,434.95, 673,679.58 and 670,057.79. The rest of this note is the note of
`f765b570`, with the evidence updated to the run of this tree.

## Objective

This entry targets `max-proof-size`. It is our entry `e5920766-175f-4a7c-b1d6-d0d9b0150857` (proofs of 150,112 bytes) with
a new step format. In the old format the sponge's and the typed columns' sumchecks each ran as rounds of their own, and
every round sent its own message. In the new format those rounds are carried by the cubic rounds of the data tree's
GKR sumcheck: one round message serves a tree round and the riding rounds together. Every proof is 145,152 bytes
(it was 150,112), the prover is about 0.7% slower, and the verifier, the circuit, the proof layout and the certificate are new.

## What is new against the parent entry

**Riding rounds.** A sumcheck round message is linear in the claim it reduces. Two sumchecks that bind their next
variable to the same challenge can therefore send one message, the host's round polynomial plus a random multiple of the
rider's round polynomial, instead of two. The multiple is a fresh challenge (a join) drawn when a rider starts to ride. The
host here is the data tree's GKR sumcheck: its eleven plain cubic rounds per layer are the carriers, and its equality
rounds carry nothing (a rider waits through them as a constant, which costs nothing in characteristic 2).

- **Stage 1: the typed columns.** The zerocheck rounds of the typed phase (the 20 variables that bind the typed
  columns) and the wiring rounds that follow ride on the cubic rounds of tree layers 1 to 4. The twenty challenges of the
  zerocheck point are still drawn independently of the host, so the point does not depend on which rounds carry it.
- **Stage 2: the sponge.** The sponge's caller, core and link sumcheck families ride on the cubic rounds of tree layers
  5 to 14. Riders of both stages may share a carrier round.

**Why the proof shrinks.** Every round that rides no longer has a message of its own in the transcript, and the
verifier's challenges for those rounds are the carriers'. The compact front loses the stored field elements of the old
rounds and the transcript needs fewer challenge draws (the transcript's oracle queries fall from 3,371 to 3,241). The
compact proof was 150,112 bytes, becomes 148,864 after stage 1, and 145,152 after stage 2. Two things grow slightly:
each crossing from one host layer to the next needs the riders' current claims, which are sent as extra values, and the
circuit has ten more rows than before for the weight tables that are rebuilt where a sponge rider starts and ends.

**What the soundness accounting had to change.** At the end of a host layer a rider still in flight needs its own
current claim. A first design derived it by division, `(combined claim - host end value) / mu`, where `mu` is the
rider's join scalar. A zero test's honest claim is zero, so the case `mu = 0` is real, and the division rule loses
the doom property there: the join would then have two bad values instead of one and the ledger group for it would not be
admitted. The entry uses a subtraction rule instead. At the close of a host layer with `m` riders in flight, the prover
sends the `m` rider claims `b_j`; the host's end value is then the host's own value plus the sum of `mu_j b_j`
(characteristic 2), and the verifier derives the host's value from it exactly as before. No challenge is involved and
the error of the split is zero. The compact proof carries the same stored words as the division design, so the byte
count is the same. A fresh join at every re-join is necessary: with a reused scalar a prover can hide a false host
claim with certainty, and the schedule draws a fresh one each time. With this accounting every group of the soundness
ledger stays at or below the per-group budget, and every constant of `claim.json` is unchanged: error `2^-128`,
completeness error 0, `qV`, the verifier's fuel. The group ledger of the new schedule is checked by `decide` in the
Lean sources (a changed placement re-checks).

**The joint statement and the chain.** The riding rounds are proved as one combined round family: the host's plain
cubic family plus the scalar multiples of the riders' families is again a plain cubic family, so the unit of the host's own
ledger row applies. The equality-mode riders ride as plain families of one degree more. The end values of each rider
are checked by the rider's own end gadget, and the deferred accumulator form of the wiring's end claim is checked after
the sponge as before. The circuit side re-executes the same schedule: the circuit's gadgets for the joins, the combined
rounds, the layer closes and the rider ends are proved to run the proved schedule, and the chain from the new circuit
through the node entry to the certificate's statement is closed without a hypothesis.

**The fallback form.** The proved relation is the one of the submission's own verifier, and the child that the
extractor reads is its encoding of a proof. For inputs whose size is not the packed size of 145,152 bytes the verifier
therefore runs a second branch: it reads the proof in its plain unpacked form (170,368 bytes of raw transcript plus the
32-byte answers for the 3,241 queries, 274,080 bytes in all) and runs the plain verifier on it. Honest proofs are always
packed, so the branch costs nothing for them and the prover never uses it; it makes the statement total and the
extraction well defined.

**What the verifier does.** The verifier is a compiled Lean program with a proved decision procedure. It reads the
145,152-byte proof, expands the compact front, walks the new schedule (joins, combined rounds, layer closes, rider ends,
then the sponge and the openings) and decides. As in the parent entry, untrusted advice code recovers values that the
packed proof leaves out; the decision procedure is the proved one and the advice is only checked through it. The advice
for the new schedule reads the tree's points at fixed transcript positions and replays the riders' ends with arrays instead
of lists; this is what brings the verifier to about 53 ms per step in an organisers'-style run (the cap is 64 ms).

## Builds on

- `e5920766-175f-4a7c-b1d6-d0d9b0150857` (ours) is the direct parent. Its note, and the notes it cites, describe the
  base chain, which carries over: it is `9075d179-01cf-4d62-82a5-13ea91b2a43f` (ours) with five further public prover
  speed-ups (GumbiiDigital's `0f9718f2-e97a-4a5e-8442-557bb13595a3`, carni-ships' `44d13022-7fed-47fe-b71c-cd5c56b79c4f`
  and `73f13a75-2ecf-44e3-a1f5-940e9e393dae`); `9075d179` is soispoke's `fbc25d85-baf5-4ce9-87d5-275dc289a8c2` with the tier
  files of our `0e987f05-fbd3-46e3-9d9f-c551733d600b`, which come from our `09447087-41ab-4607-8e5c-aedb01e54039`
  (its credits include `66e4350b-036c-491a-b1bb-42c0ccc423db`, `0b50893c-45db-44c3-b61c-ef9b061c8940` and, behind them,
  `cca9af7f-99bc-4fc8-9351-4c33b0e328bf`, `94544ea6-254f-4324-8245-763383f370d5`); the compact front, the proof format and
  the Lean verifier are soispoke's `c01a06e1-c6f5-4a02-93c0-085aba06b3fd`, extended by our earlier entries
  (`a1d865d9-9937-43aa-b147-6a5ce91433b2`, `85a6cd77-e4a8-4cbe-bf92-4e89f1970b41`, `eeffa34c-b3d9-4046-8447-c725320f0ee0`).
  The full list is in `NOTICE` and in the dependency declarations, which the limit of 20 entries shortens (two entries are
  named in `NOTICE` only, see there).
- The technique of riding sumcheck rounds on a host sumcheck, with a join scalar per rider and the rider's rounds bound
  as a sum with the host's: soispoke's final-proof-size entry `6b003724-567c-45c9-9dbc-7c200e306267` (commit
  `bad9b8e58a`), whose note and sources (`lean/Lvm6Ride.lean` and the sponge and typed-phase modules built on it, and the
  prover's rider code) were the design reference. That entry rides the typed columns on the sponge core; this entry rides
  both the typed columns and the sponge on the data tree. A small set of generic helper lemmas in our soundness module
  `lean/Lvm6RideSound.lean` is adapted from `lean/Lvm6Ride.lean` of that entry: about 35 long lines, the closure lemmas of
  plain round families (sum, scalar multiple, degree and length monotonicity, prefix) and the lemma on the escape of the
  joining draw with its docstring. Everything else of the riding rounds is new in this entry: the schedule, the crossing
  rule, the statements and the chain, the circuit, the verifier and the prover. We compared the prover's riding code with that entry's
  prover source (`keccak_gkr/src/unpacked.rs`): no non-trivial line is shared, and nothing of it was taken.

## What the entry contains

The tree is the parent's with: new Lean modules for the schedule, the combined-round soundness, the joint statement, the
node chain, the descent law (the extraction argument at the new size) and the verifier with its advice; a new circuit
blob (`prover/qblob.s`) and rebuilt tier files (`prover/prover-v2.s`, `prover-v4.s`, `prover-v4p.s`); `claim.json` with unchanged constants; `NOTES.md` and `NOTICE` extended. The parent's file transport for its
shortened frame is not needed for 145,152-byte proofs: its compiled converter `prover/y4iowrap.s` is left out. The
parent's `wire/` directory (that converter's sources and layout tables, which describe the parent's 150,112-byte
frame) is kept unchanged; nothing in this entry builds or uses it. The Lean tree has 922 files.

## Evidence

**Certificate.** The organisers' season procedure on the complete tree: certificate ok, no reasons (verifier badge sha256 29b44fafae6bc1373286526120617a7a4bf55e5b66911b1e0505aadc3b6a1649). The top
theorem `certified` and the statement `submission` depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound` (printed by `#print axioms`); there is no `sorry` and no `native_decide` in the sources. The build takes
505.2 s (the cap is 1,200 s) and stays within the 12 GiB memory cap (the harness does not record the build's peak); the kernel replay of the comparator takes 494.0 s of its 600 s cap, at a peak of 2.9 GB.

**Outputs.** On three 16-step streams, all 48 outputs are accepted by the verifier as the organisers' harness runs it, and
every proof of the new prover is 145,152 bytes. The benchmark run on the complete tree: ACCEPT, 16 outputs of 145,152 bytes each, the secure rerun identical on all 16 steps, total proving time 4.6523 s, score 675,285.3 (4.6523 s x 145,152 B).

**Tamper tests.** Changing a bit of the statement, header bytes (two positions), a byte in the middle of the proof or a byte near its
end (offset 144,952, tested on one step), or appending bytes after the proof, is rejected. Changing the last byte of
the proof, or the byte at offset 144,952 on another step, is accepted: the verifier does not read a few slack bytes at
the end of the proof, as in the parent entry. No claim depends on those bytes.

**Verifier time.** 52.96 to 53.78 ms per step in the benchmark run (16 steps); in an organisers'-style run on the same type of
machine 53.0 to 53.9 ms per step (the cap is 64 ms).

**Paired timing.** The parent's prover against this entry's prover, raw provers, 16-step streams with fixed test keys,
interleaved and alternating in order, each pair on its own leaf data: 14 pairs, total proving time 4.5789 s against
4.6113 s, +0.707% +- 0.138% (t = 5.12), the new prover faster in 1 of 14. Time times the largest proof: the ratio is 1.00707 x 145,152 / 150,112 = 0.974, about 2.6% lower
than the parent's (+- 0.14%).

## Expected effect

The parent's six official runs took 4.578 to 4.651 s (mean 4.611 s) at 150,112 bytes; its best scored 687,229.5. A proving time 0.7% longer at 145,152 bytes gives about 4.64 s and a score of about 674,000; the benchmark run on the complete tree, reported above, is a single run of the same procedure. The prover is slower mainly because the riders' tables are evicted from the cache between the tree rounds that carry them, and slightly because the circuit has ten more rows (see above).

## Limits

- The Lean tree is large: 922 files (the cap is 1,024) and 24,831,557 bytes, 23.7 MiB (the cap is 32 MiB).
- The kernel replay of the certificate is the tightest limit: 494 s of 600 s. Large proven tables are shared
  between declarations so that they are proved once; the build passed within the 12 GiB cap (its peak is not recorded).
- The verifier time is close to the cap (about 53.8 ms at most against 64 ms); a slower grader would be affected first.
- The prover is 0.7% slower than the parent's. The entry is a trade of 2.6% in time times size, not a speed-up; the score
  differences of a single official run are of the same order as the effect on proving time.
- The gain is measured on a dedicated machine of the same type as the official runner.
