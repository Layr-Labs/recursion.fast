# R7 typed riders and mean charging on the Q1a entry (December 19, 2026)

This entry is our Q1a entry (children 75/46/29 at query grinds 17/16/16; the section "Children 75/46/29" below,
commit `ecbd7880`) with two changes to step 16's final proof. Both were written and reviewed against Mask27
(`5e66ed1c`) and are stacked here unchanged:

- **R7 typed riders** (commits `e640e094` to `4ac7e671`): the typed phase's zerocheck and wiring have no sumcheck
  rounds of their own. They ride rounds that the sponge GKR already runs. The section "R7 typed riders on the Mask27
  entry" below describes them.
- **Mean charging** (commits `4cf87447` to `d3359874`): truncated MCHG labels are charged at their mean, with a bank
  in the soundness potential and the new bad event `BadHitK`. The labels are narrower and step 16's query grinds go
  from 24/21/20 to 24/19/19 bits. The section "Mean charging on Mask27" below describes it.

Steps 1-15, the circuit `Q`, `qblob.s`, `dispatch.s`, the transcript of steps 1-15 and the contract are Q1a's.

## What the stacking changed

**Lean [exact].** Each of the 963 Lean files is one of the following (checked by `git ls-tree` against the three
reviewed commits):
- 844 files are unchanged from Mask27, 73 are Q1a's text, 25 are R7's and 14 are MC's.
- Six files changed on two sides: `BipartiteBridge` and `Subfield32TwinVTwBFast` (R7 and MC), and `CompactBCert`,
  `Lvm6PhBSp`, `Lvm6VTwBFast` and `Lvm6VTwBSp` (Q1a and R7). For each, `git merge-file` of the two sides on Mask27
  gives no conflict, and the result is the file here byte for byte. The hunks are disjoint, and each hunk is one
  side's reviewed text.
- `CombinedEnd.lean` (R7 and MC) has three conflicting hunks. All three are in the private definitions
  `doomChainBMchg` and `extChainBMchg`, which only the private `restSpecBMchg` uses. The resolution is R7's text with
  `ASpec` replaced by MC's family type `ASpecFam`. A script checked that it equals MC's text with R7's change applied
  (`hpB` dropped, `s.claims` -> `s.1.claims`).
- These two definitions are proof help. Neither they nor any constant of `CombinedEnd` is reachable from the type of
  `RecursionFast.Challenge.certified` or from module `Solution`: the closure, through types and the values of
  non-theorems, has 8,911 constants and contains none of them. No statement and no numeral differs from a reviewed
  text, so the stacking needed no new statement review. The R7 and MC statements were each reviewed by two
  independent reviewers per round.

**Prover.**
- R7 and MC touch disjoint prover code: R7 the rider path (`ride.rs`, `prove_typed_ride`, `B_RIDE`), MC the
  grinds, the label widths and their KAT.
- The step-16 opening-search tables (`fs6/src/search.rs`) are refitted with the recipe both use
  (`tools/search`, `gen.py 284 70000 75.0 0.0`) on R7's short front (10,063 B) and MC's widths and grinds. The
  stopping thresholds are front-independent at λ = 0, so they equal MC's tables. Only `PAYLOAD_TARGET` moves, from
  58,687 to 59,937. Model: mean 62,220 B, 13.53 M nonce candidates.
- Python bytecode caches are not committed: `prover/` holds 252 files under the cap of 256.
- The three assembly tiers are rebuilt.

**Sizes.**

| | Q1a | this entry | |
|---|---:|---:|---|
| step 16 short front | 11,313 | 10,063 | [exact] |
| step 16 queries `qS` | 1,948 | 1,892 | [exact] |
| largest legal compact proof `pzBC` | 66,435 | 65,185 | [exact] |
| `\|π_16\|`, mean over 64 same-input seeds | 64,436.6 | 62,297.1 | [meas] |
| `\|π_16\|`, paired difference over the same 64 seeds | | −2,139.5 (s.e. 52.1) | [meas] |
| step 1-15 proof as Q's child | 284,368 | 284,368 | [exact] |

The seed runs use one fixed step-15 leaf per binary and vary only the step-16 seed (`prover full6 DIR SEED all
node,pureb`).

**Prover time** [meas, host]. Twelve interleaved pairs of keyed 16-step replays: three sessions of four pairs, six
threads on cpus 0-5 (one CCD), against the accepted Q1a packet's binary. Ratios are this entry over Q1a, with
block-bootstrap 95 % intervals:

| | ratio | Q1a / this entry, host ms |
|---|---|---|
| steps 2-15 (no step-1-15 code changed) | 1.0015 [0.9953, 1.0084] | 297.2 / 297.6 a step |
| step 16 without the opening search | 1.0111 [1.0027, 1.0212] | 762.0 / 770.5 |
| step 16 | 0.971 [0.929, 1.018] | 1,121.1 / 1,088.8 |
| P_total | 0.9951 [0.9857, 1.0057] | 5,580.1 / 5,553.0 |

In step 16, the sponge phase now carries the typed rounds (24 -> 39 ms) and the typed phase is gone (11 -> 0 ms).
The level-1 and level-2 query phases fall with the shorter grinds (102 -> 70 ms in L1). The opening search depends
on the nonce draws and the key, so twelve pairs price it only roughly.

**Checks.** The details are in `NOTES.md`.

| check | result |
|---|---|
| Lean build, every `.lean` file of the entry as a root (`RFSubmission`, `qxverify`) | rc 0 |
| axioms of `certified` and of the 119 modules changed since Mask27 | `propext`, `Classical.choice`, `Quot.sound` only |
| `cargo test -p fs6`, default and `p17` | rc 0 |
| `prover setup`, `kat` and `selftest` on `v2`, `v4p`, `v4` | ok; equal digests |
| release files | the runner's link of the committed `.s` files reproduces the `build-asm.sh` binary byte for byte |
| 16-step stream, fresh keys | keyed replays byte-identical 16/16; `qxverify` at this commit accepts 16/16 |
| six dev tampers of step 16 (`rA`, `rwfin`, `rtau:2`, `vW`, `am0:1`, `zrow`) | each: 15 accepted, step 16 rejected |
| cross-negatives | a Q1a stream under this verifier and this entry's stream under Q1a's verifier: 15 accepted, step 16 rejected each; 19 bit flips (steps 3 and 16), all rejected |
| entry caps (`harness/evaluate.py` `entry_caps` on a `git archive` of this commit) | 1,272 files, 963 Lean, 252 prover: within the caps |

**Not done.** No official timed run yet. `tools/refv` has no A-layer and does not verify these proofs; the Lean
badge does.

## Credits

- The idea of riding the typed phase on the sponge's rounds is from soispoke's entry `6b003724` (repository commit
  `bad9b8e5`). R7 took the idea only: its protocol, Lean and prover are written from our own step-16 twin.
- Mean charging, Q1a and the stacking are our own work. Everyone credited in the sections below is credited here too.

## Release files

Built with Rust 1.99.0 and `build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"` (Ubuntu 24.04,
binutils 2.42).

| file | sha256 |
|---|---|
| `prover/prover-v2.s` | `12560622011a5d05849b41bf5ec8558794fa24e36b22f022d37e1bb29becc80a` |
| `prover/prover-v4p.s` | `20abb143b305571f2e0bf9958c1cc9b268d886847df637fa63033f0080bd6f2d` |
| `prover/prover-v4.s` | `f9f356d944b316a4d0b5798ba7a1afa0734f9211ac587df009b359be99e0fb46` |
| `prover/dispatch.s` | `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8` (unchanged) |
| `prover/qblob.s` | `b6169558b77b17858ef5e0c537468e149bc8520d477b6229d7a48d0fed62100d` (unchanged) |
| runner link (`gcc -static -O2 -pthread *.s -o prover -lm`) | `83341b22cbca649c95ecd2aee32bfb3380dbdb8a13da6563aa0e6cbde2df98a1` |

The R7, mean-charging, Q1a, Mask27 and older sections below are inherited documentation. They describe their own
entries, and their `.s` tables and size figures are stale here. R7's and MC's sections are their READMEs as reviewed,
without their release tables.

# R7 typed riders on the Mask27 entry (December 19, 2026)

This entry is our Mask27 entry (the next section, commit `5e66ed1c`) with one change to step 16's final proof: the
typed phase's zerocheck and wiring no longer have sumcheck rounds of their own. They ride rounds the sponge GKR
already runs, joined to the host's round polynomials by two fresh multipliers. Steps 1-15, the circuit `Q`, `Rel`,
the statement of `Solution` and the contract are unchanged.

## R7: the typed zerocheck and wiring ride the sponge GKR

The idea of riding the typed phase on the sponge's rounds is from soispoke's entry `6b003724` (repository commit `bad9b8e5`). We took
the idea only: the protocol, the Lean and the prover are written from our own step-16 twin.

**Protocol.** Sponge layer 1 first draws `τ′` (five) and `μ`. Its 16 instance rounds carry the host's message plus
`μ` times the zerocheck's; its first five position rounds become cubic and carry the zerocheck's last five rounds.
The prover then sends `A, B, C`, the verifier draws `γ` and `ρ`, and the wiring's 21 rounds ride layer 1's last
four position rounds, layer 2's nine and the eight slot rounds under `ρ`. The prover sends the wiring's end value
`w_fin` after the slot rounds; §6.4a is left with one scalar, `v_W`. Both `μ` and `ρ` are needed for soundness.

**Sizes.**

| | Mask27 | R7 | |
|---|---:|---:|---|
| step 16 logical front | 12,888 | 11,208 | [exact] |
| step 16 short front | 11,313 | 10,063 | [exact] |
| step 16 queries `qS` | 1,948 | 1,892 | [exact] |
| `pzBC` (largest legal compact proof) | 66,435 | 65,185 | [exact] |
| `\|π_16\|`, one same-input seed | 64,544 | 63,170 | [meas, host] |
| `\|π_16\|`, mean of our honest streams (3 / 4) | 64,513 | 63,179 | [meas, host] |
| `\|π_16\|`, mean over 64 same-input seeds (`full6` node, HK1's leaf; paired difference −1,229 B, s.e. 56) | 64,422.2 | 63,192.9 | [meas, host] |

**What changed.**
- Lean, the A-layer programs: `Lvm6RideFam` (new: the rider's interface `TyRide`), `Lvm6KMultiLayerB` (`layerR`,
  `rideStart`, `rideTurn`, `layersR`; control `tyRide_ctl`), `Lvm6KMultiHeadB`, `Lvm6KMultiSpongeB`
  (`spongeEnd6Multi` reads `w_fin`), `Lvm6KMultiTwB`.
- Lean, the typed phase: `Lvm6PhBTyZero`, `Lvm6PhBTyWire`, `Lvm6PhBTySpec` (`rideQ2`, `typedEndB`),
  `Lvm6PhBSpecTy`, `Lvm6PhBSpecTyF`, `Lvm6PhBSp`; the twins `Lvm6VTwBTy`, `Lvm6VTwBSp`, `Lvm6VTwBFast`,
  `Lvm6VTwBMA`, `Subfield32TwinVTwBF`, `Subfield32TwinVTwBFast`; the chain `Subfield32Spec`, `CombinedChain`,
  `CombinedEnd`, `CombinedFollow`.
- Lean, the schedule and its literals: `Lvm6Params17B`, `Lvm6FormatP17B` (control `sched_ride_ctl`),
  `ShortFrontBDef` (`frontSpec`, control `frontSpec_tags_ctl`), `CompactBVerify`, `CompactBCert`, `Lvm6XBFront`,
  `Lvm6XBFill`, `Lvm6XBSem`, `Lvm6UnionBExt`, `BipartiteBridge`. The recipes are in NOTES.
- The prover: `B_RIDE` (`fs6/src/params.rs`, `schedule.rs`, `diet.rs`); `keccak_gkr/src/ride.rs` (new: the host
  side) with calls in `unpacked.rs` and `open.rs`; `r3typed/src/prove.rs` (`prove_typed_ride`, the guest);
  `prover/src/prove_b.rs`. The typed prover runs on its own thread and answers the sponge prover in strict turns.
- `tools/r7/`: the badge wrapper, the literal probes, the axiom audit and the stream and negative scripts.
  `prover/tools/run-local.py` forwards `LVM6_B_TAMPER`.

**Checks.** The details are in `NOTES.md`. Lean: full build of this text, axioms of `certified` = `propext`, `Classical.choice`, `Quot.sound`, source rule clean. Prover: KATs on all three tiers; four honest 16-step streams accepted 16/16 by the Lean badge with byte-identical replays; six dev tampers of step 16 (`rA`, `rwfin`, `rtau:2`, `am0:1`, `vW`, `zrow`) give 15 accept / 1 reject each, rejected at step 16 in the layer checks; Mask27 and R7 streams under each other's badge give 15 accept / 1 reject, a shape rejection about 1.4 ms into step 16; 19 bit flips, among them the short front's four padding bits, all rejected. A4: the wiring point shares coordinates with the sponge bit claim's point; nothing in the prover assumes distinct points (native claim checks and the batched-weight check pass on an R7 stream). Limit: `frontSpec` is checked by the kernel in its sizes and tag census, not entry by entry against the schedule (completeness only; NOTES).

**Not done.** No official timed run. The step-16 opening-search tables need no refit (they are front-independent; NOTES). `tools/refv` has no
A-layer and does not verify R7 proofs; the Lean badge does.

# Mean charging on Mask27 (December 19, 2026)

This entry is our Mask27 entry (the next section, commit `5e66ed1c`) with one change on step 16: mean charging of the
truncated MCHG Merkle labels, with the step-16 opening search refitted to the new widths and grinds. Steps 1-15, the
circuit `Q`, the transcript and the contract are unchanged.

## What mean charging is

A truncated MCHG label may collide with another label of its depth (a "hit"). Until now every Fiat-Shamir query of
step 16 was charged as if all the collisions the caps allow had already happened, so the query row carried an
ambiguity term and the labels had to stay wide. Under mean charging the soundness potential carries, per tree, a bank
that rises when a hit actually happens; the node queries prepay that rise out of their nearly idle per-query budget,
and the query row is charged at multiplier 1 at `A_end`, with no ambiguity term. A new bad event `BadHitK` (a base-2
Chernoff tail on the number of hit steps per truncated depth) caps the hits and is a fourth disjunct of `BadOff`.
The labels get narrower and the query grinds get shorter.

**Sizes and parameters.**

| | Mask27 | mean charging |
|---|---:|---:|
| MCHG label widths (trees 0 / 1 / 2) | 31 / 30 / 29 B, 22 truncated depths | 31 B to depth 7 / 8 / 9, 30 B for the next 7 depths, 29 B below; 42 truncated depths [exact] |
| query grinds (`tBits` of `queryT`) | 24 / 21 / 20 bits | 24 / 19 / 19 bits [exact] |
| query thresholds `queryT` | `[1511680092510, 14071287030906, 19875219637532]` | `[1835111359556, 46826330965340, 37212895191455]` [exact] |
| evenly spread worst case of the three openings | | 54,334 B, under the unchanged capacity `payloadBytes` = 55,122 B [exact] |
| step-16 proof, mean over same-input seeds | 64,422 B (64 seeds) | 63,459 B (48 seeds, sd 281) [meas] |
| the same before the search refit | | 63,919 B (48 seeds, sd 340) [meas] |
| step-16 proof of the 16-step check stream | 64,823 B | 63,494 B [meas] |

The seed runs use one fixed step-15 leaf and vary only the step-16 seed, the same recipe for both entries.

**What changed in Lean** (commits `4cf87447` to `5e81f33e`; 17 modules).
- `Lvm6Params17BS`: the mean-charging rows: `queryT`, `mchgBytesList` (`mchgTruncCount_eq`: 42), `mchgHitCap`, the
  node and root rows, `tBits_eq` (query grinds `[24, 19, 19]`).
- `BipartiteMerkle`: `BadHitK` and `prob_badHitK_le` (§5b), `BadHitK` as the fourth disjunct of `BadOff`
  (`prob_badOff_le` keeps its statement, about 2^-153.5 against 2^-139); the uncapped tree combinatorics and
  `rootAmb` (§6).
- `BipartiteBank` (new): the abstract bank step inequalities. `BipartitePotential`: the potential with the bank
  (`bankMchg`, `ratioMchg`, `μMchg`), `muMchg_step` and `final_good_mchg`.
- `Lvm6WhirNumT` / `Lvm6WhirST` / `Lvm6WhirSL`: the ambiguity budget becomes a parameter θ of the adaptive specs
  (`SnapOKθ`, `AReachθ`, `ASpecAt`); at the constant budget the previous texts are recovered by `Iff.rfl`.
- `CombinedEnd` / `CombinedCert`: `certifiedCompactG` closes on the mean-charging ledger. `Subfield32*`: the
  deployed levels take their hypotheses from the θ-family (`hyps_deployed`) at the new thresholds. `BipartiteBridge`
  follows the new `BadOff`.
- Controls, positive and negative: `hitActive_ctl`, `badHitK_ctl`, `mchgHitCap_ctl`, `bankMchg_ctl`,
  `muMchg_bank_ctl`, `ratioMchg_ctl_nil`, `ratioMchg_ctl_twoVersion`, `rootAmb_ctl_canon`,
  `rootAmb_ctl_twoVersion_ctlScheme` (hypothesis-free, `rootAmb = (1, 1)`), `rootAmb_ctl_oneVersion_ctlScheme`,
  `targetedAt_ctl`, `twoVersion_ctl`, `snapOKθ_ctl`, `mchgM_ctl`, `mchgX_ctl`, `queryTMC_ctl`, `mchgBetaAt_ctl`,
  `mchgRiseAt_ctl`, `mchgNodeRowAt_ctl`, `mchgNodeRowAt_retro_ctl` (passes at R = 5204, fails at 5205),
  `mchgBank_conj_ctl`, `mchgRootRowOKMC_ctl`.

**The prover** mirrors the Lean values: `fs6::params` (`PB_POW.query`, the query grinds), `fs6::merkle::WIDTHS`, and a
KAT that reads `queryT`, `mchgBytesList`, `mchgTruncCount_eq` and `tBits_eq` from the Lean files. The step-16
opening-search tables (`fs6/src/search.rs`) are refitted with Mask27's recipe (`tools/search`, `gen.py 284 70000 75.0
0.0`) on the new widths and trial costs; the model gives 63,470 B and 13.5 M nonce candidates (Mask27: 64,443 B,
16.4 M). The verifier accepts any passing nonce. `qblob.s` and `dispatch.s` are unchanged: no module in the import cone of `Q` and of the start-up
guard changed.

**Review.** The statements were written and reviewed before any proof, in rounds: the numeric rows (S1), the
hit-step cap, the uncapped lemmas and `rootAmb` (three rounds), the θ-family of specs, `BadHitK` in `BadOff`, and the
placement in the real modules (S56). Each round had two independent reviewers working from the statement packet
and the code; rounds that asked for changes were repeated. S56 took two rounds, both approve-with-fixes, and the fixes
were applied as given. A script compared the 130 placed statements with the approved text: the one difference is
`muMchg_bank_ctl`, whose approved text was vacuous (its toy log was already bad) and which was restated on a log with a
real hit. A confirm round on the final commit checked the placement.

**Gates.**

| gate | result |
|---|---|
| Lean build of the entry (`RFSubmission`, `RFChallenge`) | rc 0, no `sorry` |
| axioms | `propext`, `Classical.choice`, `Quot.sound` only |
| `qxguard` (start-up guard at this commit) | every conjunct true |
| `cargo test -p fs6`, default and `p17` | rc 0 |
| `prover setup` | ok, cap `v4` |
| `prover kat`, tiers `v2`, `v4p`, `v4` | rc 0 |
| `prover selftest`, three tiers | equal digests |
| 16-step stream, fresh keys | OK; keyed replays byte-identical 16/16; `qxverify` at this commit accepts 16/16 |
| cross-negatives | this stream under Mask27's `qxverify`: step 16 rejected, steps 1-15 accepted; Mask27's stream under this `qxverify`: the same |
| release files | the runner's link of the committed `.s` files reproduces the `build-asm.sh` binary byte for byte |
| prover time against Mask27 | steps 2-15 time ratio against Mask27 1.000 [0.993, 1.008] (2 paired interleaved sessions on six cores, before the refit) and 1.002 [0.9995, 1.004] (1 session, refit build) [meas, host]; step 16 without its nonce search and its leaf proof's open: within 0.5 %. The nonce search depends on the key; these sessions are too few to price it. |

# Children 75/46/29 at query grinds 17/16/16 on Mask27 (December 19, 2026)

This entry is the Mask27 entry (second section below) with one change on steps 1-15: the first two WHIR levels of a
step proof ask one more query each and grind two bits less. Queries go from 74/45/29 to 75/46/29 and the query
grinds from 19/18/16 bits to 17/16/16. Step 16's own shape, its transcript format and the contract are unchanged.

## Children 75/46/29 at grinds 17/16/16

A query grind is a nonce search by the prover; each bit doubles the expected search. One more query at a level buys
back more soundness than two grind bits give, so the ledger rows still hold (`Lvm6Params17.whir_ok`), and they stop
holding with one query fewer or one bit less (`Lvm6Params17.children_min_ctl`, a negative control on the deployed
numbers). The price is a longer step proof for the in-circuit verifier `Q` of the next step to read.

**Sizes [exact].**

| | Mask27 | this entry |
|---|---:|---:|
| step 1-15 proof, raw | 175,096 | 176,496 |
| step 1-15 proof, as Q's child (answer-tape format) | 281,976 | 284,368 |
| oracle queries of a step proof `qS` | 3,340 | 3,371 |
| trace stream Q hashes, bytes | 410,816 | 414,384 |
| shape B rows `B` | 3,021 | 3,047 |
| stream words Q reads | 51,352 | 51,798 |

On this track a step proof always travels in the answer-tape format, so the packed frame (`SmallCapsDense.packedBytes`,
151,200) is not used and is left unchanged. The trace guard `B ≤ 3,072` holds with 25 rows to spare.

**What changed.**
- `Lvm6Params17`, `Lvm6FormatP17`, `Lvm6VSched17`, `Lvm6WhirProg`: the two levels' query counts and grinds, and the
  counts that follow (`qS`, `piLen`, the schedule's byte and query totals). Statements change in numerals only.
- 57 further modules carry numerals derived from those (row count 3,047, the md row 3,046, the stored-`Y` rows, the
  plan and fill tables regenerated by evaluation and tied by `planOf_P17_eq` and `fill_ok`, opening tables, copy
  spans, cost pins). One proof changed without its statement: `Lvm6XBOut.bothChildrenB_sem` (a `change` step hit
  the kernel's recursion limit at 2,329 copy spans and is now two rewrites).
- `Q` verifies the longer child, so it grows by 574 cells in its glue blocks and 58 auxiliary blocks. Its layout,
  inline set, phi-pair tables, the step-16 page tables (`Lvm6NodeBView.comMoves0/1`, Rust `MOVES`) and `qblob.s`
  are regenerated; see NOTES. The number of zero words in a level-zero row of step 16 stays 7.
- Prover: `fs6::params::P17_EVERY` and its KAT pins, `smallcaps.rs` opening groups, the three assembly tiers.

## Release files

Built with Rust 1.99.0 and `build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"` (Ubuntu 24.04,
binutils 2.42).

| file | sha256 |
|---|---|
| `prover/prover-v2.s` | `2a378407a1bea78cec2a75630c4151280ad4b427ea6181efa0bfa45ac79500c9` |
| `prover/prover-v4p.s` | `055fa5fe4a75114e3d98112743eef78a83a903c8dde8b546b86acc402541b21a` |
| `prover/prover-v4.s` | `123ecc2a851d7ac5cb5a059791537cf18563da8fe5afaec71e6b738f20be48de` |
| `prover/dispatch.s` | `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8` (unchanged) |
| `prover/qblob.s` | `b6169558b77b17858ef5e0c537468e149bc8520d477b6229d7a48d0fed62100d` |
| runner link (`gcc -static -O2 -pthread *.s -o prover -lm`) | `d5b189eaac88a7b2100c13750ebbdcc89c03f8cde606ccf81b0d16d93756f60e` |

The Mask27, Z7, V1V and older sections below are inherited documentation; their `.s` tables and size figures are stale.

# Mask27 on the logCap 2^120 entry (December 18, 2026)

This entry is our logCap 2^120 re-certification (2^120 labels, H5 broadcast row maps and the refitted step-16 search,
summarised in the second section below) with one change on steps 1-15: the level-zero Merkle leaf carries only the 27
live half-slots of its 32 lanes. A leaf is 216 bytes instead of 256, and hashing it takes two Keccak permutations
instead of three. Step 16, the transcript of step 16 and the contract are unchanged.

## Mask27: 216-byte level-zero leaves on steps 1-15

The five masked half-slots of a level-zero row are always zero, so the leaf hashes only the 27 live ones. The
verifier re-pads them (`replicate 5 0 ++ leaf27`) before it reads lanes, so the WHIR arithmetic is the same.

**Sizes [exact].**

| | before | Mask27 |
|---|---:|---:|
| step 1-15 proof, raw | 178,056 | 175,096 |
| step 1-15 proof, as Q's child (fallback) | 284,936 | 281,976 |
| packed | 153,824 | 151,200 |
| shape B rows `B` | 3,043 | 3,021 |
| stream lanes Q reads | 51,722 | 51,352 |

**What changed.**
- `Lvm6WhirLanes.lean`: `rowIdx` maps the padded leaf; controls `rowIdx_perm`, `rowIdx_live`, `rowIdx_masked`,
  `laneVal_masked` (negative) and `laneVal_live0` (positive).
- Merkle tags: a 216-byte label is a tag-0 (P17) leaf. `BipartiteMerkle.qTagLen 216 = 0` (controls
  `qTagLen_216`, `qTagLen_208 = 3`, `qTagLen_224 = 3`). In `BipartiteIndex`, `sortTagLen` puts 216 in class 3 (controls
  `sortTagLen_216 = 3`, `sortTagLen_224 = 4`), and the
  XIR programs `tagPs` and `eqTag3IR` test for 216; their semantics theorems are re-proved and the cost pins
  re-derived (`cost_idxIR4T ≤ 2592 + t/5·27487`, still below the `DecOkBC` slope of 8000 per query).
- Shape B for `B = 3021`: `Lvm6Q2Place`, `Lvm6NodeDeploy` (md row 3020), `Lvm6PhBSp` / `Lvm6VTwBSp` / `Lvm6VTwBFast`
  (stored Y rows `[3009, 3021)` and `[7105, 7117)`; `Y_VIRT = 3008` still satisfies `Y_VIRT ≤ B - 1`), `Lvm6XBOut`
  (175,096 B, 51,352 lanes), the `CompactBCert` read cost and size pins, `SmallCapsCosts`.
- Q is re-exported through the shipped pipeline. The layout solver (`QxLay6`) does not reproduce the shipped
  chunk/aux choices, but its alias targets (`srcK`) depend only on the program: on the base tree they equal the
  shipped `srcK` in every block, and Mask27 changes only block 5's. `tools/laysplice.py` (shipped; recipe in NOTES) asserts both
  facts and splices the new block-5 `srcK` into the shipped layout. `qxguard` is true.
- The prover: `MASK27` in p17 builds (`fs6/src/params.rs`, `r3core/src/open6.rs`), the 216-byte keyed leaf dispatch
  (`keccak256/src/lanes.rs`), KAT pins.

## logCap 2^120, H5 and the step-16 search refit

- **Labels at 2^120.** Steps 1-15 use 252-bit tag-0 Merkle labels (`trimBits = 4`). Step 16's MCHG labels are
  31 / 30 / 29 B; `εIBU = 2023·2^-139`, 2048 units = 2^-128; the level-2 query grind is 20 bits. An MCHG root query
  that hits a cap digest is charged in `BadRootCap`. The compact payload bound is 55,122 B and `pzBC` = 66,435 B.
- **H5 (prover only).** `rows_shared_bcast` is on by default on `v4`; proofs are byte-identical.
- **Search refit (prover only).** The step-16 opening-search tables are fitted on the shipped 11,313-byte front, with
  no bar and 75 B per million candidates. The verifier accepts any passing nonce.

# Z7: a seventh zero word on V1V (December 18, 2026)

This entry is our V1V (the section below, commit `329961c2`) with one change: shape B's level-zero leaf row has seven zero words instead of six, so 36 of its 43 words are live and a level-zero row is 284 bytes on the wire instead of 292. That saves 8 B on each distinct level-zero row the final proof opens, about 30 rows or 240 B. The design bound on the compact payload drops by 240 B to 49,758, and the largest legal compact proof (`pzBC`) drops to 61,071 B (it was 61,311). The proof system, the circuit `Q`, the inline set, steps 1–15 and the transcript are V1V's. See the first section of `NOTES.md` for the measurements.

**What changed.**
- `CompactBVerify.lean`: a new constant `zeroWordsB := 7`, and `payloadBytes`, `L0Sub32.omittedBytes`, `wireBytes` and `zeroPadZ` are now written in terms of it (V1V had the literals 49,998, 52, 292 and 48 zero bytes). `consts_zeroWordsB` pins the values (`zeroWordsB = 7`, 60 omitted bytes, 284-byte rows, `payloadBytes = 49758`, `pzBC = 61071`). Two kernel-checked examples control `expandL0Row`: a 284-byte row expands to 344 bytes with 56 zero bytes at offset 8, and a 292-byte row is rejected. `CompactBCert.lean` and `CombinedBudget.lean` only add `zeroWordsB` to their unfold lists.
- `Lvm6NodeBView.lean` and `prover/src/relocated_b.rs`: the stack's page moves (`comMoves0/1`, `MOVES`/`SHARE_CLASS`) for the 36-lane placement (590 and 596 moves), emitted from the same placer output into both files.
- The prover: `PB_L0_ZERO_COUNT = 7` (`fs6/src/sub32_l0.rs`); the keyed leaf absorb and the position batch for seven zero words (`keccak256/src/lanes.rs`); the opening search tables regenerated for 284-byte rows (`fs6/src/search.rs`); the known-answer tests cover Z = 1 to 5 and 7.
- `pcs/src/ntt/gathered.rs`: the shared-coset fast path of the gathered NTT is guarded by a literal range of live-lane counts. V1V's `37..=41` excluded 36, so at Z = 7 the fast path was silently skipped; the range is now `36..=41`. A count outside the range falls back to the general path, which gives the same output more slowly. The guard is a literal: a future Z = 8 (35 live lanes) would fall back again unless the range is widened.

**Release files.** Built with Rust 1.99.0 and `build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"` on Ubuntu 24.04.5 with gcc 13.3.0-6ubuntu2~24.04.2, binutils 2.42 and glibc 2.39. A clean `git archive` of this entry's prover commit rebuilt all five files byte for byte, and the same toolchain rebuilt V1V's five files byte for byte.

| file | sha256 |
|---|---|
| `prover/prover-v2.s` | `5ca09f6661e27b454b5d4ed9dd85f5d70a7d6406296ef64ba1ea3b634b78e613` |
| `prover/prover-v4p.s` | `ec484a6e406fac7fd05f1db1890587e374c7c75e7b46deb88767ac7be6d19ebc` |
| `prover/prover-v4.s` | `d0f2d55f971b87421a19dfa9ed62a8b77acb0eac142fd7efaa9df358c4279c25` |
| `prover/dispatch.s` | `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8` (V1V's file) |
| `prover/qblob.s` | `befc566cf5348020b0a8f3e07320f1fd6886d451b06d77e75d9b93144676294c` (V1V's file) |
| runner link (`gcc -static -O2 -pthread *.s -o prover -lm`) | `8242d6a1bd96d457ce996867aa4b16fc59f26cfdebdc0521652990e7b9215b08` |

V1V's files, for comparison: `prover-v2.s` `c02360c8…`, `prover-v4p.s` `b84dbb3e…`, `prover-v4.s` `a7f5c150…`, link `472ffbf9…`. The `.s` tables further down are inherited documentation and are stale.

**Checks.** The details are in `NOTES.md`. Over 64 same-input seeds, the final proof was 255.7 B smaller on average (−0.43 %). Over 10 interleaved pairs on eight cores, total prover time was 0.985 of V1V's; on six cores of one CCD it was 1.004. Steps 1–15 are unchanged, step 16 without its nonce search is 2–3 % faster, and the remaining difference is the search's luck. `prover kat`, full-stream replays, the badge, certificate and benchmark runs at the season's limits, and cross-version negatives all pass.

Everything below this section is V1V's README, unchanged.

# V1V: certified inlining, a sixth zero word and an A-layer sponge (December 17, 2026)

This entry is mickeyjoes' `9196f8c4-d748-4e7d-9970-457708980d63` (#538, commit `70b7b4b8`) with three changes: certified inlining of the circuit `Q` at the lowering layer (the prover proves against a smaller relation `Q`, shipped as a delta that `prover setup` rebuilds and hash-checks), a sixth zero word in the step-16 leaf rows, and an A-layer for the position stage of shape B's sponge GKR layers. The final proof is about 620 B smaller on the same inputs. See the first section of `NOTES.md` for the design, the measurements and the limitations. Everything below this section is the base's README, unchanged except for the `tools/` row.

# Frobenius-switch proof with three published native kernels

This entry is soispoke's [66e4350b](https://github.com/Layr-Labs/recursion.fast/tree/ae50f4542778e55bd5472b5d229bc6977f338e57/submissions/final) (#526, the six-round Frobenius switch, 59,705 bytes) with three native prover changes from iSanae233's [cca9af7f](https://github.com/Layr-Labs/recursion.fast/tree/d2c62dcd5eeedd2bb2f0bff3966547a387c7bc7c/submissions/final) (#522, the R12 Keccak prover). Both entries descend from soispoke's 94544ea6 (#504), and the six files involved are byte-identical in #504 and #526. The proof, the circuit `Q`, every Lean module, `claim.json`, the transcript, the query counts, the proof-of-work thresholds, the terminal search policy of #526 and the verifier are unchanged. For the same oracle key, every step's output file is byte-for-byte the same as #526's.

## What changed (all by iSanae233 in #522, transplanted unmodified)

The six source files below are #522's blobs exactly. Every other source file is #526's.

| file | #526 blob | this entry (#522's blob) |
|---|---|---|
| `prover/crates/keccak_gkr/src/products_gfni.rs` | `1a222158` | `00525c08` |
| `prover/crates/keccak_gkr/src/prover.rs` | `dd9b1351` | `810361b0` |
| `prover/crates/keccak_gkr/src/skip_gfni.rs` | `4a194a2c` | `b75edf0e` |
| `prover/crates/keccak_gkr/src/skip_ext.rs` | `e45d9c43` | `9fa8dff2` |
| `prover/tools/skip-ext-asm.py` | `d994511d` | `3a7c7d55` |
| `prover/crates/keccak256/src/keccak_avx512.s` | `3da3551a` | `0de6a85e` |

- **Dense products (P).** The dense GKR product pass transposes the eight position planes before the six field evaluations. It stores the 4,800 staged lines by column group, parity and quadrant (50-line quadrants) and undoes the order in the layer's final unpack. Each strip prefetches the strip two positions ahead. (`products_gfni.rs`, and the matching `unpack_for` call in `prover.rs`.)
- **Skip pass (S).** The four-block skip pass prefetches the next slice after packing the current one, and the pair and single cases share one generated extension routine (`skip_gfni.rs`, `skip_ext.rs` and its generator `skip-ext-asm.py`).
- **Keccak (K).** The AVX-512 permutation interleaves the five column parities in rounds 1–22 and folds three of the five theta updates into ternary XORs (`keccak_avx512.s`). The pow scan and the zero-capacity entry point are unchanged.

Left out of #522 on purpose:
- its terminal search thresholds (`fs6/src/search.rs`, `transcript.rs`): #526's search and proof sizes stay;
- its `open.rs` fold allocation and `lanes.rs` `first_nonce` change;
- its release tiers.

Only `prover-v4.s` and `prover-v4p.s` are regenerated. `prover-v2.s`, `dispatch.s` and `qblob.s` are #526's files, byte-identical.

## Reproduction

From this directory, with Rust 1.99.0 (`prover/rust-toolchain.toml`) and Ubuntu 24.04's gcc 13.3, binutils 2.42 and libc 2.39:

```sh
set -eu
work=$(mktemp -d)
bash prover/build-asm.sh --shape p17 --q-asm "$PWD/prover/qblob.s" --variants "v2 v4p v4" "$work"
for t in v2 v4p v4; do cmp "prover/prover-$t.s" "$work/build/prover-$t.s"; done
"$work/build/prover" kat
python3 -I prover/tools/skip-ext-asm.py | cmp - prover/crates/keccak_gkr/src/skip_ext.rs
git show ae50f4542778e55bd5472b5d229bc6977f338e57:submissions/final/prover/crates/keccak256/src/keccak_avx512.s > "$work/parent.s"
python3 -I tools/r12-keccak.py "$work/parent.s" | cmp - prover/crates/keccak256/src/keccak_avx512.s
```

`tools/r12-keccak.py` is iSanae233's generator from #522, unchanged. It turns #526's (= #504's) Keccak assembly into the file shipped here.

The release files. The build was Rust 1.99.0 and `build-asm.sh` as above, in an Ubuntu 24.04.5 container with gcc 13.3.0-6ubuntu2~24.04.2, binutils 2.42 and glibc 2.39. A clean `git archive` of this commit rebuilt them byte for byte.

| file | sha256 |
|---|---|
| `prover/prover-v2.s` | `d45ad2ecea2faccf8de38a85dc2135bc9eef42eadb6f83c7c7b5527db3bd6063` (#526's file) |
| `prover/prover-v4p.s` | `84c9ae6dac99f0f3c09188d43ef569e4795b579817ca3f97822003c73b96bd82` |
| `prover/prover-v4.s` | `61e19974d5f56a8730801f9115c93afd62c3f2ef72324e3c0cbd9a44d9c10930` |
| `prover/dispatch.s` | `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8` (#526's file) |
| `prover/qblob.s` | `5c951470b8c118c4a84f63d770a62e4e936e69d7343734cf2bdd6e3aa2bc39ee` (#526's file) |
| runner link (`gcc -static -O2 -pthread *.s -o prover -lm`) | `5c47ab841e8dc8946892e5de6875ae1e8e219db3e4bf434a9516791f30c337fd` |

The same toolchain rebuilt #526's own commit and reproduced all five of #526's shipped `.s` files byte for byte. That rebuild links to `088c7dc5bdc6d5e2e1fcf8e34497dd9fe4ee7e79f7115f742a0c5b603fbeb24a`. The `.s` sha table further down is #526's inherited documentation, and it was already stale there: #526 ships `prover-v4.s` `fc87cdd6…`.

## Checks done for this entry

The checks ran on a development host: an AMD EPYC 8124P (Zen 4c) with eight pinned physical cores, one prover thread per core, and no other load. This is not the evaluation machine.

- **Sources.** The six files match `git hash-object` of both original commits. `tools/r12-keccak.py` turns #526's Keccak file into the one shipped here. `prover/tools/skip-ext-asm.py` regenerates `skip_ext.rs`.
- **Keccak.** Against #526's `rf_keccak_permute8`, the new routine gives the same results in full, digest and mask modes: 4,096 batches of eight states per mode, run on AVX-512 hardware.
- **Prover self-checks.** `prover kat` and `prover setup` pass, and the v4 tier is kept: its 2^14 GKR self-test digest equals v2's.
- **Unit tests.** The product layout tests pass: `ev544_staging_vs_column_reference`, `at47_dense_sums_matches_strassen` and the `pack17` slot-twist pipeline. So does the skip block test. The modules that need leanVM's `rand` were switched off in a scratch copy, since `rand` is not vendored. #526's one failing `open.rs` fold test fails identically on #526 itself.
- **Matched full streams.** Each 16-step stream at n = 2^17 was replayed with the key after #526's own signed service run on a fresh `rf-oracle`. All 54 replays (A and X) were byte-identical to the service run, with zero mismatches and zero refusals.
- **Timing.** In 20 paired replays (10 fresh seeds, two orders each), this entry's total prover time was 2.26% lower than #526's (seed-resampled 95% interval −2.36% to −2.18%; faster in 20 of 20). Steps 1–15 were 2.53% lower and step 16 1.15% lower. The final `|π|` of those seeds ranged from 59,514 to 59,948 bytes, mean 59,806, and is the same for both binaries.

## Credits

- soispoke (#526 `66e4350b`, and #504 `94544ea6` beneath both parents), plus everyone credited in the parent documentation below.
- iSanae233 (#522 `cca9af7f`, building on their `906d1368`): the three native changes and `tools/r12-keccak.py`.

What this entry adds is the integration: choosing which of #522's changes to carry and checking them on #526. It claims no optimization of its own. Prepared with the help of Claude Code (Claude Opus 5.5). The repository license applies; the licenses and notices in this directory are unchanged.

## Parent documentation (#526)

# EV544 terminal proof with a six-round Frobenius switch

The final proof opens 30, 22 and 17 positions at heights 23, 22 and 21. A distinct opening carries 300, 256 or 240 row bytes, as in soispoke’s `94544ea6`. The front is 11,698 bytes, down from 12,846. With the 50,238-byte opening payload limit the compact proof is at most 61,936 bytes.

The saving is in how two bit-level claims reach the committed stack. The sponge phase and the typed phase each end on a claim about bits of committed words. The parent sent 63 bit-slice values for the first and 16 plane values for the second, then batched them with a 16-coordinate ring map. This entry writes each claim as 64 Frobenius-conjugate linear claims on the stack, merges the two bundles with one challenge and halves the bundle six times. A halving costs one field element and one challenge. Seven field elements replace 79, and seven single draws replace the 16 draws of the map.

`lean/Lvm6FrobK.lean` holds the trace-dual basis of `GF(2^64)`, the bundle and the halving step with its soundness bound. `lean/Lvm6PhBRing.lean` holds the verifier phase and its specification. `lean/Lvm6VTwBFrob.lean` holds the compiled twin. See [NOTES.md](NOTES.md) for the transcript, the counts and the measurements.

## Historical entries

# EV544 terminal proof with 300-byte first-tree openings

The final proof opens 30 positions in the first Merkle tree, 22 in the middle tree and 17 in the last. The heights are 23, 22 and 21. A distinct opening carries 300, 256 or 240 row bytes, respectively. The 12,846-byte front and maximum 50,238-byte opening payload put the compact proof limit at 63,084 bytes.

The first tree hashes a 344-byte logical row. The terminal prover transforms 38 columns and supplies five zero words when constructing each leaf query. One of the 38 columns travels as a four-byte subfield coordinate. The proof length depends on the sampled positions and on the shared prefixes of their paths.

The 43-column commitment and the EV544 child circuit descend from soispoke’s `d16525cd`. The middle tree follows benhuang2025’s `091d78b3` schedule. The compact front comes from `3ca76ba1` and the padded middle and last leaf queries from `cebf0294`. See [NOTES.md](NOTES.md) for the placement and wire accounting.

# A 64.8 KiB final proof limit with 30, 19 and 14 openings

See [the technical note](COMBINERS.md) for the construction, reproducible measurements and dependencies. The remaining sections describe earlier versions.

# half-leaf

## C35 · rate 1/128 at level 0 on 33 transmitted words

This entry is minimalsm's rf-l59 (`db53fd35`) with two published shape-B changes on top:

1. soispoke's C34 (`bb1d9a44`): the result pages leave the two trace-lane tails, the level-0 commitment is
   to the stack read through a bit involution, and ten level-0 lanes hold only zero-input Keccak states. The
   decoder recomputes those ten words and three zero words, so a level-0 row is 264 bytes on the wire. rf-l59's
   circuit has a different page map (340 runs), so its runs were moved with the same map (lane-30/32 tails to
   lane 42, zero lanes up by one).
2. our r7 (`97cca8da`): level 0 at rate 1/128, a `2^24`-row code with Merkle height 24, opens 30 rows instead
   of 35 at the same proof-of-work price per position draw.

Steps 1–15, the circuit blob, `dispatch.s` and `claim.json` are rf-l59's. The final proof has one of eight
sizes, **71,625 to 71,967 bytes** (payload capacity 57,200, front 14,767). `NOTES.md` § C35 has the merge, the
policy fit and the checks.

## rf-l58 · Expected prover time and final size

This uses rf-l57 (fc86e354) and retains C31’s 35/24/17 queries. The new search
accepts longer openings to save an estimated 18.75 million nonce trials against
C31. Final proofs range from **76,400 to 77,283 bytes** with a modeled mean of
76,878 bytes. The 14,751-byte front and the cryptographic thresholds are unchanged.

Run `python3 -I tools/expect58.py` for work, size, variance and failure estimates,
`--fit` to reproduce the tables or `--screen` to price nearby query counts.
The time model in NOTES.md assumes C31 averages 6.86 s. Earlier sections describe
the respective historical entries.

## rf-l57 · 35 openings on 42 transmitted words

Based on soispoke’s C31 (cbaa880e). The first fifteen steps retain P17S. Shape B
uses a 14,751-byte front and up to 62,019 bytes of openings. The thirteen legal
lengths range from **76,001 to 76,770 bytes**. The analytic mean is 76,486 bytes.
See rf-l57’s original NOTES.md and tools/expect57.py for that policy.

## C31 · 35 openings on 42 transmitted words

This entry combines GumbiiDigital’s `6b5a33e6` starting point and the 35-opening schedule of
soispoke’s `7bbd04bc` with the 42-word layout and paired out-of-domain samples in soispoke’s
`d7112bf9`. The first 15 proofs use P17S. The last uses a 14,751-byte front and up to 61,848
bytes of openings, for **76,257 to 76,599 bytes**. `NOTES.md` records the threshold, the eight
lengths and the distinction between the certified prover and the finite native search.

## Earlier entries

> **`w43` (2026-12-12) · 77,310 B.** q35 with result piece 1 of each child moved, 64 words at a time, into 649
> unreferenced 64-word blocks of pieces 2–6 and 12, and piece 12 moved to piece 1's lane. Shape B commits 43 lanes
> instead of 44, so each of the 35 level-0 rows is 8 bytes shorter (344 B). The w43 section of `NOTES.md` has the
> map, the Lean changes and the checks.

> **`q35` (2026-12-12) · 77,590 B.** Our w44 (`479c26b9`) with shape B's level 0 opening 35 rows at a 24-bit
> query grind instead of 36 at 21 bits, the least grind at which 35 openings clear the level's query row. One
> 352-byte row and its path leave the raw proof, the opening payload is re-priced for the costlier draws
> (62,880 B), and the packed front is unchanged. The q35 section of `NOTES.md` has the row, the pricing and the
> checks.

> **`w44` (2026-12-12) · 78,382 B.** minimalsm's l35 (`6878015e`) with result pieces 0 and 7 of each copy
> moved, block by block, into unreferenced blocks of pieces 2, 3, 12 and 14, and both signature prefixes into
> piece 2. Shape B commits 44 lanes instead of 46, so each of the 36 L0 rows is 16 bytes shorter. The prover
> also carries minimalsm's prover-only l36 (`e212043a`, parallel two-block fold grinds) and l37 (`7ab24e9a`,
> sparse WHIR projections on lane pairs), proof bytes unchanged. The w44 section of `NOTES.md` has the audit,
> the Lean changes and the checks.

> **`l35` (2026-12-12) · 78,958 B.** Shape B places both signature pairs in
> unused cells of the committed result words. Each level-zero row now uses
> 46 words throughout encoding, hashing and transmission. Each leaf takes
> three Keccak permutations. The l35 section of `NOTES.md` gives the layout,
> the Lean argument and the verification and timing results.

> **`l34` (2026-12-12) · 78,966 B.** Our l32 with the copy-bit swap from our l33 analysis: shape B places
> the two copies' result and signature words so that L0 lanes 47 and 49 are identically zero and one
> constant recovers both signature halves. L0 wire rows shrink from 376 to 368 bytes and the payload from
> 64,552 to 64,256 bytes. The l34 section of `NOTES.md` has the layout, the Lean changes and the checks.

> **`l32` (2026-12-12) · 79,262 B.** Our l31 final proof now uses the cheaper P17S
> schedule from scaraven's `f13a5965` and the prover kernels from GumbiiDigital's
> `0652feb5` and `976ad1d3`, ported through our l30. See the l32 section of
> `NOTES.md` for the circuit checks and signed proof comparisons.

> **`l31` (2026-12-12) · 79,262 B.** Shape B recovers the two signature columns in every L0 opening
> using the first two result columns of each copy and two shared constants. This saves 560 bytes
> over l29 while keeping its nine claims, 2,173 queries and 14,710-byte packed front. The l31
> section of `NOTES.md` describes the witness construction and verification checks.

> **`l26` (2026-12-12) · 80,318 B.** Our `b1` on `eac0e427`: shape B's sponge phase no longer opens the committed
> middle states with 8 slot rounds, and the link's zero test drops its 14-round shift sumcheck. Both linear claims
> become stack claims in WHIR's batch (36 instead of 39); the verifier evaluates their weights at WHIR's point.
> Geometry, commitments and payload are unchanged; −768 B. See the `l26` section of `NOTES.md`.

> **`l22` (2026-12-12) · 81,086 B.** Shape B omits the zero word at offset 160 of each distinct
> L0 leaf, uses query grind 21 with OOD and batch grinds 20 and 19, and fits all three opening
> batches into 65,112 B. The first section of `NOTES.md` gives the list bounds and calibration.

> **`l21` (2026-12-12) · 81,262 B.** GumbiiDigital's `d531e8a2` (asymmetric WHIR fold ladder `ks = (6, 4, 5)`,
> 81,919 B) with three shape-B changes from our `a0156b77`/`e6dcd83c` line: no accumulator line fold (V checks
> `Φ_Q(a) = y_A` and the own claim directly and computes `y_B = Φ_Q(p_B)`; −641 B), the first sponge input slice
> derived by the verifier (−16 B), and the verifier speed-ups that pay for the third `Φ_Q` evaluation. The WHIR
> geometry and payload are `d531e8a2`'s unchanged. See the l21 section of `NOTES.md`.

> **`l9` (2026-12-11).** `l8` (below) with **C2**, a per-level fold grind in shape B's WHIR ladder. The last level's
> fold grind is 12, which lowers its agreement floor, so it runs at 16 queries and query grind 20; the 16-query idea is
> from `184bbff7`. The ladder, cap and thresholds were re-derived and checked in the Lean. |π_final| **81,270 B**
> (`l8`: 81,873; −603 B). See `NOTES.md` § `l9` and `prover/PATCHES.md` § `l9-proto`, § `l9`.

> **`l8` (2026-12-11).** `l7-hplus` (below) with two published peer byte reductions in the final proof (shape B),
> re-derived and ported onto H+: **228-bit Merkle sibling labels** (the idea and the soundness ledger of
> `62d0a5bc`, weijiekoh; our CompactB bit reader) and **cheaper conditional WHIR draws** (the idea of `081de799`;
> the ladder re-derived for this 3-level shape and checked in the Lean). |π_final| **81,873 B** (`l7-hplus`: 82,921;
> −1,048 B). See `NOTES.md` § `l8` and `prover/PATCHES.md` § `l8`.

> **`l7-hplus` (2026-12-11).** Submission `d1fe85b6-41d7-459e-87b3-300f8c42a5c0` (ArthurOstapenko; built on its
> `c5a8311b-200a-4d60-8b9a-358a3e041196` and, through it, `6fb4cd8e-22d4-4087-b7c0-cc9155c1cc8e`) with one protocol
> change to the final proof (shape B), **H+**: the mini-bus (offline memory checking of the children's cap-digest
> reads: fingerprint and grand-product GKR at depth 13) is replaced by a **one-hot lookup** in the style of Hotwire
> (Dao–Thaler–Wambsgans): one committed pointer word per read row in four one-hot chunks, the index side batched into
> §6.4a's wiring sumcheck, the row side with the characteristic-2 mirror check (Wambsgans) folded in.
> |π_final| **82,921 B** (d1fe85b6: 85,232; −2,311 B), `qS` 2,228 (−30). **Everything else is published code, not
> ours**: d1fe85b6's prover and its speed-ups, steps 1–15 (byte-identical proofs), the 3-level `[5, 5, 5]` rate-jump
> WHIR, the zero-RMFE sponge layers, the deleted `S_flat` relayout, the CompactB wire format and its Lean; and the
> prover speed-up of submission `515e4937` (GumbiiDigital; its commit `9a496dc0`: the AVX-512/VPCLMULQDQ chi quad
> `chi_quad_x86.s`, the direct `tree_prefix`, the NTT twiddles before `ready`, the page trim on a thread), which
> changes no proof byte. **H+ is ours**, from our earlier (unsubmitted) work; its Hotwire core Lean
> (`Lvm6Hw{Eq,Window,Mirror}`) is vendored from leanVM's `hotwire` branch (Apache-2.0). The sections below are as
> d1fe85b6 shipped them: they do not describe its shape-B changes (their newest entry is `b32-prefetch-436`), which
> its submission note does. See `NOTES.md` § `l7-hplus` and `prover/PATCHES.md` § `l7-hplus`.

> **`b32-prefetch-436` (2026-12-07).** Shape B final step with level 0 at **rate 1/32** (|π_final| **125,944 B**,
> `qS` 2,580), the newest prover (`wide-rows`, `rows-prefetch`, `col-skip`, `flat-slabs`, `FINAL_STEP`), on the Lean
> 4.36.0 harness. Lean: `ef638aad`'s rate-1/32 tree plus the harness's 4.36.0 port (`726ed5e..8159205`); prover:
> `560d345b`'s sources with `PB_LEVELS[0]`, `qs`, `pi_len` and the KAT at rate 1/32. Local season-shape run:
> `P_total` 8.234 s, ACCEPT. Sibling points: `560d345b` (rate 1/16, 131,784 B) and `8aae58d2` (`FINAL_STEP = P17S`,
> 247,528 B). See `NOTES.md` § `b32-prefetch-436`.

> **Current state (H7).** Steps 1–15 (and step 16's leaf child) use the shape **P17S**: `Lvm6.P17` is redefined as
> P17S (WHIR heights 20/18/18/15/12, caps 2^[7,6,6,6,6], queries 117/56/28/28/29, OOD grinds 16/16/16/16/13, query
> grinds 14/18/20/12/10, batch grind 17; |π| 247,528 B, qS 4,270, child trace rows 4,020). Step 16 is shape B
> (125,944 B since the rate-1/32 change: its WHIR level 0 is at height 23, rate 1/32, 43 queries at grind 22, list
> bound 141, `qS` 2,580; before it, height 22 at rate 1/16 with 54 queries, 131,784 B). The circuit `Q` is re-exported for P17S children by a rebuilt exporter (text blob Keccak
> `e917082a…937c`, qbin `e0da8583…8529`), the builder's 2^16 glue split is twin-safe, and `build-asm.sh` aligns
> functions to 64 bytes. The sections below describe the P17 base and keep its history; where they give P17's
> numbers or hashes, the values below and in the submission note supersede them.

The SNARK of current leanVM (`leanEthereum/leanVM` at `fdb317982`, its experimental prover), ported to the v6 rules as
faithfully as the contract allows, with a Lean certificate at `ε = 2^-128`, at the season's leaf size `n = 2^17`. It
is #47 (`leanvm-faithful`, `n = 2^18`) re-instantiated at the shape `P17`. Each of the 16 steps is one proof. The
proof commits to the step's 2^17 blocks and proves their Keccak-256 Merkle root; from step 2 on, it also verifies the
previous signed proof inside a fixed circuit `Q`. There is no VM (Route B). `NOTES.md` has the design history, the
numbers and the dead ends.

This is a baseline, not a speed entry. Every leanVM phase that the contract leaves room for runs in its current
leanVM form, with leanVM's Rust code vendored. Where the contract forces a change, or certifiability called for one,
the change and its reason are listed in `NOTES.md`.

## What changed from #47

- **The port to `n = 2^17`.** The shape is `P17`: `logN = 17`, tree rows `κ = 18`, a stacked multilinear in
  `M = 24` variables (`P18`: 25), the WHIR levels at heights 20…16 with the same caps, folds and queries, 18 relayout
  rounds, and the query grinds `[19, 17, 18, 17, 18]`. `|π|` falls from 238,152 to **230,424 B** and `qS` from
  4,349 to **4,106**. The circuit `Q` is re-exported at `P17` (2.83 M entries; 2.87 M at `P18`), and its node blocks
  are re-placed for 2^18-word slots.
- **The generic `Place` record.** The literals of `Q`'s generators (where each node block sits in the stack) are one
  placement record with one decided `Ok`. The generators are generic over `(Place, Shape)`, and each deployed
  generator is proved equal to its `(place17, P17)` instance. The `P18` instance (`place18`) is kept on the
  development branch, outside this root. The prover has the matching table (`r3core::layout::Place`, one per shape).
- **The parametric framework.** Much of the shape-dependent code (the format and schedule, the plan, the extractor's
  descent and copy programs, the node output) is now defined over a `Shape` or over generic heights, with `P17` as
  the deployed instance; the soundness ledger is `Params17`. The port is not fully generic: some modules (the
  certificate's readers, parts of the extractor's induction) state `P17` values as literals, and some module names
  still say `18`. Declarations whose names still said `18` while holding `P17` values were renamed. The prover's shape is a build feature
  (`build-asm.sh --shape p17`), and the embedded circuit carries a shape tag that the build checks.

The claim, the relation, the guard's form, the certificate's chain and the trusted surface are #47's.

## What is proved

- **Relation.** Leaf mode (step 1): `c = leafStmt h 2^17`. Node mode (steps 2–16): `c = nodeStmt c' (leafStmt h 2^17)`.
  The SNARK proves knowledge of `xs` with `|xs| = 2^17` and `dataRoot xs = h`. In node mode it also proves
  `acc vk c' (π', tr', σ')` for the child, and `SigOk vk (traceDigest []) σ_leaf` for the witness-sending right leaf
  that the contract's `Rel` asks for.
- **One shape.** `V` accepts SNARK proofs only for `n = 2^17`. For every other `n ≤ leafCap` (0 and odd sizes
  included) the prover sends the witness (the core library's `WitnessSending`). That is the completeness route, with
  `δ = 0`. The smoke shape (`n = 6`) runs on it.
- **Claim** (`claim.json`): `ε = 2^-128`, `δ = 0`, `qV = 16384`, fuel `2^47 + 8192·t` (the contract's budget is
  `2^48 + 2^16·t`).

## The proof system

1. **Fields**: leanVM's, `K = GF(2^64)` and `E = GF(2^128)`. Each soundness group of size `c/|E|` is ground with
   `g = ⌈log₂(8c/7)⌉` bits, to `≤ 7·2^-131`. leanVM grinds to `2^-125`, which is above the contract's cap.
2. **Transcript**: a hash chain over the contract's signed random oracle. This is forced: the model has only a
   `ByteArray → Digest` oracle, with no permutation and no public hash. Grinds are least-nonce searches. A grind's
   answer is the group's first challenge, and short bind draws keep the grinds off long buffers.
3. **Commitment**: one stacked multilinear `q : {0,1}^24 → K` at rate ¼, with leanVM's largest-first stacking and
   46 lanes per level-0 leaf (43 occupied). The Merkle trees are hashed through the oracle and opened against caps
   (`2^7, 2^6, 2^5, 2^5, 2^5`); leanVM's pruned paths are dropped.
4. **Tree batch**: leanVM's Keccak-f GKR layers, unchanged (12 + 12 layers, RMFE 16-packs, normalized pack rounds),
   over the `2^18` rows of the data Merkle tree (`κ = 18`). Its start and input end are new: a tree-wiring
   sub-protocol connects the rows, a parent row commits its children's raw digests, and the one-byte domain tags
   (`0x48`, `0x44`) are handled in the input end only.
5. **Sponge batch**: a second leanVM Keccak GKR (`κ = 13`) for the hashes the node checks in-circuit: the child's
   trace digest, the WOTS chains of `σ'` and `σ_leaf`, and the statement hashes.
6. **Child verification (Route B)**: the fixed circuit `Q` (2.83 M entries) is the v6 verifier as a season-1 LoopIR
   program (`Q_link ++ Q_sig ++ Q_arith`), proved on season 1's typed backend over `E` (a zerocheck and a wiring
   sumcheck), with a mini-bus for data-addressed reads. `V` evaluates `Φ_Q`, the multilinear extension of `Q`, itself,
   behind season 1's self-fold accumulator: the header carries an evaluation claim `(pt, y)` of `Φ_Q`, and each step
   folds the child's claim with its own. This replaces leanVM's VM and its recursion guest.
7. **Ring switching**: leanVM's Frobenius-map switch. All 53 stacked claims are batched into one (`V` rejects more
   than `J₀ = 1024`; leanVM's bound is 512).
8. **Opening**: leanVM's stacked WHIR with the affine combiner, in the Johnson regime, with an out-of-domain sample per
   commitment. Queries per level are `[110, 45, 28, 21, 18]`. All parameters are frozen constants; the prover derives
   none of them from floating point at run time.
9. **Extractor**: season 1's agreement-set descent, with `FD1`, a quasi-linear one-error Reed–Solomon decoder in the
   contract's machine, at the `P17` heights. The total stays within the fuel `2^47 + 8192·t`.

**Sizes** [exact]: `|π|` = 230,424 B at every step, so the `final` and `every` tracks price the same proof. `V`'s
transcript has 4,106 oracle queries, with 854 nonces. `εFS ≤ 2^-128.09`.

## What is certified

`RecursionFast.Challenge.certified : CertificateR declared submission`, with `declared = Lvm6.declared6` by `rfl` and
`submission = Lvm6.Cert.submission6`. The proof is `Lvm6.Cert.certified6`. Its chain:

- **The shipped `V`.** `submission6` is `submissionOf VSc6 …` with `V := VwithT VSc6`, a byte-level fast parser proved
  equal to the reference one (`VwithT_eq`). `VSc6` reads the start-up constant `guard6 = staticOk6 base6`: if it is
  true, `V` runs the SNARK verifier `VS6` over the deployed circuit instance; otherwise it is `VSoff`, which rejects
  every SNARK proof and accepts only witness-sending ones. `VSc6_eq` (`rfl`) and `submission6_eq` (through
  `VwithT_eq`) identify the shipped term with the proved one.
- **Guard split** (`certified6_guard`). Off (`VSF6_off`): `certified_off`, the witness-sending certificate. On
  (`VSF6_on`): `V`'s SNARK branch equals `VSasm (Φ6 B h) P17`, the composed phase programs, and `certified_on`
  applies. Both cases give `CertificateR declared6`; the certificate does not depend on the guard's value.
  `certified6_tiOf6` holds for every class table `P`, and `certified6_base6` instantiates it at the shipped base.
- **Guard on** (`certified_on`, through `certified_ofD`): the six obligations of `Open6D`.
  - `queries`: at most `qS = 4,106 ≤ qV` queries (`queries_VSasm`, `queriesD`).
  - `refines`: the executable `V` refines the compiled scheme `schemeOf (prog6 Φ6) P17` (`refines6_asm`), with fast
    twins of the hot loops proved equal.
  - `sound`: `KS` at `εFS ≤ 2^-128` (`open6XD_Φ6`, the ledger `Params17.ledger_total`). It chains the phase
    specifications (`phaseSpecs6`: commit and OOD, the tree and sponge batches, the typed phases and mini-bus,
    `ringSpec6`, `openSpec6` on the affine MCA theorem `Lvm6Aff*`) through season 1's Fiat–Shamir compiler
    `KCert ⇒ KState ⇒ KS`. Its extractor obligation is `Xe6`: the per-group bad-event bounds (vacuous here:
    `BL := False`), and, on every accepting history with the good events, `ExtSpec6` returning a witness of `Rel`.
    This uses the node theorem `node6V_Φ6` (the deployed `Q` checks the child) and the reader equalities `child6_eq`,
    `sigLeaf6_eq`.
  - `wBranch`: the extractor decodes witness-sending proofs.
  - `computes`: the extractor program `extX6 DD` computes `EX6D` within `2^47 + 8192·t` (chain scan, `descend6`,
    `FD1`).
  - `size`: `extX6 DD` is within `progCap`.
- **The extractor's domain** (`EX6D`). The contract's `Computes` covers only logs with `|π| ≤ 8·outCap`, entries below
  `2^64` bytes and tapes of at most `2^64` words (`InDomW`). On that domain `EX6D` runs the descent above. Outside
  it, it falls back to season 1's `search`, where no cost is asked. Soundness asks, on every available log, for
  either a witness or the ideal extractor's answer (`ExtEqD`): on the domain `EX6D` equals the ideal extractor, and
  outside it `search` finds a witness.

`#print axioms RecursionFast.Challenge.certified`: `propext`, `Classical.choice`, `Quot.sound`.

## Trusted surface

- The contract at the pin (core `39d3216`), the Lean kernel (replayed by the comparator), and the axioms `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no code-changing attribute
  (`csimp`, `implemented_by`, `extern`): every fast twin is called directly, and is proved equal to its reference
  (`_eq`) or proved to imply the fact the reference gives (`_sound`, `grdB_of_grdBX`, `regsOkB_of_regsOkBH`).
- `V` is the Lean term `submission6.V` in `lean/`, compiled into the badge. The Rust prover is untrusted: a bug in it
  can only produce a rejected proof.
- **Data modules are untrusted.** `Lvm6DataPhi*` (the `Φ_Q` class table `P`), `Lvm6DataLay*` and `Lvm6LayP` (the
  layout of `Q`) and `Lvm6DataHint*` are decoded at start-up. The theorems quantify over the class table
  (`certified6_tiOf6`) and use no fact about the layout or hint data beyond what the guard checks, so wrong data either
  passes the checks, and the certificate covers it, or makes `guard6` false, after which every SNARK proof is
  rejected.
- **What the guard checks at start-up** (`staticOk6`, evaluated once as the global `guard6`; `staticOk6_ok` turns it
  into the named facts `StaticOk6`): the layout of `Q` is valid; the class table cancels against `Q`'s entries built
  from its rows, so `P` evaluates `Φ_Q` (`phiChkG`, `phiChk_ok`); the mini-bus tables are linear; the stream,
  signature and public regions are disjoint, placed and affine; the node's cells (PoW and bit auxiliary blocks,
  constants, public cells, commitment and Keccak register maps, Keccak aliases) are where the node theorem needs
  them; and the assembly facts hold (cell count, stream cells, per-row re-reads). That the guard is true on the
  shipped data is not proved; it is checked by running it (`NOTES.md`, "Result").
- **Not covered by the certificate**: that honest SNARK proofs are accepted (tested by the known-answer tests and the
  development verifier, not proved), and the time taken by `V`, by start-up and by the prover (the harness enforces
  those).
- The development verifiers in `prover/tools/` (`refv`, `r3v`) are test oracles; the certificate does not use them.

## Build and reproduce

**Lean.** The contract's toolchain (Lean v4.34.1, Mathlib v4.34.1 and the pinned libraries); no `lake update`. From a
core checkout at the pin (the submissions repository's `AGENTS.md` §5; `harness/smoke.toml` caps `build_s` at 600 s,
below #47's measured 1,016.6 s):

```sh
harness/org-setup.sh "$PWD"
set -a; eval "$(harness/ci/build-kernels.sh "$HOME/rf-kernels")"; set +a     # comparator + lean4export
python3 -I harness/local-season.py > /tmp/season-local.toml                  # the season's caps (build_s 1,200)
python3 -I harness/evaluate.py cert --entry ../submissions/half-leaf --org "$PWD" --work /tmp/rf-work-cert \
  --out /tmp/rf-cert.json --season /tmp/season-local.toml
```

It builds `lake build +Challenge +Solution`, replays the kernel, then builds and starts the badge.

**Prover.** `prover/` is a Cargo workspace (Rust 1.99.0, `rust-toolchain.toml`; fat LTO, one codegen unit,
`panic = "abort"`; offline, no crates.io dependency). leanVM's crates are vendored under `prover/crates/`, with
`src/` byte-identical to leanVM except the marked seams and the new files listed in `prover/PATCHES.md`
(`keccak_gkr/src/tree.rs`, `pcs/src/open6.rs`, `pcs/src/stack_open/basis/six.rs`); with the seams off they reproduce
leanVM's own proofs. The shape is a build feature: `build-asm.sh --shape p17` builds every tier with the feature
`p17`. `build-asm.sh` emits one `.s` per CPU tier (`prover-v2.s` x86-64-v2, `prover-v4p.s` AVX-512 with PCLMULQDQ,
`prover-v4.s` Zen 4 with GFNI and VPCLMULQDQ), plus the `cpuid` dispatcher `dispatch.s` and `qblob.s`.

`prover/qblob.s` is the circuit `Q` in compact form, embedded so that the binary reads no blob file. To reproduce it,
run `lvm6-prover qpack q6-p17s.blob q6-p17s.qbin` on the text blob (sha256
`410a891c57d140e6237f705057b5e779fc1809bceec66701d8c87b4036b3f425`, Keccak-256
`e917082a3f65feb734971975e5e0d5f80968f7922d0adbc5b7466986f6eb937c`), with a `p17` build of the prover (which builds P17S). The qbin's
sha256 is `e0da8583be625669cc6d38724ec05a63e2c604d73e243d31ec86311f69918529`; its header carries the shape tag 0x53 ('S'),
and `build-asm.sh` refuses a qbin whose tag does not match `--shape`. Then run:

```sh
tools/gcc2404-setup.sh DEBDIR TC                    # the 28 noble .debs named in tools/debs.sha256
GCC=TC/gcc2404.sh prover/build-asm.sh --variants "v2 v4p v4" --shape p17 --q q6-p17s.qbin OUT
```

This writes the five `.s` files to `OUT/build/`. `GCC` names the wrapper `tools/gcc2404.sh`, which runs Ubuntu
24.04's `x86_64-linux-gnu-gcc-13` (13.3.0-6ubuntu2~24.04.1) with binutils 2.42 and libc6-dev 2.39 (the evaluation
machine's) with `--sysroot` and `-B` pointing at a user-level sysroot. `tools/gcc2404-setup.sh` builds that sysroot:
it checks the 28 `.deb`s (fetched with `apt-get download` from noble) against `tools/debs.sha256` and unpacks them
with `dpkg -x`; its header gives the fetch and link commands. The `.s` sha256s:

| file | sha256 |
|---|---|
| `dispatch.s` | `a562a40a2e5017597d210f2c77cd511d5bceb7dc86cd5284f731a69bb41d4bd8` |
| `prover-v2.s` | `00a58c02850f38dbb7e4c35979716c4de89cbfd172d06fef8f67057360b7fa8e` |
| `prover-v4.s` | `c8e25d02a29d7643cc7c44b7124ccc22efdd92fae66e53aa05d089be82d65dd6` |
| `prover-v4p.s` | `c1e751e0ad43d0dd7a02f22e7fbb6eccb1948065d4a563ddde6c3e87de6e7570` |
| `qblob.s` | `a66b1e04e59721d65b5729f8f1c2b0f259d446244622ebe90a7cd1228f98a96c` |

(Updated for `l9`, 2026-12-11, same command, toolchain and sysroot, from a clean `git archive` of the entry at its prover commit: the three tiers change (C2, `LVM6_B_C2` = 1), `dispatch.s` and `qblob.s` do not; link `deaf888f7637f0a5d11d0d120d2ff81bb8d28c530732645032ec790a0218ba32`. Before, for `l8`, 2026-12-11, same command, toolchain and sysroot, from a clean `git archive` of the entry at its prover commit (the later commits change only comment text, with line counts unchanged, and documentation): the three tiers change (228-bit shape-B labels and the cheaper conditional draws, `LVM6_B_LABEL228` = `LVM6_B_DRAWS` = 1), `dispatch.s` and `qblob.s` do not; link `9ead97b667db4256e9146e5a3ccc7903b8508108a70bbd63a8b5be8165945e11`. Before, for `l7-hplus`, 2026-12-11, same command on Ubuntu 24.04's gcc 13.3 / binutils 2.42 / libc6-dev 2.39 sysroot and Rust 1.99.0, from a clean `git archive` of the entry: the three tiers change (H+'s one-hot lookup, `LVM6_B_HOTWIRE` = 1, and 515e4937's prover speed-up, whose chi quad `chi_quad_x86.s` is in `prover-v4.s` only), `dispatch.s` and `qblob.s` do not; link `c794a472662e4ffb2bec424fc2bc1a04d01d6a0f6acbc38f80def46b7e767d9d`. Before, as shipped by `d1fe85b6`, which did not update this table: `prover-v2.s` `52d6379c…5d814b18`, `prover-v4.s` `488a2ce3…1b9f4e2b`, `prover-v4p.s` `98f98474…7d0025`, link `e324b6e4…474ad0aa`. Before, for `b32-prefetch-436`, 2026-12-07, same command on Ubuntu 24.04 / gcc 13.3.0 / binutils 2.42 / Rust 1.99.0, rebuilt twice byte-identically: link `f5cdf89a…62bc19`, the `rows-prefetch` link. Before, for `b-rate16`, 2026-12-05, same toolchain and command: the three tiers change (`FINAL_STEP = B`, `PB_LEVELS[0]` at rate 1/16), link `5dabbb94…c543e6`. Before, for `final-p17s`, 2026-12-05, same toolchain and command: the three tiers change (`fs6::params::FINAL_STEP`), link `e7983e71…e202d9`. Before, for `rows-prefetch`, 2026-12-05, same toolchain and command: `prover-v4.s` changes (the AVX-512 byte-map kernel `table_maps::RowMaps::rows`), `prover-v4p.s` only in one panic line number, `prover-v2.s` not at all; link `f5cdf89a…62bc19`. Before, for `wide-rows`, 2026-12-05, same toolchain and command (this host: Ubuntu 24.04.5, gcc 13.3.0, binutils 2.42, Rust 1.99.0); the three tiers change (the NTT is common code), link `3c79b4ee…d8c05f`. Before, for `col-skip`: only `prover-v4.s` changed, link `72e18beb…e97748`. Before, for `flat-slabs`: link `7826bc9c…340bd9`. Before, for the shape-B rate-1/32 change: link `cfd6a3bc…79ba2`. Before that, for `grind-once`, 2026-12-04: the three tiers rebuilt on Ubuntu 24.04 with gcc 13.3 / binutils 2.42 and Rust 1.99.0 by `build-asm.sh --shape p17 --q <qbin>`; link `b817e29c…3f9385`. Earlier: H6, shape B final step: regenerated from commit `c82cd9a` in the rf-runner container [measured-x86].) The runner's
link, `gcc -static -O2 -pthread *.s -o prover -lm`, with gcc 13.3: `build-asm.sh`'s link of the H7 files was the binary
`1fced6a5…f9a50d` (H7: regenerated in an Ubuntu 24.04 container with the pinned gcc 13.3 / binutils 2.42, after the same container reproduced the previous tiers and link `837e3a5f…` bit-exactly) [measured-x86]. `prover kat` runs the known-answer tests (its
schedule line names `FORMAT6 v2.6 (P17)`), and `prover info` prints the tier and `embedded Q e917082a…937c`.

**Data.** The text blob, the class table and the layout come from one export of the Lean circuit at `P17`
(`q6-p17`; class table `c19b3498…0ce4`), written by a development exporter (a compiled Lean executable over the
definitions of `Q` and its layout). The exporter is a development tool and is not in this root; H7 rebuilt it (it reproduces the P17 export byte for byte and wrote the P17S export `q6-p17s`, class table `4995f1e2…`). The encoder of the
`Lvm6DataPhi*` modules is `tools/phb.py` (`python3 tools/phb.py q6-p17.cls OUTDIR`); on the class table
`c19b3498…0ce4` it reproduces all 19 shipped `Lvm6DataPhi*` modules byte for byte. None of these files is trusted
(see above).

**Run.** `prover setup DIR` runs each tier's self-test and writes `DIR/lvm6-q.bin`, the raw form of `Q`. Each request
loads it and precomputes the witness plan before `ready`. Proofs are deterministic: development builds give
byte-identical proofs at 1, 4 and 8 threads, and the shipped binary gives the development builds' leaf and node proofs
on its v4p tier, and the same node proof on its v2 tier, at 8 threads. The v4 tier was checked under Intel SDE with a
development build and the GKR layers skipped (a full v4 proof under SDE does not fit its time limit on the
development host); the shipped binary's v4 tier passes `kat` under SDE.

## Numbers

All numbers here are measured on the development host, a shared VM; "load" is its 1-minute load average, mostly other
projects' jobs. Local season-shape run: not measured locally (host contention); CI measures it. The certificate rows
are from `evaluate.py cert` at core `39d3216` (run `c1`) and from its kernel and gate commands run on their own: `c1`
used a local season file in which `kernel_s` (600 → 1,200 s) and `gate_s` (120 → 240 s) are scaled by the measured
host/eval single-thread ratio (about 2×), every other cap being the season's, and it was stopped by the host's memory
guard during its kernel stage, after its build had completed. Figures marked [estimate] are not measured at
evaluation: `V` is scaled by #47's evaluation/host ratio at `P18` (41.7 ms in CI against 73 ms on this host, ×0.57),
the kernel and the gate by the host/eval ratio 2.0–2.6.

| | value | cap |
|---|---|---|
| verdict | not measured locally (host contention); CI measures it | |
| `P_total` (median of 3 passes) | not measured locally (host contention); CI measures it | |
| `S` (`final`) = `P_total · |π_16|` | not measured locally (host contention); CI measures it | |
| `S_every` = `P_total · max |π_i|` | not measured locally (host contention); CI measures it | |
| step, median | not measured locally (host contention); CI measures it (one node step alone: 5.49 s wall, 8 CPUs, R2; ≈ 2.6 s at evaluation [estimate]) | `step_s` 20 s |
| `V` per check, median / max | 85.6 / 207.8 ms on the host: the first check after the warm-up in 24 fresh badge `verify --serve` processes (12 node, 12 leaf, paired in random order; node 82.8, leaf 90.6 ms; load 15–17); ≈ 49 ms at evaluation [estimate]. In the season run: not measured locally (host contention); CI measures it | `v_cap_ms` 64 |
| badge start-up | not measured locally (host contention); CI measures it (the start-up guard alone: 6.08 s CPU median, 11 processes) | `badge_start_s` 16 s |
| prover peak RSS | not measured locally (host contention); CI measures it (one node step alone: 2.15 GiB, R2) | 8 GiB |
| `|π|`, every step | 230,424 B | `pi_cap` 1 MiB (the final output's too) |
| certificate `build_s` | ≈ 1,090 s (run `c1`'s fresh build, from its log mtimes; not the harness's `build_s`; load 17–24) | 1,200 s |
| certificate `kernel_s` | 675.9 s (the comparator run on its own, accepted, load 7.8 → 8.9); ≈ 260–340 s at evaluation [estimate] | 600 s (1,200 s in the local run) |
| certificate `gate_s` | 150.0–163.9 s (the sandboxed gate on its own on `c1`'s built tree, 2 runs, PASS, load 15.9–16.6); ≈ 58–82 s at evaluation [estimate] | 120 s (240 s in the local run) |
| `badge_s` | not measured locally (host contention); CI measures it | 180 s |

The development host is a VM without GFNI and VPCLMULQDQ, whose cpuid also hides PCLMULQDQ (which it does execute:
the setup's self-test enables the v4p tier), so its timings are indicative only; the evaluation's numbers are the
ones that count.

## Layout

| Path | What |
|---|---|
| `claim.json` | the declared numbers |
| `lean/` | `Solution`'s import closure: #47's tree (season 1's certified leanVM port, #11 through #35; the 16-pack Keccak modules from #34, the `KS` reduction at `E` from #26; the v6 modules `Lvm6*`), ported to `P17`, with the data modules `Lvm6Data*` of the `P17` export |
| `prover/*.s` | `dispatch.s`, the three tiers and `qblob.s` (the embedded `Q`), built with `--shape p17` |
| `prover/` (other files) | the Rust workspace the `.s` files come from: leanVM's crates (`PATCHES.md` lists every edit), the v6 crates (`fs6`, `r3core`, `r3sponge`, `r3typed`, `r3mb`), the binary, `build-asm.sh` and its tools |
| `tools/` | development scripts, ignored by the evaluation: `phb.py` (the `Lvm6DataPhi*` encoder), `inlpack.py` (the v4c inline set's encoder: `Lvm6DataInl*` modules, the codec `Lvm6InlData.inlOfHex` decodes; our own, from `rf-exporter` `e72b6b8f`, unchanged) and the Ubuntu 24.04 toolchain recipe (`gcc2404-setup.sh`, `gcc2404.sh`, `debs.sha256`) |
| `LICENSE-*` | leanVM (MIT / Apache-2.0); ArkLib and CompPoly (Apache-2.0; the affine MCA port); longfellow-zk (Apache-2.0; `LvmJB*`) |
