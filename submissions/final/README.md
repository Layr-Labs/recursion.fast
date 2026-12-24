# One opening fewer per tree on the nibble-label final proof (29/20/15 openings)

This entry is kaiwei-0's `00f22fb7-e65d-4e3f-aabd-9be370c5341e` (soispoke's `16577910-4cf1-4383-9368-378972d48d0a`
with six earlier prover files restored) with the last step's three WHIR trees opened at 29, 20 and 15 positions
instead of 30, 21 and 16. The lost query soundness is bought back with stronger query grinds (effective
26.75 / 28.46 / 24.44 bits, where the parent had 23.26 / 23.49 / 17.54), re-derived from the slack ledger's query
row and certified in Lean with the same error claim (`claim.json` unchanged). Steps 1 to 15 are untouched; only the
final proof gets smaller and its nonce search longer. The point is meant for the `final-proof-size` frontier's empty
stretch between about 50 KB and 57 KB.

* **Ledger** (`lean/Lvm6Params17BS.lean`): `queries = [29, 20, 15]`, `queryT = [163594489992, 49831892873,
  808742452513]` (the largest thresholds that pass the query row `2048·T·[(A−1)^w·2^128 + (w+s)·ℓ'·n^w] ≤
  2023·2^64·n^w` at `A_end`), the mean-charging node rows and their controls re-pinned. The shipped label widths
  still pass every node row at the new counts. `tools/ledger/ledger.py` is an exact Python port of both rows: it first
  reproduces the parent's thresholds and pins, then prints this entry's.
* **Format** (`Lvm6FormatP17B`, `CompactBVerify`, `CompactBCert`, `Lvm6XBFront`, `Lvm6UnionBExt`, `ShortFrontBDef`):
  `qS` 1,897 → 1,825, raw `|π|` 79,688 → 76,688, `nChB` 326 → 324, the payload regions and frames moved. Trees 1 and 2
  need one draw fewer (4 and 3 draws of five positions).
* **Wider level-0/1 query nonces**: at 27 and 29 bits of grind the 30-bit nonce fields would overflow in about 5 % of
  proofs, so both are 34 bits; the short front grows by one byte to 9,636 B (payload bound 54,161, `CompactB` cap
  unchanged at 63,797).
* **Proofs**: the fast twins, the deployed ladder, the bridge, the op lists and the `raise`/`hX` controls take the new
  counts, draws and thresholds.
* **Search** (`prover/crates/fs6/src/search.rs`): regenerated with `tools/search/gen.py 188 56700 40 2000` and caps
  1 / 1 / 8 at front 9,636. On its model: mean 56,116 B, 99th percentile 56,686 B, largest 57,179 B, a mean of 506
  million nonce candidates.

Measured (v2 tier, 13 final-shape proofs from `full6 … node,pureb`): mean 56,227 B, sd 314 B, range 55,714 to
56,749 B. `prover kat` passes; the prover's native relation checks pass on the final step. The organisers' certificate job passes on the complete entry (status ok; kernel replay as long as the base's on the same host). Expected runner time is
about 7.3 to 9 s (the parent's 5.25 s plus 2.1 to 3.8 s of extra grinding at 4.2 to 7.6 ms per million candidates).

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"`.

| file | sha256 |
| --- | --- |
| `prover-v2.s` | `af28ba4a6ed5b7b313af…` |
| `prover-v4p.s` | `7d9514fd1ee44f92495f…` |
| `prover-v4.s` | `5b0879d5954eac384454…` |
| `dispatch.s` | `a562a40a2e5017597d21…` (unchanged) |
| `qblob.s` | `cf876201b489608b9f80…` (unchanged) |

[NOTES.md](NOTES.md) has the derivation and the measurements. The README of `00f22fb7` follows.

> **About this package.** This is soispoke's `16577910-4cf1-4383-9368-378972d48d0a` without the four prover items that the first section below describes:
> six prover source files are those of `2e58f4c4-d3e9-46d6-b682-5e1cdd26b27f` again and the three tier files are rebuilt from them. Every proof byte,
> the Lean tree and `claim.json` are unchanged. The first section of `NOTES.md` gives the measurements. The text below is the README of `16577910`, unchanged.

# Tier-generic prover items from mickeyjoes' bade2adf on the nibble-label final proof

This entry is the nibble-label entry of the next section (carni-ships' `e3d472eb-c3d7-4448-b97f-728dfd3f4b57` with
scaraven's mean charging and label widths in four-bit steps) with four prover changes taken from mickeyjoes'
accepted, prover-only `bade2adf-6a6a-448c-a098-7b2e7d89f464`. No proof byte changes: the Lean tree, `claim.json`,
`qblob.s`, `dispatch.s`, the search tables and the wire format are the parent's.

* **Cross-thread magazine depot** (`prover/src/mem.rs`, `bade2adf`'s file; ours was equal to its base). Buffers of
  2 to 256 KiB that a pool worker allocates and another thread frees are parked in a per-bucket depot and reused,
  instead of going back through glibc's single arena. `LVM6_MAG_DEPOT=0` turns it off.
* **Worker partials reduced without an identity accumulator** (`crates/parallel/src/lib.rs`): `map_reduce` and its
  stateful variants combine the workers' partials with `reduce` and use `init()` only when no worker ran.
* **Pool-zeroed `z` tables** (`crates/r3typed/src/witness.rs`: `zeroed_z_par`, `ensure_zeroed_z`).
* **Step 16** (`prover/src/prove_b.rs`, `prove6.rs`, `stream.rs`): the leaf proof of `L_16` takes the single-stack
  path of steps 1 to 15; while its trace is signed, the idle pool zeroes the two copies' stacks and their `z` tables;
  the shape-B stack is zeroed on the pool. The third thread that zeroed two `z` tables and the shape-B stack alone is
  gone. `LVM6_R23_STEP16=0` restores the parent's path.

Not taken from `bade2adf`: its GKR cycle fusion (compiled only for the `v4` tier, which our test host cannot run),
the items this tree already had through `e1e7a354` and `52a65c4b` (stack-opening splits, `write_trace`,
`prove_tree_raw`), and its dev-only serial-copies mode.

Evidence: one service run with this prover and eight keyed replays alternating the parent's prover, this prover and
this prover with both toggles off; all 16 steps of all nine streams are byte-identical. On our Xeon (`v4p`) the
timing difference is inside the host's noise (sum of steps 1 to 15: 19.22 ± 0.23 s parent, 19.03 ± 0.70 s this
entry; step 16: 2.76 ± 0.16 s and 2.73 ± 0.09 s, three replays each). `bade2adf` measured its items on an EPYC 9V74:
the final shape-B node 970 ms against 1,057 ms (one of its items, worth 27 ms, is already in our tree) and middle
nodes −6.4 ms a step (including its `v4`-only item).

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"`, one source tree. The parent's
`.p2align 5` loop headers were replayed where the normalised function body is unchanged (131 of 240 on `v4p`, 117 of
240 on `v4`); the other functions now inline the depot's allocation path and the new reduce.

| file | sha256 |
| --- | --- |
| `prover-v2.s` | `6783a5d60767e02829f5…` |
| `prover-v4p.s` | `16a6fd4fe96bbb97800a…` |
| `prover-v4.s` | `31ea21b94c7ac544a230…` |
| `dispatch.s` | `a562a40a2e5017597d21…` (unchanged) |
| `qblob.s` | `cf876201b489608b9f80…` (unchanged) |

[NOTES.md](NOTES.md) has the measurements.

# Nibble-granular Merkle labels on the leading final proof

This entry is carni-ships' `e3d472eb-c3d7-4448-b97f-728dfd3f4b57` (kaiwei-0's `2e58f4c4-d3e9-46d6-b682-5e1cdd26b27f`
with `.p2align 5` on 240 loop headers) with two changes to the final proof: scaraven's mean charging of truncated
Merkle labels (`df21dfd4-14c9-4309-a7db-eddf79e6b550`, as described in the next section), and label widths counted in
multiples of four bits instead of whole bytes. Steps 1 to 15, the circuit, `claim.json`, `qblob.s` and `dispatch.s`
are the parent's (with a fixed key, the step-1 and step-2 files are byte-identical to those of the
mean-charging entry below).

* **Label widths in bits.** A sibling label of width `t` keeps the first 192 bits of the digest and the top `t − 192`
  bits of its fourth little-endian word; the low `256 − t` bits are cleared (`trimMchg t`). The schedule
  (`Lvm6Params17BS.mchgBitsList`) keeps 248 bits near the roots and then steps down by four bits instead of eight:

  | tree | height | 248 | 244 | 240 | 236 | 232 | 228 | 224 |
  |---|---:|---:|---:|---:|---:|---:|---:|---:|
  | 0 | 23 | 6 | 1 | 3 | 4 | 4 | 4 | 1 |
  | 1 | 22 | 7 | 1 | 3 | 4 | 4 | 3 | – |
  | 2 | 22 | 8 | 2 | 3 | 4 | 4 | 1 | – |

  (depths at each width; the byte schedule was 31/30/29 B at 7/7/9, 8/7/7 and 11/5/6 depths.) Every node row of the
  mean-charging ledger is re-checked by the kernel at these widths (`mchgOKMC_ok`), with the hit cap
  `mchgHitCap t = ⌈3·2^240/2^(t+1)⌉ + 185` (187 at 240 bits, 209 at 236, 569 at 232, 6,329 at 228, 98,489 at 224)
  and the same `2^-128` per-query budget. The query, fold, OOD and batch thresholds are unchanged.
* **Wire format.** The opening payload is one LSB-first bit stream. Leaf rows start on a byte, as before; labels follow
  at bit granularity, so a label can start on a nibble; each tree's batch is zero-padded to a byte. A node query's tag
  byte carries its own width code `(256 − t)/4`, so each band of the tree stays domain-separated.
* **Search tables** regenerated with the tree's own generator on the bit-granular size model:
  `tools/search/gen.py 188 58000 60 1000` (caps 1/32/256): mean 57,829 bytes at 26.1 million candidates on its model,
  P(≤ 58,000) 0.88, largest 58,874 (the byte-label tables: 58,129 at 25.8 million).

Lean: against the leader, 22 modules changed and 3 are new (`BipartiteBank`, `BipartiteHitCap`,
`BipartitePotentialCtl`); 17 + 3 of them are the mean charging of the next section. The width becomes a bit count in
`BipartiteMerkle` (`trimMchg`, its fibre `≤ 2^(256−t)`, the width code), `Lvm6Params17BS` (schedule and rows),
`BipartitePotential(Ctl)` and `BipartiteHitCap`, the extractor's index and reader (`BipartiteIndex`: word-3 mask
`2^64−1 ≪ 4c` in a 7-instruction program; `BipartiteRead`), the verifier's codec (`CompactBCodec.Reader.digestBits`,
masked node queries) and three size pins of `CompactBCert` (`CompactBVerify` changes only in a docstring). Rust:
`fs6/src/{merkle,oracle,kat,search}.rs` and `keccak256/src/{lanes,lib}.rs` (label bit writer, bit masks in the scalar
and AVX-512 pair hashing, contract tests), `tools/search/dist.rs` (bit widths). The three tiers were built together from
one source tree with `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"`; the parent's
loop alignments were replayed into functions whose normalised bodies are identical (239 of 240 on v4p, 237 of 240 on
v4; the rest sit in one function the label writer changed).

| file | sha256 |
| --- | --- |
| `prover-v2.s` | `f470f801a6411c35adbc…` |
| `prover-v4p.s` | `791e23dcce3a2bdbd039…` |
| `prover-v4.s` | `5cf4bd7e659a816dee3c…` |
| `dispatch.s` | `a562a40a2e5017597d21…` (unchanged) |
| `qblob.s` | `cf876201b489608b9f80…` (unchanged) |

[NOTES.md](NOTES.md) has the checks and measurements.

# Mean charging on the leading final proof

This entry is carni-ships' `e3d472eb-c3d7-4448-b97f-728dfd3f4b57` (kaiwei-0's `2e58f4c4-d3e9-46d6-b682-5e1cdd26b27f`
with `.p2align 5` on 240 loop headers) with one change to the final proof: scaraven's mean charging of truncated
Merkle labels (`df21dfd4-14c9-4309-a7db-eddf79e6b550`), in the form our `52a65c4b-04dc-4c94-988a-2a9b85522d5e` line
re-derived for this exact geometry (heights 23/22/22, 30/21/16 openings, rates 2^-7, 2^-10, 2^-14). Steps 1 to 15,
the circuit, `claim.json`, `qblob.s` and `dispatch.s` are the parent's.

* **Mean charging.** The query rows are charged at `A_end` with multiplier 1 and the hits of truncated depths are paid
  by a bank (`BipartiteBank`, `BipartiteHitCap`, `BipartitePotential`). The query thresholds rise to
  `[1835111359556, 1567002504826, 96920246394096]`: 10.05, 11.77 and 0.19 million nonce candidates a passing draw
  where the parent needs 12.20, 13.63 and 0.22. The label schedule narrows to 7/7/9, 8/7/7 and 11/5/6 depths at
  31/30/29 bytes. Unsearched, the three openings average 20,921 / 15,844 / 12,077 bytes (the parent's 21,331 /
  16,135 / 12,269).
* **Search tables** regenerated with the tree's own generator: `tools/search/gen.py 188 58000 60 1000` with caps
  1/32/256 at front 9,635 (model: mean 58,129 bytes at 25.8 million candidates; the parent's tables give 59,109 at
  27.2 million on the same model).

Lean: 20 modules (3 new: `BipartiteBank`, `BipartiteHitCap`, `BipartitePotentialCtl`); 18 are taken unchanged from our
mean-charging port onto `52a65c4b`'s geometry, and `BipartiteMerkle` and `Lvm6XBFill` are three-way merges whose
change against the parent equals that port's change against `52a65c4b` line for line. Rust: `fs6/src/{merkle,params,kat,search}.rs` (label widths, the
three query thresholds, test literals, tables). The three tiers were built together from one source tree with
`prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"`, and the parent's 240 loop
alignments were replayed on v4p and v4 into functions whose normalised bodies are identical (240 of 240 each; the
replay reproduces the parent's own tiers byte for byte from `2e58f4c4`'s).

| file | sha256 |
| --- | --- |
| `prover-v2.s` | `b6eff3cedd619931ecc6…` |
| `prover-v4p.s` | `9980183e0faf5beaf9c9…` |
| `prover-v4.s` | `d0a074037d570cab7c2f…` |
| `dispatch.s` | `a562a40a2e5017597d21…` (unchanged) |
| `qblob.s` | `cf876201b489608b9f8061…` (unchanged) |

[NOTES.md](NOTES.md) has the checks and measurements.

# Quadratic position rounds, a second fill worker and faster verifier folds on the rate-2^-14 third tree

This entry is soispoke's `52a65c4b-04dc-4c94-988a-2a9b85522d5e` (188-byte first-tree rows, 21 second-tree openings,
the third tree at rate `2^-14`, `logCap = 2^120`; its sections follow this one) with one change to the final proof's
wire format, two prover changes that leave every byte as it was, and two faster verifier evaluators.

* **The final sponge's 20 cubic position rounds become quadratic (−320 bytes on the wire).** Layers 2, 3 and 4 of the
  four-checkpoint sponge (2 + 3 + 4, 5 + 4 and 2 rounds) use the homogeneous, square-root form of the
  equality-weighted zerocheck and product-tree riders that soispoke's `91c692a6-0699-40bf-9d5f-538f6ec86fed` introduced
  for the six-checkpoint layers (`WeightedFamily`, `WeightedRoot`, `WeightedStartingSum`, `WeightedBoundary`, and
  `WeightedSix` for the compiled twins). Each of these rounds sends two coefficients instead of three: 20 × 16 bytes
  fewer. The raw proof is 79,688 bytes where it was 80,008, the short front 9,635 where it was 9,955, and the
  extractor reads 20 fewer transcript entries before the openings. The four-checkpoint layers already end on A-layer
  pivots, so their tails are unchanged; `lastLayerSpec` gains the premise `z.length = 6` that the warped tree carry
  needs, discharged from `thirdLayerSpec`.
* **A second fill worker during the first commitment of every step** (from kaiwei-0's
  `82ec3c7a-3939-454e-9742-4c08eaccf821`, resubmitted as `f5c5a4ca-7be8-42f7-8484-0f7d00152d24`): six lines in
  `prover/prover/src/prove6.rs`. Byte-identical output.
* **Idle cores of the final proof's batch stage and last fold rounds.** `pcs/src/stack_open/basis.rs` splits a lane's
  projection into ranges of at least four blocks until there are two tasks a thread; `basis/six.rs` builds the lane
  terms' packed tables, the rings' fold tables, the point loop and the `a` matrix rows on the thread pool. Byte-identical
  output (eight alternating keyed replays gave the same step-16 proof).
* **Verifier: the coefficient fold reads a flat table.** `Lvm6VPhi2L.mapLo2L` folded nested boxed groups
  (`Array (FE2 × Array ℕ)`, three dependent loads a group). The groups now sit in one flat word array
  (`UnitRanges.cwords`/`cends`), packed by `packUnitRanges` and checked once at start-up by a new conjunct of
  `validUnitRanges` (the decoded flat groups must equal the reference groups); `mapLo2L_eq` is re-proved for the flat
  evaluator. Monomial coefficients take a shift path (`applyLowCoeffP`, proved equal to `applyLowCoeff`), and
  `CombinedWire.regionWith` uses static piece arrays (`regionWithS`, with `regionWithS_eq`). The trusted statement
  and `claim.json` are unchanged.

The opening search is refitted for the shorter front: `tools/search/gen.py 188 59200 65.0 20000.0` (caps 3/6/256
passing draws; `dp.py` front 9,635), mean 58,952 bytes on its model at 34 million candidates, largest 59,336.

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4" WORK`. The three tiers were
built together from one source tree. `qblob.s`, `dispatch.s` and `claim.json` are unchanged.

| file | sha256 |
| --- | --- |
| `prover-v2.s` | `2b4a3679acc28d4ea75e…` |
| `prover-v4p.s` | `f5ccd3752519b3238255…` |
| `prover-v4.s` | `11f167ee882528aa64e6…` |
| `dispatch.s` | `a562a40a2e5017597d21…` (unchanged) |
| `qblob.s` | `f66ef344f4786acb3b65…` (unchanged) |

[NOTES.md](NOTES.md) has the measurements and checks.

# The third tree at rate 2^-14 with 16 openings

This entry is the C330 entry below (188-byte first-tree rows, 21 second-tree openings, `logCap = 2^120`) with one
change to the final proof's last WHIR level.

* **The third tree's domain doubles and it opens 16 positions instead of 17.** Level 2 (8 message variables after its
  fold) now encodes at rate `2^-14` instead of `2^-13`: `2^22` positions, a height-22 tree. An opening carries about
  6.9 bits there instead of 6.4, so 16 openings clear the level's query row with an 18-bit threshold where 17 needed
  20 bits, and a passing draw costs 0.22 million nonce candidates instead of 0.60 million. One 240-byte row and its
  path leave each draw; the 16 remaining paths are one label longer. The third tree's opening averages 12,269 bytes
  where it was 12,462. Its commitment takes about 0.09 s more on the Xeon tier (0.17 s instead of 0.09 s); its
  cheaper draws give most of that back in search.
* **The ladder is re-solved at the new level.** Level 2's agreement end is 35,000 (fold witnesses
  `(55, 45589, 34977 … 34980)`, need 3,200 at the 12-bit fold grind, list 1,052). Level 1's query row reads that
  list, so its threshold drops from 1,354,345,120,736 to 1,353,498,263,274. `ΔA = [4780, 922, 279]` (the third tree's
  labels are 17 × 31 B and 5 × 30 B), `A_eff = [750333, 134036, 35279]`, query thresholds
  `[1511680092510, 1353498263274, 85357441168154]` (24, 24 and 18 bits). The kernel re-checks every row and its
  control at the new numbers.
* **Format.** The raw proof is 80,008 bytes where it was 80,424, `qS = 1,897` (16 openings of 23 queries, and one
  more continuation draw: 16 positions at 5 a draw take 4 draws). The third tree's tail recovery skips one more
  transcript entry for that draw.

The opening search is refitted: `tools/search/gen.py 188 59200 60.0 4000.0` (caps 3/6/256 passing draws), 59,078
bytes on average on its model at 51 million candidates. Four release streams on this host gave 59,101, 59,129,
59,036 and 59,191 bytes, and a keyed replay 59,067; [NOTES.md](NOTES.md) has the pairs against the leader, the
verifier times and the checks.

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4" WORK`. The three tiers were
built together from one source tree. `qblob.s` and `claim.json` are unchanged.

# 188-byte first-tree rows and 21 second-tree openings at logCap 2^120

This entry is the `logCap = 2^120` port of soispoke's `f72db994-bddd-4d3b-899f-15ffb12fa67a` (four Keccak
checkpoints in the final proof, re-certified with scaraven's label theory from
`cbda399b-0f68-460f-89f2-15cce1ba08cd`, described in the next section) with two changes to the final proof.

* **The terminal's relation circuit is inlined, and the first commitment has 24 live columns.** The terminal node
  checks two copies of the recursion circuit. Here the copy it commits to is the circuit with 147,705 of its words
  defined inline by a fixed plan (the relation circuit, 3,161,923 entries where the base circuit has 3,542,356), and
  the freed stack pages are re-placed so that two more 64-bit columns of the first commitment are empty. A distinct
  first-tree opening is 188 bytes on the wire where it was 204. The verifier's class table and its start-up guard
  cover both circuits; the 2^120 label patch is applied to both by the same rule as before (16 strided runs).
* **Tree 1 opens 21 positions instead of 22, with wider labels near its leaves.** At 21 openings the second tree's
  query row needs a stricter proof-of-work threshold, which costs least if its labels collide less: its label
  layout goes from 14/4/4 depths at 31/30/29 bytes to 16/5/1, and tree 2's from 15/5/1 to 16/5/0 (tree 0 keeps
  15/5/3). The agreement overheads become `ΔA = [4780, 922, 279]`, and the query thresholds
  `[1511680092510, 1354345120736, 30704676609927]`: 12.20, 13.62 and 0.60 million candidates for each passing
  draw of the three trees, where the parent's were 12.20, 1.31 and 0.93. All of the label theory's rows are
  re-checked by the kernel at the new numbers. One opening fewer removes a 256-byte row and its path from the
  second tree; the wider labels cost about a hundred bytes back.

The opening search is refitted for the new trees: `tools/search/gen.py 188 59200 8.0 1000.0` (caps 3/16/128 passing
draws), 59,078 bytes on average on its model at 96 million candidates. The prover's ordinary steps and the terminal
also carry kernel changes from this line's earlier work, and the verifier the evaluator modules of
ArthurOstapenko's `3cdd883e-3ad6-461d-96d1-015cbdf6e9d1`; [NOTES.md](NOTES.md) lists them with the measurements and
checks.

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4" WORK`. The three tiers were
built together from one source tree; `qblob.s` carries the base circuit and the relation circuit as a delta.
`claim.json` is unchanged.

## Four Keccak checkpoints at logCap 2^120

This is soispoke's `f72db994-bddd-4d3b-899f-15ffb12fa67a` (four Keccak checkpoints in the final proof) re-certified
for the contract's raised query cap, `logCap = 2^120`. The parent was certified at `2^96` and no longer builds against
the current contract. The proof system, the recursion circuit's structure, steps 1 to 15 and the terminal schedule are
the parent's. Three things change.

* **Merkle labels sized for `2^120`.** The final proof's height-graded MCHG labels are 31, 30 and 29 bytes (collision
  caps 1, 10 and 365) where the parent sent 28, 26, 25 and 24. The interactive slack is `εIBU = 2023·2^-139`: with 24
  units of per-query full-digest charge and one unit for `BadOff` the budget is exactly `2^-128`. The fold, query and
  batch thresholds are re-solved; the level-1 query grind is 21 bits and the level-2 grind 20. The tag-0 labels of
  steps 1 to 15 keep 252 bits instead of 228, so the recursion circuit's 2,146 label projections keep bits 4 to 63 of
  the child label's fourth word. This theory and its Lean proofs are scaraven's (`cbda399b-0f68-460f-89f2-15cce1ba08cd`,
  the 2^120 port of their V1V/Z7 line); 42 of its modules apply to this tree unchanged, and the upstream baseline port
  (`87c9dacb`) supplies the per-query target counting it builds on.
* **The circuit change is applied as a patch.** Instead of re-exporting `Q`, the label change is applied to the
  parent's circuit by one mechanical rule: each projection's `BOUT` field goes from `fld 28 36 28` to `fld 4 60 4`, and
  each of the 2,146 projection rows gains the 24 terms `2^b · w[yb + b]`, `b = 4 … 27`. Applied to scaraven's
  pre-port circuit, the same rule reproduces their re-exported circuit byte for byte. The class table gets the same
  51,504 terms as five strided runs (`Lvm6VPhiP6.trimStr6`, the table's existing `SRunF` kind: slot bit 1, word stride
  64, one template per bit), not as single entries: entry by entry they cost the verifier about 20 ms on the local
  badge, as strided runs under 1 ms. The start-up guard checks the whole table against `Q` as before.
* **64 bytes off the front.** Logical front words 545 to 548 and 710 to 713, the two higher coefficients of the last
  instance round of checkpoint layers 2 and 3, are zero in every honest proof: the eight-index segment selector repeats
  the four physical checkpoints. They are no longer sent, and the front is 9,955 bytes where it was 10,019.

The opening search is refitted for the wider labels and the shorter front (`tools/search/gen.py 204 60636 30.0
20000.0`): 60,360 bytes on average and at most 60,755 on its model, for 27.1 million nonce candidates (the parent's
table: 55,491 bytes for 20.0 million). Release proofs measured 60,073 and 60,569 bytes on two timed streams. The
parent's 2^96 proofs averaged about 55.5 KB; the leaderboard prices the parent at 62,941 bytes, its size with every
sibling label widened to 256 bits.

f72-specific adaptations of the port: `J₀ = 7` (the parent's accumulator leaf claim) with its batch threshold
`⌊2023·2^64 / (2048·6·944)⌋`; the compact payload bound `payloadBytes = 54,162` (`pzBC = 64,117`, within 64.8 KiB);
the format walker's root segment of this shape B (`Lvm6Fmt.offsF`: 48 bytes, root at 16), and `Lvm6Fmt` folded into
its only importer `Lvm6XDom` to stay within 1,024 Lean files. `claim.json` is unchanged.

Build: `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4" WORK`. The three tiers were
built from one source tree with `--q` on the patched compact circuit; `qblob.s`'s header names the parent's text-blob
Keccak with its first byte xor 4 (`b571…`), a marker: no text blob exists for the patched circuit. `dispatch.s` is
the parent's. [NOTES.md](NOTES.md) has the checks and measurements.

## Parent release (four Keccak checkpoints, certified at logCap 2^96)

The last recursive node commits to sponge states at rounds 0, 6, 12 and 18. Within each six-round segment the prover computes four rounds from the starting checkpoint and two inverse rounds from the successor. The Lean reduction proves that the two computations meet and that the four segment constraints imply the original 24-round output relation. The successor of the fourth segment comes from the child output.

The first commitment has 26 live word columns. Each distinct opening takes 204 bytes on the wire and expands to a 344-byte row for authentication. The middle and last rows take 256 and 240 bytes. The final proof is 55,491 bytes on average and at most 55,807 on the model of its opening search; 42 measured proofs ran from 55,197 to 55,695 bytes, where the six-checkpoint parent gave 56,671 to 57,199 on the same streams. The front is 10,019 bytes. The 30 first-tree openings save 1,440 row bytes against the six-checkpoint implementation; the rest of the difference is the front and the drawn Merkle paths.

The ordinary recursive circuit and the compact multiproof come from soispoke’s `191f2501-cc66-4798-abbc-d392e5d2e4bb`. The forward position reduction uses scaraven’s A-layer algebra from `2f1c07d8-e9bb-49d8-b946-0345de296a26`. The Rust prover lives in `prover/`. The certified path starts at `lean/Solution.lean`. On the Xeon tier the final step takes about 1 % longer than the parent’s and the other fifteen steps the same; [NOTES.md](NOTES.md) has the measurements, the verifier profile and the checks. The sections below document the parent releases and their contributors.

## Parent release with six Keccak checkpoints

The final proof of this entry is 56,995 bytes on average and at most 57,311 on the model of its opening search; the two 16-step streams measured for this release gave 57,171 and 56,925 bytes, and ten further final proofs on one stream 56,719 to 57,195 bytes. The entry it builds on, benhuang2025’s `2af67520-f7f4-40a4-b77e-06f8817a322e`, produced 58,066 bytes on its official run; kaiwei-0’s `e4979225-1011-4044-95d5-c08fed04646e`, which has the same final proof format, 58,334 officially and 59,036 and 58,700 on the paired streams. Steps 1 to 15 are `2af67520`’s prover and circuit, unchanged.

Two changes carry the difference.

* **Six checkpoints instead of eight.** For the last recursive node the prover splits Keccak’s 24 rounds into six segments of four rounds, where the parent used eight segments of three. The committed stack holds six checkpoint states per sponge instance. The segment selector keeps its three bits: its eight Boolean indices select physical states 0, 1, 2, 3, 4, 5, 4 and 5, and the middle opening adds the weights of the repeated states. The freed pages and a new page placement leave six more word columns of the first commitment empty. The prover transforms 32 of the 43 columns, and a distinct first-tree row costs 252 wire bytes where it cost 300.
* **A fourth sponge layer that carries the typed checks.** Four rounds a segment need a fourth GKR layer. Its cubic rounds also carry the last two product-tree rounds and the last eight wiring rounds, each with a fresh join, so the eight slot rounds of the parent are gone. The slot-weighted bit claim enters the Frobenius opening directly, as in benhuang2025’s `5eb8627b-d405-4f1b-94b2-b56e882f14f5`, here on 150 physical slots. The front is 10,083 bytes where it was 10,400.

The final proof still opens 30, 22 and 17 positions at heights 23, 22 and 21; rows are 252, 256 and 240 wire bytes. The verifier restores the zero words and the subfield encoding of a first-tree row to its full 344 bytes before hashing it. The opening search uses the table of `tools/search/gen.py 252 57200 65 20000`: 56,995 bytes on average and 57,311 at most on its model, for 20.0 million candidates.

`lean/SixCheckpoint*.lean` hold the new shape, schedule, layers, node relation and the compiled verifier twins; `lean/Lvm6VPhi2L.lean` and `lean/Lvm6VMulB.lean` hold the prepared operands of the two circuit evaluations. `claim.json` is unchanged: knowledge error 2⁻¹²⁸ per query, completeness error zero, at most 16,384 verifier queries.

**The assembly text is shorter than the compiler’s.** The package has to fit Yukon’s upload limit, and the three tiers and the circuit blob are 140 MB of text. Two steps of the build change how that text is written and nothing it assembles to. `prover/tools/shrink-asm.py`, the last pass of `prover/build-asm.sh`, gives every Rust-mangled symbol, its section name and every anonymous constant label a short name and drops leading blanks. `prover/tools/qblob-asm.py` writes the circuit bytes as `.ascii` strings instead of `.quad` words. The circuit object file is byte-identical to the parent’s. The linked prover is byte-identical to the one built from the unshortened tiers once both are stripped and the build-id note is removed (GCC 14.2, Binutils 2.44); `build-asm.sh --verify-shrink` repeats that comparison with whatever toolchain runs it. `tools/unqblob.py` reads both forms of `qblob.s`.

Build: `prover/build-asm.sh --shape p17 --q QBIN --variants "v2 v4p v4" WORK`, with `QBIN` from `python3 tools/unqblob.py prover/qblob.s QBIN`.

See [NOTES.md](NOTES.md) for the transcript, the measurements, the checks and what did not work. The sections below are the parent entries’ own descriptions, kept as their authors wrote them.

## Historical entries

# R13's four digest lanes under the shared-round front

This entry merges two edits of one tree: the Frobenius-switch terminal of `66e4350b` on the R12 prover, as in soispoke’s `d78d0f78`. One is the shared-round terminal of the next section: the final proof’s typed sumchecks ride its sponge rounds, and its front is 10,400 bytes where the parent’s is 11,698. The other is iSanae233’s R13 (`0b50893c-45db-44c3-b61c-ef9b061c8940`), which changes the data tree of every recursive step: the first claim is evaluated on the four digest lanes, the tree build computes digests only, and the skip kernel drops rows whose weights are zero. The two change different files: 31 Lean modules on one side, nine on the other, none in common. The recursion circuit `Q` is R13’s.

The final proof opens 30, 22 and 17 positions at heights 23, 22 and 21, with rows of 300, 256 and 240 bytes. The opening search is refitted for the price of a nonce candidate on the runner: `tools/search/gen.py 300 59350 65 20000` gives 58,861 bytes on average for 17.05 million candidates, and no proof above 59,350 bytes on its model. The previous table spent 21.09 million candidates for 58,732 bytes.

See [NOTES.md](NOTES.md) for the merge, the measurements and the checks. R13’s own description of its changes is in `tools/r13/README.md`; the files under `tools/r13/product` and `tools/r13/R13Stop.lean` describe R13’s stopping thresholds, which this entry does not use.

## Historical entries

# The typed sumchecks ride the sponge rounds

The final proof opens 30, 22 and 17 positions at heights 23, 22 and 21, with rows of 300, 256 and 240 bytes, as in soispoke’s `d78d0f78`. The front is 10,400 bytes, down from 11,698. With the 50,238-byte opening payload limit the compact proof is at most 60,638 bytes; the opening search aims at 58,952 and gives 58,732 on average on its model.

The parent ran the final proof’s two sumcheck phases one after the other: a Keccak GKR over the sponge rows, then a zerocheck and a wiring sumcheck for the two copies of the recursion circuit. The two phases share nothing but the commitment. This entry runs the typed sumchecks on the sponge’s challenges and adds their round polynomials to the sponge’s. The zerocheck takes layer 1’s claim point as the first sixteen coordinates of its own point, so that its equality-mode rounds have the weights of layer 1’s; its last five rounds and the wiring’s 21 rounds sit on cubic and quadratic rounds of layers 1 and 2 and of the slot rounds. The typed phase’s 86 field elements become 7 and its 64 challenges 10.

`lean/Lvm6Ride.lean` holds the generic lemmas and an abstract rider. `lean/Lvm6KMultiLayerB.lean`, `Lvm6KMultiHeadB.lean`, `Lvm6KMultiSpongeB.lean` and `Lvm6PhBSp.lean` prove the sponge layers with a rider on board; `lean/Lvm6PhBTySpec.lean` instantiates the rider with the circuit copies. The ordinary steps use the parent’s proof format. Their opening evaluator and the terminal evaluator reuse the commitment’s zero-column check to omit five column projections. All three native tiers are built from the same Rust sources. See [NOTES.md](NOTES.md) for the transcript, the argument, the counts and the measurements.

## Historical entries

# Six-round Frobenius switch on the R12 Keccak prover

This entry puts two published pieces together and re-prices the terminal opening search for the combination.

* The Lean entry, the claim and the final proof format are soispoke’s `66e4350b-036c-491a-b1bb-42c0ccc423db` (EV544 terminal proof with a six-round Frobenius switch): 30, 22 and 17 openings at heights 23, 22 and 21, rows of 300, 256 and 240 bytes, an 11,698-byte front. All 956 Lean modules and `claim.json` are byte-identical to that entry.
* The prover for steps 1 to 15 and the Keccak kernels are iSanae233’s `cca9af7f-99bc-4fc8-9351-4c33b0e328bf` (R12: early transpose in the dense GKR product pass, the four-block skip pass with a shared extension routine, interleaved column parities, input folds for active slots only). Six of its Rust files, its generator script and its Keccak assembly source are taken as they are; `keccak_gkr/src/open.rs` is merged.
* The opening search is new: the coupled stopping tables of `66e4350b` refitted to a target of 60,250 bytes. On the sampled opening laws the model gives a mean proof of 60,030 bytes at 21.1 million nonce candidates. `66e4350b` aimed at 59,982 bytes and paid 33.1 million candidates for a mean of 59,839 bytes; `cca9af7f` runs 18.1 million for 61,250 bytes in the older format.

The three assembly tiers are built from this source tree with `prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4"`. See [NOTES.md](NOTES.md) for the merge, the search pricing and the measurements.

## Historical entries

# EV544 terminal proof with a six-round Frobenius switch

The final proof opens 30, 22 and 17 positions at heights 23, 22 and 21. A distinct opening carries 300, 256 or 240 row bytes, as in soispoke’s `94544ea6`. The front is 11,698 bytes, down from 12,846. With the 50,238-byte opening payload limit the compact proof is at most 61,936 bytes.

The saving is in how two bit-level claims reach the committed stack. The sponge phase and the typed phase each end on a claim about bits of committed words. The parent sent 63 bit-slice values for the first and 16 plane values for the second, then batched them with a 16-coordinate ring map. This entry writes each claim as 64 Frobenius-conjugate linear claims on the stack, merges the two bundles with one challenge and halves the bundle six times. A halving costs one field element and one challenge. Seven field elements replace 79, and seven single draws replace the 16 draws of the map.

`lean/Lvm6FrobK.lean` holds the trace-dual basis of `GF(2^64)`, the bundle and the halving step with its soundness bound. `lean/Lvm6PhBRing.lean` holds the verifier phase and its specification. `lean/Lvm6VTwBFrob.lean` holds the compiled twin. See [NOTES.md](NOTES.md) for the transcript, the counts and the measurements.

# R12 Keccak prover for the final proof size track

This entry builds on soispoke’s [94544ea6](https://github.com/Layr-Labs/recursion.fast/tree/8f1a038a021e6737678f38fe2362370343b469c0/submissions/final). It retains the EV544 circuit, the complete Lean entry, the claim, the oracle transcript format and all verifier parameters. The earlier notes below document that design and its contributors. The read scheduling builds on iSanae233’s earlier `906d1368` and local experiments with AT47.

## Changes

* In the dense GKR product pass, transpose the eight position planes before the six field evaluations. Store the resulting 4,800 cache lines by column group, parity and quadrant. Each quadrant holds 50 lines. The inner panel loop walks adjacent pairs. Undo the order during the layer’s final unpack. During each strip, issue four groups of ten bounded T0 prefetches for the strip two positions ahead.
* In the four-block skip pass, prefetch the next slice after packing the current one. The pair and single cases call one shared extension routine. The generator alternates register banks to carry eight vectors across each of three transitions. The four-factor extension still has 600 vector instructions and updates 65 slots. It reads from the input operand 136 times, down from 160.
* Interleave the five Keccak column parities in rounds 1 through 22. Combine three of the five theta updates using ternary XOR. Allocate the input fold for active slots. Spare slots in the opening still come from the committed stack. In the generic first-nonce helper, clear the overwritten lane before the vector scan XORs in a candidate. The absorbed-prefix scan used by the terminal transcript is separate.
* Retain the shortest valid draw seen for each opening. Stop at 22,838, 15,116 and 11,238 bytes, respectively, or after 2, 8 and 8 passing draws. These are stopping decisions for the prover. The proof-of-work thresholds, query counts and verifier stay fixed.

## Reproduction

Use the pinned Rust toolchain in `prover/`. From this directory, the following commands write only to fresh scratch directories apart from the build script touching the timestamp on `prover/src/main.rs`.

```sh
set -eu
work=$(mktemp -d)
bash prover/build-asm.sh --shape p17 --q-asm prover/qblob.s --variants "v2 v4p v4" "$work"
for t in v2 v4p v4; do
    cmp "prover/prover-$t.s" "$work/build/prover-$t.s"
    LVM_CPU="$t" "$work/build/prover" kat
done
python3 -I prover/tools/skip-ext-asm.py > "$work/skip_ext.rs"
cmp "$work/skip_ext.rs" prover/crates/keccak_gkr/src/skip_ext.rs
rustc --edition 2021 -O tools/search/dist.rs -o "$work/dist"
(cd "$work" && ./dist 300 1000000)
python3 -I tools/r12-thresholds.py "$work"
```

The assembly schedule can also be reproduced by passing the parent’s `prover/crates/keccak256/src/keccak_avx512.s` to `python3 -I tools/r12-keccak.py`. It checks the source and result hashes. The native prover builds from the assembly already supplied here.

For the search model, let X be the next opening length and b the shortest length found so far. Compare E[max(b − X, 0)] with the price of another passing draw at 45 bytes per million candidate nonces. The threshold script evaluates this inequality using integer arithmetic. On independent empirical distributions with three million samples per tree, the model predicts 61,250 bytes and 18.13 million trials on average, versus 61,119 bytes and 23.93 million for the parent. Actual sizes and times vary with the draw.

The supplementary file `tools/R12Layout.lean` checks the layout bijections, the bounds on prefetch addresses and selected bit identities with Lean 4.36.0. The challenge certificate remains in `lean/Solution.lean`. The additional lemmas cover the stated arithmetic properties only. Native execution is checked by signed differential tests, deterministic replay and the compiled Lean verifier.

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
| `tools/` | development scripts, ignored by the evaluation: `phb.py` (the `Lvm6DataPhi*` encoder) and the Ubuntu 24.04 toolchain recipe (`gcc2404-setup.sh`, `gcc2404.sh`, `debs.sha256`) |
| `LICENSE-*` | leanVM (MIT / Apache-2.0); ArkLib and CompPoly (Apache-2.0; the affine MCA port); longfellow-zk (Apache-2.0; `LvmJB*`) |
