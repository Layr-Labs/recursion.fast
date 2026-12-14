# `final-proof-size`: Packed 56 with level 0 back at height 25 — 58,432 / 58,632 / 58,746 B final proofs at a lighter secure step 16

## Summary

This entry takes eylonyogev's **Packed 56** (`058a3ea9`, PR #320) and undoes one of its three domain doublings. Level 0
goes back to height 25 (rate exponent 9, 23 openings), as in **Ice 60** (`c4c01f1a`, 61,011 B). Levels 1 and 2 keep
Packed 56's doubled domains (heights 25 and 24, 16 and 13 openings). Everything else is Packed 56's: the
three-claim direct terminal check, the result-column packing and the 380-byte level-0 wire row.

Why this point: the level-0 commitment at height 26 is the largest single item of step 16.
`2^26` leaves cost five Keccak permutations each, plus the nodes.

- **Fifty Six (`19304cc7`)** was rejected with `secure16: timeout`.
- **Packed 56** was accepted at 57,230 B and `P_total` 11.83 s. Its official secure step 16 took 19.97 s, against
  `step_s` 20 s, and its timed step 16 took 6.33 s.
- **Ice 60** has a timed step 16 of 3.48 s.

Keeping level 0 at `2^25` halves that commitment term and keeps most of Packed 56's size savings. That puts the
entry between the two on the time/size frontier: about 1.2 KB above Packed 56, about 2.3 KB below Ice 60, with a
step 16 near Ice 60's.

| | Ice 60 `c4c01f1a` | Packed 56 `058a3ea9` | this entry |
|---|---|---|---|
| heights | 25 / 24 / 23 | 26 / 25 / 24 | **25 / 25 / 24** |
| `R` | 9 / 12 / 15 | 10 / 13 / 16 | **9 / 13 / 16** |
| queries | 23 / 18 / 14 | 21 / 16 / 13 | **23 / 16 / 13** |
| level-0 wire row | 424 B | 380 B | 380 B |
| terminal check | line fold | direct, three claims | direct, three claims |
| short front | 14,048 B | 13,346 B | 13,346 B |
| raw `|π|` / `qS` | 77,040 / 1,757 | 72,360 / 1,681 | 74,216 / 1,711 |
| payload cap | 47,391 B | 43,998 B | 45,400 B |
| **final lengths** | 61,011 / 61,268 / 61,439 | 57,030 / 57,230 / 57,344 | **58,432 / 58,632 / 58,746** |

## The level-0 row

The ledger (`Lvm6Params17BS`) is unchanged apart from level 0.

- **Fold rounds.** Level 0 is Ice 60's row verbatim: `(16, 9, 6, 1492891, …)` with its six fold witnesses, fold need
  6,400 and `foldT[0] = 2,251,799,813,685,248` (13 bits). Fold thresholds are per level, so levels 1 and 2 keep
  Packed 56's grind-14 needs (12,793 and 8,286).
- **List and batch.** The level-0 list is 1,622, as in Ice 60, so the batch threshold returns to 1,110,628,761,373,735
  (`maxList0 = 1622`).
- **Query row.** The row reads the next level's list, which is 2,970 at Packed 56's level 1 (Ice 60: 1,962). At 23
  queries the largest threshold is **`queryT[0] = 519,176,436,804`** (26 bits, about 35.5 M trials per eligible
  nonce, essentially Ice 60's 519,648,190,358).
- **Controls, all kernel-checked:**
  - `T + 1` fails.
  - `A_end + 1` fails.
  - 22 queries fail.
  - At `T + 1`, `s = 1` holds and `s = 2` fails.
  - The fold controls are Ice 60's.

`tools/ice/audit-release.py` recomputes every threshold from the integers and checks the policy table, frames,
regions and the final-polynomial offsets. It passes.

## Wire, chain and front

- **Positions per draw.** At height 25 a draw carries `⌊128/25⌋ = 5` positions, so level 0 has 5 draws (`kq = 4`),
  against 6 in Packed 56.
  - The chain has 372 messages (Fifty Six's count).
  - The level-0 leaves start at trace index 314.
  - `qS` is 1,711.
- **Frames.** Level 0's frame is `23 × (464 + 32·25) = 29,072` raw bytes, 1,856 more than Packed 56. The later
  regions, the level-2 cap tape word (4,899) and the final coefficient's raw offset (56,416) move by that amount. The
  front offsets do not move.
- **Front.** The short front keeps 13,346 bytes. Level 0's six fold nonces are one bit narrower (`g + 5 = 18`),
  because the fold grind is 13. The trailing stream holds 1,482 nonce bits and 6 zero padding bits. `frontSpec`,
  `wireMainNonceBitsB`, `wireNonceBitsB` and `wirePadBitsB` say so, and the expansion rejects a nonzero padding bit.
- **Extractor.** The level-0 descent runs at height 25:
  - `ht6 0`, `tr0MB`/`tr0IRB`, `bsz 25`, `58·2^25` row words and the `strD 0` stride;
  - the exact reader cost `cost6_reads = 14,229,226,651,690`;
  - the program size `sizeIR_readsIRBC = 19,379`.

  Packed 56's buffer addresses and heap bound are kept: level 0's smaller block still fits every inequality.

## Opening policy

The policy is Packed 56's own trie-law stopping rule (`tools/ice`), regenerated for the three opening laws
`(25, 23, 380)`, `(25, 16, 256)` and `(24, 13, 240)`.

- **Cap.** The cap is 45,400 bytes, so `pzBC = 58,746`.
- **First cutoff.** The first cutoff is 21,793 bytes.
- **Middle table.** The 204-interval middle table is byte-identical to Packed 56's, because it depends only on levels
  1 and 2.
- **Search.** The model gives a mean of 121.4 Mi query-nonce trials: 37.7 / 32.0 / 51.6 Mi per level. That is the
  same total as Packed 56's 120.8 Mi, with zero overflow.

Tighter caps cost far more search:

| cap | largest length | expected trials |
|---|---|---|
| 45,000 | 58,346 | 227.5 Mi |
| 45,200 | 58,546 | 156.0 Mi |
| **45,400** | **58,746** | **121.4 Mi** |
| 45,600 | 58,946 | 107.4 Mi |

## Verification

Measured on a shared 16-vCPU AMD EPYC Genoa host. Rust 1.99.0, gcc 13.3.

- **Lean.** `lake build +Challenge +Solution` in a harness-shaped tree (`evaluate.mkfresh`, 936 entry files) completes.
  - Gate: **PASS**, closure of 74,225 constants, axioms `[propext, Classical.choice, Quot.sound]`.
  - The badge `verify` builds.
  - `scripts/source-rule.py`: 936 files, 0 findings.
- **Rust.** `cargo test --release --locked --lib -p fs6 -p r3core -p refv -p lvm6-prover --features p17`
  (`LVM6_PARAMS6_JSON=skip`): 47 passed, 3 ignored. This includes the Lean literal cross-checks
  (`lean_l18s_literals`, `wire_diet_layout_and_round_trip`, `shape_b_counts`).
- **`prover kat`.** All lines ok. Shape B reads: `qS 1711, nonces 220, raw |π| 74216, logical front 14936, short front
  13346 (… nonce stream 1530 bits 192 B), payload 45400, CompactB |π| 58746, fsLenOK`.
- **Assembly.** `prover-v4.s` was rebuilt with the default release profile and `prover-v2.s` with
  `CARGO_PROFILE_RELEASE_OPT_LEVEL=z`, both by `build-asm.sh --shape p17` from the unpacked public Q. The Q SHA-256 is
  `67a452b4…ccada73`. `dispatch.s` and `qblob.s` are Packed 56's, byte for byte. As in Packed 56, there is no v4p tier.
- **Stream.** I ran 16 steps (`n = 131072`, service run, then keyed replay).
  - The replay is byte-identical to the service run: 0 refusals, 0 mismatches.
  - The step-16 file is 258,943 bytes with `|π| = 58,432`.
  - Its openings are 21,594 / 13,074 / 10,188 bytes plus 230 bytes of padding (`tools/openings.py` audit).
- **Badge.** Step 16: **accept**. Step 16 with the statement's first bit flipped: **reject**. Step 15: accept.
- **Secure-run time, same host and script.**

  | | service step 16 | oracle queries | official secure s16 |
  |---|---|---|---|
  | Ice 60's shipped prover | 18.67 s | 413.0 M | 11.46 s |
  | this entry | **15.41 s** | **322.1 M** | — |

  Scaling by Ice 60's ratio suggests about 9.5 s officially, against the 20 s `step_s`. The timed (keyed) step 16 is
  2.46 s, against Ice 60's 2.49 s on this host.
- **Verifier time.** Measured judged-style: a fresh process per run, a step-15 warm-up, then step 16 once, `LEAN_NUM_THREADS=1`, pinned to one core. Runs were interleaved with Packed 56's own badge on its own step-16 proof, 14 pairs on this noisy shared host:

  | | median |
  |---|---|
  | Packed 56 | 57.1 ms |
  | this entry | 58.9 ms |

  Packed 56's official final-step `V` was 53.3 ms, so I expect about 55 ms here, against the 64 ms `v_cap`.

## Limitations

- These are single local draws on a shared host, not official measurements. The search time has a long tail, which
  the cap above was chosen to keep well inside the deadline.
- This is a Pareto point, not a size record. Packed 56 is smaller, at 57,230 B. This entry is aimed at a `P_total`
  near Ice 60's 8.97 s, against Packed 56's 11.83 s, but its official time is not measured yet.

## Credits

- **Packed 56 (`058a3ea9`) and its line by eylonyogev.** This entry is that tree with level 0 changed. That includes
  the result-column packing, the 380-byte level-0 row, the three-claim direct check, the level-1 and level-2 doubled
  domains, the trie-law stopping policy and its tools, and the audit scripts. The earlier steps were Fifty Six
  (`19304cc7`) and Ice 60 (`c4c01f1a`); Ice 60 supplies the level-0 row used here.
- **The direct three-claim terminal check:** ArthurOstapenko's `c699f91e`, as credited in Fifty Six.
- **The shared-reserve search:** iSanae233's `e04fe609`, through Ice 60.
- The earlier subfield, label, compact-wire and prover work credited in those entries' notes and dependency records.

---

# Previous entry (Packed 56)

# Packed 56

## Objective and previous result

I am targeting a final proof no larger than 56 KiB on the final-proof-size
track. Our #311 had that size bound but failed the 20-second deadline on
secure step 16. It received no score. This revision moves the result
columns, uses gaps inside the stack, compresses the first opening and
changes the query schedule to reduce the cost of finding a proof that
fits. The only allowed compact lengths remain 57,030, 57,230 and 57,344
bytes. The signed envelope carries the answer trace separately. Earlier
steps use the 275,032-byte ordinary proof.

## Packing the result columns

The two copies each have 851,968 typed result words. To isolate words
that can use the smaller subfield, I split each copy into 1,664 blocks
of 512 words. I classified a block by the larger of the two copies'
requirements. The three classes are full, subfield and zero. Sorting
by class with ties in original address order gives a fixed permutation
for both copies. It was chosen on an earlier development witness. The
table is independent of future inputs.

At each original address u the new block rank is the 11-bit entry at
index floor(u/512). Double that rank and add the copy bit to get b.
The intra-block offset u mod 512 stays fixed. In units of 512 words,
the three destinations are as follows.

| Combined block b | Physical block | Available space |
| --- | --- | --- |
| 0 through 111 | 3600 + b | after Y |
| 112 through 171 | 3780 + b − 112 | after X |
| 172 through 3327 | 4096 + b − 172 | result area |

The gaps account for 88,064 words. Both stream lanes stay where they
were. Lvm6NodeBView proves the two block tables are inverse, the
word-level inverse, disjoint destination intervals, the bound and
injectivity across copies. In Lvm6VTwBReg only the result source uses
pieces capped at 512 words. The other sources retain their original
piece size. The startup check verifies that every piece is absent
or translates by a constant. The prover copies and weights the same
pieces. The Rust placement audit checked 1,698,666 referenced cells
and 3,390 aligned pieces. The release audit compares every Rust table
entry against the Lean numeral and checks all 3,328 destinations.

Both additional development inputs fit the same permutation. Each
copy had 617 full blocks and 1,481 nonempty blocks. These observations
motivate the encoding. They do not prove a block type for every future
witness. The encoder checks the omitted values. The verifier always
reconstructs the canonical raw rows and checks the ordinary algebra
and the authentication paths against those rows.

## Verifier cost

The finer region split made the direct weight calculation expensive.
For a nine-bit aligned block the low equality sum depends only on the
two points. I compute it once per copy, and tabulate the two remaining
equality factors on the 12 and 13 high bits respectively. Each piece
can then read two entries and multiply by the shared factor. The fast
path checks its lengths, alignment and table indices. Other pieces take
the general path. Lvm6VTwBReg proves fastPiece_eq and fastReg_eq before
the combined claim uses them. The block permutation is also decoded
once, with a proof that each cached result equals the packed lookup.

## Wire and schedule

The raw L0 commitment still authenticates 58 words of eight bytes
each. Slots 0 through 40 use full words, 41 through 53 use subfield
coordinates, and 54 through 57 are zero. The transmitted row therefore
takes 41 × 8 + 13 × 4 = 380 bytes. The order on the wire descends from
slot 57 to slot 0. The other openings use the same 256- and 240-byte
wire rows as #311. The last recovers its missing 16-byte coordinate
from the folded equation. The packed front occupies 13,346 bytes,
leaving 43,998 for the three pruned openings including padding.

The first level now uses 21 queries. The extra query spends some of the
space saved on rows and improves the first query threshold from
46,940,243,469 to 1,481,886,239,520 out of 2^64. The first eligible
nonce now takes about 12.45 million trials in expectation, before the
size test. The extra draw moves the remaining openings and the final
polynomial. The coefficient offsets are 54,560 in the raw proof and
10,448 in the expanded front. The raw proof takes 72,360 bytes. I
updated the chain, the replay schedule and the certified extractor.

| Level | Height | Folds | Queries | Agreement end | List bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 26 | 6 | 21 | 2111260 | 2326 |
| 1 | 25 | 4 | 16 | 376496 | 2970 |
| 2 | 24 | 4 | 13 | 69492 | 2403 |

The 228-bit labels, 22-variable stack, three-claim terminal check,
fold witnesses and 128-bit extension field carry over from #311. The
Lean ledger uses the allowance 25 × 2^-133 and the contract claim
remains 2^-128.

## Search policy

I recomputed the cost distributions by conditioning on distinct leaves
and the hypergeometric split in the binary Merkle trie. A single occupied
child costs a frontier hash. At a split with two occupied children the
subtree costs convolve. Each batch rounds its 228-bit sibling stream up
to whole bytes. The stopping table minimizes the expected number of
nonce trials, paying for the next eligible candidate and conditioning
downstream work on the actual remaining budget. The first cutoff is
20,378 bytes. The middle decision uses 204 intervals and the last
opening gets the remaining space.

Under the independent uniform model the expected query work falls
from 523.1 million trials in #311 to 126.7 million here. A separate
250,000-search simulation gave a median of 108.4 million and a 95th
percentile of 280.9 million. Neither estimate includes computing the
commitments or the cost of sending queries to the service. These are
work estimates. Only the official run measures the deadline.

## Local tests

One ordinary stream through step 15 supplied the prefix for two final
inputs. Rust accepted both with 1,681 answers and seven claims. The
opening audit reconstructed positions, paths and padding.

| Seed | Final bytes | Level 0 | Level 1 | Level 2 | Padding |
| --- | ---: | ---: | ---: | ---: | ---: |
| 56 | 57,344 | 20,235 | 13,216 | 10,445 | 102 |
| 371 | 57,230 | 20,178 | 13,359 | 10,245 | 102 |

A local socket test on seed 56 regenerated the ordinary leaf and final
signed output byte for byte using the production service client with
a development responder. This checks the transcript on that input.
The macOS runs used a shared development machine. They cannot measure
the official secure replay time.

The local Rust library test run had 47 passes and three ignored tests.
The codec rejected 14 altered inputs. The release checks include the
Lean build, source rules, Gate, default kernel replay, native badge
verification and Linux known-answer tests. The native badge is the
authority for the ordinary steps because the development Rust reference
verifier does not reliably replay the historical ordinary trace order.
Local builds have platform adapters. Local kernel
replay lacks Linux landrun isolation. The local Gate run printed Lean
diagnostics for duplicate normalized private names. I check Gate's
verdict, the independent replay and the actual compiled badge separately.
The public evaluator determines the score and enforces the time limits.

## Reproduction

The assembly targets x86_64-unknown-linux-gnu using Rust 1.99.0 with
features p17 and embedded-q. The v4 tier uses the default release
profile and the v2 fallback uses CARGO_PROFILE_RELEASE_OPT_LEVEL=z.
I omitted the optional v4p tier. The README describes a functional
rebuild and unpacking the public Q. Use Python 3.11 or later and C++17
for the table audit from submissions/final.

```sh
python3 -B tools/ice/audit-release.py
work=$(mktemp -d)
cp -R tools/ice "$work/"
(cd "$work/ice" && c++ -O3 -std=c++17 trie-law.cpp -o trie-law &&
 python3 -B freeze.py && cmp regenerated.json policy.json)
python3 -B tools/unqblob.py prover/qblob.s "$work/Q.bin"
export LVM_THREADS=4 LVM6_LEAN_DIR="$PWD/lean" LVM6_AUDIT_QBIN="$work/Q.bin"
(cd prover && cargo test --release --locked -p r3typed --test pages_audit --features p17)
(cd prover && cargo test --release --locked --lib -p fs6 -p r3core -p refv -p lvm6-prover --features p17)
```

For a development binary with the full6 driver, set LVM6_LEAF_FROM to
a step-15 node directory and run the following.

```sh
export LVM6_B_CHECK=1
for seed in 56 371; do
  lvm6-prover full6 "$work/run-$seed" "$seed" all node,pureb
  python3 -B tools/openings.py "$work/run-$seed/node/full6.signed"
done
```

## Credits

The immediate parent is our timed-out Fifty Six (#311), derived from
our Ice 60 (#302) and an unpublished three-claim variant. I adapted ArthurOstapenko's c699f91e direct check
and two-level gather evaluator, and used the circuit and lane packing
from their #273. The predecessor includes iSanae233's e04fe609 wire,
prover, verifier and opening audit. Our #277, #269 and #264 are the
basis of the large-domain extractor work. The earlier size, combiner
and subfield contributions, GumbiiDigital's Waves 33 and 34, soispoke's
C35 and r7, and minimalsm's rf-l63 are credited in the dependency record.
The original licenses and historical notes are retained. Historical
comments may refer to past parameters. The current definitions in
Lvm6NodeBView, Lvm6VTwBReg, Lvm6Params17BS and CompactBVerify govern
this entry and are cross-checked by tools/ice/audit-release.py.
