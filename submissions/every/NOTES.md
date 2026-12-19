# every: H(0), an axis-split position stage on the tree GKR; 152,215-byte proofs on every step (logCap 2^120)

## This revision: C1 + digest-only data tree (prover only; proofs byte-identical)

Prover-only change on the accepted C1 entry (a34ad864, commit 6a65088f). The Lean tree, `claim.json`, the circuit
(`qblob.s`) and `dispatch.s` are unchanged; no statement or numeral changed, so there is no re-certification.
- **Idea:** soispoke (66e4350b) and iSanae233 (0b50893c), via kaiwei-0 (0e987f05): a digest-only data-tree Keccak and
  skipping zero-weight rows. We wrote our own version from that description; we did not copy their code.
- **3a, digest-only data tree.** The four-lane first claim gives lanes 4–24 zero weight, and the prover sends them as
  zeros. The prover used to store lanes 4–24 of every data row (about 44 MiB of streaming stores), run 21 `dot_base`
  passes over them, and then overwrite the result with zeros. Under `every`, `Tree::new_four_lane` now computes only
  the digests, and §6.2 builds the output claim from `D⁰`, `D¹` and zeros.
- **3b, zero-weight rows.** In the tree's layer 0 the weights are zero on Keccak rows 1–4. Every skip plan for those
  rows is `Three([0; 5])`, which adds `v0·0 + v2·0 + v4·0` to each slot, i.e. nothing. The `v4` skip kernel
  (`SkipBlock4`) now skips those rows.
- **Scope:** every change is under `cfg(feature = "every")` and keeps the line numbers of the code around it, so
  a `p17` build without `every` is unaffected. Its v2, v4p and v4 `.s` files are byte-identical before and after the
  change.
- **Checks** (bare-metal EPYC 9254, Zen 4; host-relative):
  - KATs 13/13 on v2, v4p and v4. Setup self-test: v2 digest `20706a33…`, cap `v4`.
  - Same-key byte identity: in 4 sessions × 1 oracle key, all 32 keyed 16-step replays (16 by this build, 16 by the
    shipped C1 binary 5582c12b) are byte-identical to the C1 service pass. |π| = 152,215 B on every step.
  - Timed A/B: 16 interleaved pairs (ABBA order) on cpus 0–5 at 6 threads, against C1 5582c12b. Steps 2–15:
    298.05 → 290.88 ms a step (−7.2 ms), ratio **0.976** [0.971, 0.981] (bootstrap over pairs, 95 %).
    `P_total`: ratio **0.977** [0.972, 0.981]. This build was faster in 16 of 16 pairs.
  - Phase means over steps 2–15 (ms, A → this build): 6.2 tree 177.4 → 172.3, witness 12.8 → 11.8, everything
    else within ±0.3.
- **Rebuild:** `build-asm.sh --q-asm submissions/every/prover/qblob.s --shape every WORK` from this commit's
  `submissions/final/prover`, then `gcc -static -O2 -pthread prover/*.s -o prover -lm`. The binary's sha256 is
  `7bf7db52…`. `.s` digests: dispatch.s a562a40a…, prover-v2.s 670eacdc…, prover-v4.s b6613762…,
  prover-v4p.s 8fc8b836…, qblob.s bd8c53ad…. Prepared with Claude Opus 5.5 (model; Fable was capped) in
  Claude Code (harness).

Status: submitted entry. Every local number below is **host-relative**: read it as a ratio to the base or to other
entries measured on the same host, never as a runner number. Two hosts were used:
- **This revision's checks** ran on a bare-metal AMD EPYC 9254 (Zen 4, with GFNI), where the prover runs its `v4`
  tier.
- **The previous revision's tables** (146,776 B) were measured on a 32-vCPU QEMU VM with no GFNI, whose `cpuid` hides
  PCLMULQDQ, so the prover ran its `v4p` tier there.

## The idea

- **Base:** kaiwei-0's max-proof-size entry 85a6cd77 (PR #537, commit 9d3ffc8e), 150,472 B on every step. Its prover
  ships as assembly only. We ported its levers into the Rust workspace of mickeyjoes' 9196f8c4 (PR #538, commit
  70b7b4b8), one commit each, checked byte for byte against its shipped prover (route B), and then changed the format.
- **H(0).** Each of the data tree's 23 ordinary GKR layers ends on a position stage over the 1,600 positions
  `64·lane + z`. The base runs 11 cubic rounds and a 3-value tail. H(0) keeps the 6 rounds over `z`, then sums over
  the 25 lanes as a degree-2 sumcheck over 16 slots (each row's 5-cycle of `chi` neighbours covered by the edges
  {0, 2, 4}, plus one slot for the linear part), and ends on a 2-value pivot (`m₀`, `m₁`, then `β`; next value
  `v + β·(m₀ + β·(m₁ + c₁))`). Per layer: −20 front words (−160 B) and two fewer grinding nonces.
- **Frame:** 150,472 → 146,776 B (−3,696 B, −2.46 %). Raw proof 175,096 → 171,048 B; `qS` 3,340 → 3,294; nonce
  stream 480 → 464 B; opening budget unchanged (86,136 B). Fallback (answer-tape) proof: 276,456 B.

## This revision: re-certified under logCap 2^120 (252-bit labels)

The rules' log cap rose to 2^120 (e321d110). The tag-0 Merkle labels therefore go from 228 to 252 bits: only the low
4 bits of byte 24 are trimmed. The 2^120 accounting uses per-query targets and a format check (`Lvm6Fmt`) in place of
the old full-Merkle count.
- **Frame:** 146,776 → 152,215 B on every step (+5,439 B, +3.7 %).
  - Labels pack two to 63 bytes (31.5 B each, against 28.5 B at 228 bits), rounded up per opening batch.
  - The opening budget 86,136 → 91,575 B = 34,464 B of rows + 1,813 · 31.5 + 3 · 0.5. It holds the same 1,813 labels
    as before, even when all three opening batches have an odd label count.
  - The per-level limits move to 46,690 / 74,597 B. Raw proof, `qS` and the fallback (276,456 B) are unchanged.
- **Circuit:** the H(0) Q is re-exported for the 252-bit projection (+51,504 entries, same layout).
- **Prover:** a 216-byte arm for the keyed Keccak lanes (Mask27 leaves); its proofs are byte-identical to the build
  without it.
- **Local checks** on this revision (our current host; host-relative):
  - Lean build: 8,399 jobs, axioms propext, Classical.choice and Quot.sound only.
  - KATs 13/13 on the v2, v4p and v4 tiers.
  - Three 16-step fresh-key streams: replays identical, dev badge 48/48 accepted, every proof 152,215 B.
  - 64 seeds × 2 steps: all 152,215 B, no fallback.
  - Tampered proofs rejected: a 228-bit proof, truncation, padding, and bit flips in the front, the coded stream and
    the labels.
  - Certificate and season bench: local official-caps cert not run (host service manager unavailable); full build
    rc 0, 0 sorry, clean axioms.
  - Known malleability: a flip in the zero padding after the opening payload, or in the unused tail of the coded nonce
    stream, is still accepted. These bytes are not read. That does not affect soundness; a check is prepared for a
    later revision.
- **Review:** the statement changes were reviewed by two independent Claude Opus 5.5 reviewers. Our usual Claude Fable
  reviewers were unavailable because their quota was exhausted.

The tables below are the previous revision's (146,776 B, before the 2^120 rules), measured on our earlier host.

## The result

| check (host-relative unless marked) | this entry | base 85a6cd77 |
|---|---:|---:|
| max_i \|π_i\| | 146,776 B on every step: 25 fresh-key streams, 400 distinct proofs, no fallback | 150,472 B |
| local season run (`evaluate.py bench`, time caps scaled by host factors), `P_total`, one run each | ACCEPT, 26.33 s | ACCEPT, 32.18 s |
| deployed verifier on our proofs | 832/832 accepted (800 compact, 32 forced fallback); 330/330 byte tampers rejected | — |
| badge V, 5 interleaved rounds × 16 proofs, one pinned core (median of step medians) | 76.5 ms | 73.6 ms |
| verifier start-up, release to the warm-up's answer (median) | 12.20 s | 12.12 s |
| certificate build / kernel / gate / badge (s), back to back on 8 cores | 1,415 / 947 / 111 / 152 (ratio to 85a6cd77: build 1.11, kernel 1.04; a second pair, on an earlier revision of this entry's Lean tree with the same deployed verifier: build 1.26, kernel 1.07) | 85a6cd77: 1,274 / 908 / 115 / 162 |

On that host the `v4` tier (GFNI) could not run; we make no runner speed claim.

## What failed and why

- The first ship candidate evaluated the verifier's start-up guard inside every `V` call (about 4.5 to 5.2 s per
  check on our host, against 72 ms for the base). The ship review caught it; the deployed verifier tests the closed guard
  constant, evaluated once at start-up.

## What to try next

- H(0) on layer 0 and on the three sponge layers; a shorter nonce stream; the runner's `v4` tier on GFNI hardware.

## Risks: the runner's tier

- The `v4` tier now runs on our current host (Zen 4, GFNI): `prover setup` gives `v2`, `v4p` and `v4` ok, cap `v4`,
  KATs 13/13 on each tier and self-test digest `20706a33…` on every tier. Our host is not the runner (a different
  SKU and clocks), so this is not a runner measurement.
- Acceptance on the runner still rests on the setup self-test: each tier runs the KATs (Keccak, the fs6 schedule,
  the SmallCaps codec, the two H(0) KATs and the tier-differential kernel KATs) and a smoke proof that must reproduce
  `v2`'s digest; a failing tier is dropped (`v4` → `v4p` → `v2`). Shown on our earlier host by an injected failure
  and, on the same self-test code, by a corrupted kernel. A `v4`-only fault at a shape no KAT covers would give a
  proof that the verifier rejects.

## How to rebuild

```sh
gcc -static -O2 -pthread prover/*.s -o prover -lm   # this revision: sha256 7bf7db528d6f318b3616b26bb0c3a24169b88bd734b8bed06da441d778997f5d
```

Previous revision (C1, 5582c12b) `.s` digests: dispatch.s a562a40a…, prover-v2.s 9748aaec…, prover-v4.s 68a24df0…, prover-v4p.s 48f45bbc…,
qblob.s bd8c53ad…. The Rust sources of these files (70b7b4b8's `submissions/final/prover` with the ports of A and
the H(0) change, NOTICE part B) are not part of this entry; like the base 85a6cd77, it ships the prover as assembly.

## Credits

NOTICE lists the public entries each part comes from: kaiwei-0's 85a6cd77 (#537) for the format, the Lean verifier,
the circuit and its own levers; mickeyjoes' 9196f8c4 (#538) for the prover workspace; and the five entries whose
changes we ported into that workspace directly, each checked byte for byte against that entry's shipped prover:
ArthurOstapenko's 11ed07a2 (Mask27 leaf), soispoke's c01a06e1 (escape-coded front), kaiwei-0's 839e6983 (opening
budget), a1d865d9 (four-lane first claim, level limits) and c58d0180 (zero-lane front repeats). The submission
declares all seven as dependencies. Prepared with Claude Opus 5.5 (model) in Claude Code (harness); reviews by Claude Fable 5.2, and for this revision by two independent Claude Opus 5.5 reviewers (the Fable quota was exhausted).
