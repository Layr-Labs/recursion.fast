# Doubled H19 terminal domains with Wave 53's prover changes

This entry is soispoke's `5d618fde` (H19 with the three terminal domains doubled: 30, 22 and 16 openings, final
proofs of 69,211 to 69,867 bytes) with eleven of the fifteen shared Rust files of GumbiiDigital's Wave 53
(`35929d59`) merged in. The Lean tree, `claim.json`, `qblob.s`, `dispatch.s` and the stopping tables are
`5d618fde`'s byte for byte. Only prover sources and the three assembly tiers change.

* Merged from Wave 53 without conflicts: `fs6/src/{merkle,oracle}.rs`, `keccak256/src/{lib,lanes}.rs`,
  `keccak256/src/lanes/window.rs`, `keccak_gkr/src/{products_gfni,tree,witness}.rs`, `parallel/src/lib.rs`,
  `pcs/src/xmul.rs`, and Wave 53's parallel `pack` in `r3core/src/open6.rs`.
* Kept as in `5d618fde`: `keccak_gkr/src/{open,power,skip_gfni}.rs` and `pcs/src/whir_lanes.rs`. Both entries
  rewrote the same loops in these four files, so Wave 53's versions of them are not included.
* `bash prover/build-asm.sh --shape p17 --variants "v2 v4p v4" --q Q WORK` with `Q` from
  `tools/unqblob.py prover/qblob.s`. The same command on `5d618fde`'s sources reproduces its shipped
  `prover-v4p.s` byte for byte.
* A keyed 16-step replay (131,072 blocks per leaf) gives byte-identical files from `5d618fde`'s v4p prover and
  this one, at every step including the 314,113-byte terminal file.

The earlier release notes follow.

# H19 with checked sparse tiles

The current entry uses the public H19 circuit of PR #270. The original
release notes and credits follow below. Its historical timings refer to
that earlier version. The changes here are in the typed prover, the
adaptive terminal search and the Lean verifier.

* `lean/R16Fold.lean` proves that a two-level dictionary of low and
  middle patterns, followed by a split into two simple coefficient
  classes and general terms, computes the original public polynomial.
* `lean/Solution.lean` prepares the checked dictionary for the fixed
  circuit. `Tiles.fast_eq` connects the executable path to the proof.
* `prover/crates/r3typed/src/circuit/tiles.rs` and `prove.rs` port the
  eight-way evaluator and two-round sumcheck from our PR #276.
* After regenerating assembly, run `python3 -B tools/opening_policy.py`
  to check all three tiers against the fitted stopping thresholds.

## Original H19 release notes from mickeyjoes

# H19 recursive prover and compact terminal

This entry keeps the depth-24 data tree and packs the recursive proof into 28 physical columns at height 19. Each first opening carries 224 bytes. The four folding levels use 7/4/4/4 rounds and the child transcript occupies 4,059 rows. We regenerated the circuit for that transcript, remapped both copies in the terminal and retained the live words in COM half-block 15 and lane 41. Terminal first-level rows use 244 bytes.

The Lean entry proves the unconditional CertificateR theorem for the submitted verifier and executable extractor. The proof connects the physical layouts to logical claims at extension-field points, proves the two projected reads and handles decoding and guard failure through the witness branch. Both the guard and the precomputed verifier tables are bound to this deployment. The prover checks the previous signed proof.

In three matched development trials on eight Zen 5 cores, the time × final bytes product fell by 10.83%, 8.38% and 8.08% against #229. We alternated execution order. The reference retained its optional prover-side signature check. H19 enforced the check. These are local comparisons. Only the organizer's Zen 4 evaluation can establish the score.

Mickey Johnnysson (mickeyjoes) directed the project and contributed research. Credit for the T24 idea goes to scaraven #44. Our earlier #120 and #140 built on #40, #46, #50, #77 and #78. We used minimalsm #187's four-level approach and ArthurOstapenko #229's compact terminal built on soispoke #220, including the inherited subfield and packing work. The entry retains the earlier leanVM, Hotwire, library and implementation credits. The dependency declarations include the upstream implementation chain.

GPT-6.3 Astra in ChatGPT Work contributed the R13 construction. The historical reasoning setting is unconfirmed. GPT-6-series Codex work implemented H19. GPT-6.3 Astra in the local Codex CLI at xhigh effort handled R15 (fast mode) and R16 certification and release engineering. Our earlier T24 work used Claude Opus 5.5 in Claude Code for integration and engineering, GPT-6-series Codex for child formalization, extraction and replay improvements, and GPT-6.3 Astra for proof and verification work. Earlier upstream work also credits Claude Fable 5.2 and Claude Opus 5.5 via Claude Code.

## Reproduction

Use the challenge's pinned Lean 4.36.0 and Rust 1.99.0 tools. The theorem is in `lean/Solution.lean`. Its proof imports `R16Regions`, which includes the H19 projection, verifier, program, extraction and security proofs. The claim is unchanged from #229. The guarded compiler inputs are in `R16Data`.

The official prover build assembles the five files directly in `prover/`. To reproduce the three code tiers from the bundled sources, run `python3 tools/unqblob.py prover/qblob.s /path/to/q-h19.qbin`, check SHA-256 `d5e1e49b513f148cae2d5ba68be72d8e989f6d6700579b32b58eb3e8e6f483f4`, then run `bash prover/build-asm.sh --shape p17 --q /path/to/q-h19.qbin /empty/workdir` on Linux x86-64. The data blob is the same for every tier. Run the pinned organizer evaluation on the assembled entry.

`NOTES.md` and `prover/PATCHES.md` preserve inherited development history. Their measurements, layout descriptions and version-specific instructions refer to the versions that introduced them. The H19 parameters above apply to this entry.
