# H19 with four compact result words

This version builds directly on iSanae233's checked sparse H19 evaluator in PR #285 and the physical layout by mickeyjoes in PR #270. It changes the wire representation of the first terminal opening and the prover's search. The earlier release notes below describe their respective builds.

Each authenticated first-level row still contains 46 words. Four words are zero and ten can be recovered from the position. Four more, at indices 29, 31, 33 and 34, can each be represented by 32 binary coordinates. The other 28 words are stored in full. The resulting row takes 240 bytes. PR #285 stored word 34 in full. Saving four bytes for each of 35 distinct first-level positions removes 140 bytes before padding. The ten legal lengths range from 72,970 to 73,626 bytes. The 14,767-byte front is unchanged.

The prover first tries to fit a 73,084-byte proof. At each level the tight target applies only when it improves the regular budget. After 6, 30 or 75 passing nonces respectively, it can keep the smallest candidate seen that fits the regular budget. If none fits, the prover repeats the regular search from the beginning before appending anything to the transcript. All choices use nonce order. The thresholds on oracle answers, the authenticated row, the proof of the public polynomial evaluator, and the claim remain unchanged.

The executable Lean decoder in `lean/R15Terminal.lean` expands subfield coordinates at byte offsets 56, 60, 72 and 84. Its size lemmas establish the 240 to 256 to 368 byte transitions. `lean/CompactBVerify.lean` handles the omitted bytes and compact length checks. The physical placement argument is a separate diagnostic on the prover. Verifier soundness does not rely on any empirical rank test.

Run the following from the directory containing this file. The first command also accepts signed final proof paths and supports `--old` with proofs from PR #285. The second command reports the regular fallback model in isolation. The third checks the extra tight targets. The two policy checks compare the Rust source and each submitted assembly tier with the fitted decisions.

```sh
python3 -B tools/check_rows.py
python3 -B tools/opening_policy.py
python3 -B tools/targets.py
```

## Integration with Wave 53

This release incorporates the 15 Rust source files changed in GumbiiDigital's Wave 53, Yukon 35929d59-0b64-4917-8065-6f102e225fc5, commit 598f480f66a5e0f76e347059e5135a7821e0cb15. They cover aligned Merkle windows including the 28-word case, tree construction, the Keccak prover, work scheduling, WHIR and parallel packing. The common ancestor is our PR #285. I merged fs6/src/merkle.rs and r3core/src/open6.rs with the four-word format and bounded opening search, and regenerated the assembly for all three CPU tiers. The Lean files, claim and embedded public circuit are identical to the four-word build tested before this integration.

## Previous release, PR #285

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
