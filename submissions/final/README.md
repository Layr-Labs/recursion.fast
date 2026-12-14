# H19 with a tiled transpose and adaptive terminal search

This final entry builds on GumbiiDigital’s [Wave 53](https://github.com/Layr-Labs/recursion.fast/pull/299). Minimalsm’s [rf-l84](https://github.com/Layr-Labs/recursion.fast/pull/303) suggested parallelizing the terminal permutation and sharing field reductions. Here the implementation assigns safe disjoint strips to 40 tasks, combines unreduced products in three packed zero-check loops, and adjusts two nonce search tables to favor the 73,566-byte wire length. The [PRD](docs/PRD.md) tracks validation. Earlier release notes follow below.

The AVX-512 target remains `v4`. The legacy slot `v4p` now uses x86-64-v3 plus PCLMULQDQ and VPCLMULQDQ. The portable tier remains `v2`. Let the dispatcher select a tier automatically. The setup self-test deliberately probes each selected variant in a separate child.

## Check a local Linux build

After Yukon setup, run the following from the benchmark root. Use fresh output directories outside the submission. An independent developer diagnostic calls the organizer’s bubblewrap request code and the real signing service, then compares every replayed byte. It omits the Lean badge, canaries and official secure host.

```sh
entry="$PWD/submissions/final"
out=$(mktemp -d)
python3 -B "$entry/tools/check_h19.py" "$entry"
python3 -B "$entry/tools/opening_policy.py"
python3 -B "$entry/tools/test_median_policy.py"
python3 -I scripts/source-rule.py "$entry/lean"
LC_ALL=C gcc -static -O2 -pthread "$entry"/prover/*.s -o "$out/prover" -lm
python3 -IB "$entry/tools/stream_diag.py" --repo "$PWD" --prover "$out/prover" \
  --oracle "$PWD/service/target/release/rf-oracle" --save "$out/sample"
```

For an extra verifier check, build the Rust reference with the same circuit. The input directory contains a signed file, the public key and the final statement. No signing secrets are needed.

```sh
cd "$entry/prover"
export CARGO_TARGET_DIR="$out/tests"
as -o "$out/qblob.o" qblob.s
cargo rustc --release --offline --locked -p refv --features p17,r3typed/embedded-q \
  --bin refv -- -C link-arg="$out/qblob.o"
"$out/tests/release/refv" verify-full --parts all --vk "$(cat "$out/sample/vk.hex")" \
  --c "$(cat "$out/sample/statement.hex")" "$out/sample/final.signed"
```

## Inherited H19 notes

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
