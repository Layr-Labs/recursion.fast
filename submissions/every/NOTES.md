# 09447087 with a tighter opening budget: 150,472-byte frame

This entry is kaiwei-0's `09447087` (the sections below, unchanged) with a tighter opening budget, a
Pareto trade of proof bytes for prover time. The frame shrinks from 151,288 to 150,472 bytes: the
opening payload buffer from 86,952 to 86,136 bytes, the level-0 limit from 43,960 to 43,460 bytes and the
levels-0+1 limit from 70,784 to 70,130 bytes (level 2 keeps the remainder). The prover grinds each WHIR
level for the least passing nonce whose opening fits its share, so a tighter budget only costs extra
grinding draws: locally the three grinding phases took +0.074 s per 16-step stream (+1.5%; interleaved,
same leaf data and keys, phase times as the prover reports them). Every proof kept the compact format.

Changed: 28 immediates per prover tier (`151288/151287/151289`, `86952/86953`, `43960`, `70784`);
`SmallCapsDense.packedBytes` and its five literal restatements in `SmallCapsCaps`,
`SmallCapsExtractWords` (2), `SmallCapsFrontValue`, `SmallCapsHeaderTape`; `wire/layout.inc`'s
`PROOF_BYTES`. Nothing else: protocol, ladder, circuit, claim, front codec, kernels and Lean proofs are
09447087's.

---

# Our max-proof-size entry eeffa34c with the per-step prover kernels of iSanae233's final-proof-size entry cca9af7f (prover only; proofs unchanged)

The data tree's first GKR claim is weighted over the four digest lanes only. Under that claim, the last three position rounds of the tree's first layer are vacuous: the verifier fixes their coordinates to zero, and the prover computes that layer's table on 320 of its 1,600 positions. The WHIR query ladder of the first two levels goes from 74 queries at 19 grinding bits to 75 at 17 (level 0) and from 45 at 18 to 46 at 16 (level 1). The opening budget becomes 86,952 bytes, with level limits of 43,960 and 70,784 bytes. The compact front stores one zero word in place of the 60 words that are zero for an honest prover: the 42 words of the 21 zero-weight lanes and the 18 words of the vacuous rounds. The other 59 are decoded as repeats of it with the front's existing repeat segment, so the front is 64,336 bytes and every proof 151,288 bytes. If those words are not zero, the front refuses them and the prover writes the answer-tape format instead. The circuit data, its layout and the class tables are regenerated for the combined circuit. `claim.json` is unchanged. The prover's .s files are compiled from Rust. This entry differs from eeffa34c only in `prover/prover-v2.s`, `prover-v4.s` and `prover-v4p.s`: the per-step Keccak, GKR product, skip-pass and opening-fold kernels of iSanae233's final-proof-size entry cca9af7f (not its terminal search or transcript changes) are ported into the same Rust workspace. They do not change the transcript; the proofs are byte-identical to eeffa34c's on the inputs tested. NOTICE lists the public entries each part comes from. The LICENSE files are those that the Lean sources and the vendored leanVM crates cite.
