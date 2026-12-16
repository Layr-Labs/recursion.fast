# Tighter opening budget: 149,636-byte frame (on kaiwei-0's 85a6cd77)

This entry is kaiwei-0's `85a6cd77` (the section below) with a tighter opening budget, a Pareto trade of
proof bytes for prover time. The compact frame shrinks from 150,472 to 149,636 bytes: the opening
payload buffer from 86,136 to 85,300 bytes, the level-0 limit from 43,766 to 43,250 bytes and the
levels-0+1 limit from 70,112 to 69,420 bytes (level 2 keeps the remainder of the buffer). The prover
grinds each WHIR level for the least passing nonce whose opening fits its share, so a tighter budget
costs extra grinding draws only; locally the 16-step stream took about 2.0% longer (interleaved A/B,
4.821 s -> 4.920 s). The split was chosen by simulating each level's opening size with the prover's own
scoring rule (calibrated to the draw counts published for `839e6983`) and confirmed by measurement:
cutting only the total (level 2's share) makes level 2's low-variance opening the bottleneck and costs
far more (+10% at 150,000 bytes, answer-tape fallbacks at 149,500).

Changed: 28 immediates per prover tier (`150472/150471/150473`, `86136/86137`, `43766`, `70112`);
`SmallCapsDense.packedBytes` and its five literal restatements in `SmallCapsCaps`,
`SmallCapsExtractWords` (2), `SmallCapsFrontValue`, `SmallCapsHeaderTape`; `wire/layout.inc`'s
`PROOF_BYTES`. Nothing else: protocol, circuit, claim, front codec and Lean proofs are the base's.

---

# soispoke's every entry (c01a06e1) with a four-lane first claim and vacuous lane rounds in the data tree, and honest-zero words left out of the front, at a 150,472-byte frame

The data tree's first GKR claim is weighted over the four digest lanes only, not all 25 lanes of the Keccak state (as in our entries a1d865d9 and c58d0180). Because that weight sits on lanes 0 to 3, the last three position rounds of the tree's first GKR layer (lane bits 2 to 4) are made vacuous: the verifier reads their messages and fixes their coordinates to zero, and the prover computes that layer's table on 320 of its 1,600 positions. This changes operand entries of the recursion circuit (entry count and layout unchanged), 24 Lean modules (fifteen for the claim and the vacuous rounds, nine class-table modules re-encoded for the changed circuit), and the prover's first tree layer. Two kinds of front words are zero for an honest prover: the 42 words of the 21 zero-weight output lanes and the 18 words of the three vacuous rounds' messages. The compact front stores the first of them once and decodes the other 59 as repeats of it, using the front's existing repeat segment (c58d0180 does this for the 42 lane words). The front shrinks from 64,808 to 64,336 bytes and every proof from 150,944 to 150,472 bytes. The opening budget (86,136 bytes) is unchanged. Seven SmallCaps Lean modules carry the new segment table and lengths. If a prover's values of these words are not zero, the front refuses them and the prover writes the answer-tape format instead. The prover's .s files are compiled from Rust. NOTICE lists the public entries each part comes from. The LICENSE files are those that the Lean sources and the vendored leanVM crates cite.
