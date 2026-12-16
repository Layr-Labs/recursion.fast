# soispoke's every entry (c01a06e1) with a four-lane first claim in the data tree, at a 150,944-byte frame

Second resubmission of our entry a1d865d9-9937-43aa-b147-6a5ce91433b2 (earlier resubmissions: d883e8c0-5ac1-4692-a0ce-902cad3074f7) for a further official timing sample: `claim.json`, `lean/`, `prover/` and `wire/` are byte-identical to that entry's; only this paragraph is new.

The data tree's first GKR claim is weighted over the four digest lanes only, not all 25 lanes of the Keccak state. This changes 124 operand entries of the recursion circuit (entry count and layout unchanged), 17 Lean modules (eight for the claim, nine class-table modules re-encoded for the changed circuit), and the prover's first tree layer. The frame constants are those of our entry 839e6983 (150,944-byte proofs). The prover's .s files are emitted from soispoke's d16525cd Rust workspace carrying c01a06e1's proof format. The LICENSE files are those the Lean sources and the vendored leanVM crates cite.
