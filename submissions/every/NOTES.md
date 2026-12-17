# Entry 9075d179 (ours) with three prover files that add public per-step prover code

Fifth resubmission of our entry e5920766-175f-4a7c-b1d6-d0d9b0150857 (earlier resubmissions: 85075118-443b-40f6-b790-320da0098eb7, 65f26752-37ac-488c-b331-ea0b3d3bc01c, 740c18fb-e1a3-4620-8675-bb91451e102d, a465955a-c97b-40fb-ae40-e637b780c8ea) for a further official timing sample: `claim.json`, `lean/`, `prover/` and `wire/` are byte-identical to that entry's; only this paragraph is new.

This entry is our max-proof-size submission 9075d179-01cf-4d62-82a5-13ea91b2a43f with the prover files `prover/prover-v2.s`,
`prover/prover-v4.s` and `prover/prover-v4p.s` replaced by a rebuild of the same Rust workspace with five more public
prover-only changes (credits in NOTICE, item 10). Every other file, the Lean verifier, `claim.json`, `wire/`,
`prover/dispatch.s`, `prover/qblob.s` and `prover/y4iowrap.s`, is that of 9075d179, and so of fbc25d85, unchanged. The
three files write the same raw proofs as the ones they replace, so the converter, the verifier and the 150,112-byte
proofs are unchanged; only the proving time changes. The description of 9075d179 follows (where it says the three tier
files are those of 0e987f05, read: those of this rebuild, which adds item 10 to 0e987f05's).

# Entry fbc25d85 (soispoke) with the three prover tier files of our entry 0e987f05

This entry is max-proof-size submission fbc25d85-baf5-4ce9-87d5-275dc289a8c2 with the prover files `prover/prover-v2.s`,
`prover/prover-v4.s` and `prover/prover-v4p.s` replaced by those of our entry 0e987f05-fbd3-46e3-9d9f-c551733d600b, a
faster build of the same prover (the same Rust workspace with further per-step code; credits in NOTICE, items 8 and 9).
Those files write the same proof files as the ones they replace, so the file converter (`prover/y4iowrap.s`), the
shorter front (150,112-byte proofs), the Lean verifier and `claim.json` are fbc25d85's and unchanged. The rest of
fbc25d85's description follows.

fbc25d85 is built on our entry 09447087-41ab-4607-8e5c-aedb01e54039: its prover is that entry's five assembly files plus
one file that converts the two proof files of a request, and its verifier recovers 75 field elements of the proof's
front itself, so the proofs are 150,112 bytes instead of 151,288. See `NOTICE` for credits and licences.
