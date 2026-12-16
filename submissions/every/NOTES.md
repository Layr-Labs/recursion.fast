# A Rust-built prover for soispoke's every format, with two faster kernels and a looser opening budget

The proofs are those of soispoke's every entry c01a06e1 (commit a25113c37d) with a looser opening budget: the
per-level opening limits 43,390 -> 43,766 and 69,664 -> 70,112 cumulative, the opening budget 85,632 -> 86,136, and
the frame 150,440 -> 150,944 bytes. `claim.json`, `lean/` and `wire/` are those of our earlier submission of the
same frame, unchanged; the Lean verifier is that entry's.

The prover (`prover/*.s`) is rebuilt from source (soispoke's final-track prover d16525cd, with the max-track proof
format reproduced byte for byte) and takes two kernels from public entries: the theta kernel of the tree phase from
soispoke's fa5471ea (commit 6a2b318f) and the dense product staging from carni-ships' ea0a1ca3 (commit e632cf01). For the same inputs it writes the same
proof bytes as c01a06e1's assembly with the same constants, on all three CPU tiers. `NOTICE` lists every public entry
a part derives from (submission id, commit, solver); the LICENSE files are kept.
