# l8-sim: the sizing scripts behind `l8`'s shape-B payload cap and opening thresholds

These are development aids. The prover does not run them, and the Lean entry checks none of their output. The Lean
checks only the WHIR ladder itself, in `Lvm6Params17B` (`whir_ok`).

- `whir.py`: a transcription of the Lean `Params17B.whirOK` row checks, so that candidate ladders can be screened.
  `witness.py` builds the per-level witnesses.
- `ladder.py` and `cands.py`: the search that gives (b)'s level-1/2 agreement ends and grinds.
- `dist.py`: a Monte Carlo of the pruned multiproof per level. It writes `dist-L{i}.npz`.
  - `sim.rs` is the same idea in Rust: it gives the opening sizes and the expected PoW hashes of a budget policy.
- `policy.py`: the cascade and the optimal-stopping (dynamic programming) policies over sampled position sets.
- `tables.py`: generates the thresholds `T0`/`L1_T` in `r3core/src/open6.rs` (`table-b.rs`, `table-ab.rs`).
- `hypo.py`: the least cap, per grind triple, whose optimal-stopping cost stays within `l7-hplus`'s cascade at
  65,280 B (in expected grind hashes).
  - `caps.py` checks the chosen caps: (a) 64,608 for the shifted cascade; (b) 64,888 and both 64,232 for the priced
    policy, whose budget is lowered by (b)'s extra OOD grind cost.
- Inputs: `sim.rs` (`rustc -O sim.rs && ./sim N SEED OUT`) writes the sampled position sets that `policy.load` reads.
  Each script takes that file's path as its first argument.

## L9 C2 (`LVM6_B_C2`, `notes/l9-proto.md`)

- `c2.py` / `c2b.py`: C2's ladder (`A = [2,129,678, 277,378, 38,645]`, fold grinds `[10, 10, 12]`, queries `[36, 22, 16]`, query
  grinds `[21, 20, 20]`, OOD `[20, 20, 21]`, batch 19, no `maxList0`) against `whir.py`, with fresh witnesses (`wit2.py`,
  `MMAX=400`), every row's margin, the `A + 1` and grind − 1 negative controls.
- `c2cap.py FIT VAL`: the least cap (63,624) whose expected step-16 grind hashes stay within `l8`'s, the S-optimal caps at
  r = 10 / 14.7 / 20 ms per Mi, and the C2 opening tables (`table-c2.rs` → `open6.rs` `T0_C2`/`L1_T_C2`), checked on a
  held-out sample. FIT is the research sample `s1.txt` (`sim2`, 400,000 position sets per (level, queries) in `pol2.IDX` order); VAL is `sim2 400000 777 val.txt 24:36
  23:22 22:16 22:17` (`rustc -O sim2.rs`).
