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
