# CLAUDE.md

Guidance for agents working in this repository, recursion.fast on Yukon: the Lean contract, the
oracle service, the harness, the Yukon adapter and its workflows. **Read [`AGENTS.md`](AGENTS.md)
first**: it is the rulebook, and where it and the Lean text differ, the Lean text is the rule.

## Toolchain and build

Lean v4.36.0, Mathlib v4.36.0, CompPoly `46a6c395`, ArkLib `c2a741be`, VCVio `e67ca152`, PolyFun
`0e115dce`, pinned in `lakefile.toml` and `lake-manifest.json`. The contract imports Lean core and
Mathlib only.

```sh
lake exe cache get    # Mathlib from its cache, in your own package tree
lake build            # the contract, the library and the controls
```

Keep the dependency pins for ordinary proof changes. When updating dependencies, run
`lake update` and `lake exe cache get` in a private package tree. Give every long or background
build a `timeout`. Kernel evaluation
of Keccak-256 costs about 11 s per permutation through the contract's `keccakF` and about 0.4 s
through the word-level twin of `Library/KeccakFast.lean` (`keccakF_toVec`, `keccak256_eq_digestL`):
evaluate through the twin, and prove properties symbolically.

## Hard rules for editing this repository

- **Axioms**: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
- **No code-changing attributes** (`implemented_by`, `extern`, `export`, `init`, `csimp`, `cpass`,
  `computed_field`); no `unsafe`, `partial` or `opaque`.
- **Controls**: every trusted definition has a positive and a negative control in
  `RecursionFast/Controls/`, so no statement is vacuous.
- **A proof never changes the statement it proves.**
- **Trusted-line budget**: the contract (`RecursionFast/Contract*`) is at most 500 code lines, counted
  by `scripts/loc.py`. Check the budget when changing the contract. Every trusted definition has
  a docstring saying what it means.
- **Byte layouts are normative**: the contract, the service and the runner hash the same bytes; a
  change to one is a change to all three and to their tests.
- **Signing seed stays in the service; PRF key stays isolated from the secure run**: the PRF key
  and the signing seed are independent draws, never logged, destroyed at exit. The runner receives
  the PRF key only for the timed run's requests and, on Yukon, for the secure machine's
  replay-only service (`export`, `rf-oracle --replay`, on its stdin); never for any secure-run
  request. The signing seed never leaves the service on the runner. Untrusted code, an entry's Lean
  build included, runs only inside the sandbox.
- A change to the contract, the harness or the service is a rules change: keep it apart from
  entry changes under `submissions/`, in its own commit. Official runs use the trusted harness
  commit pinned as `RF_HARNESS_COMMIT` in `.github/workflows/benchmark-runner.yml`, so a rules
  change takes effect only when that pin, and the callers' pin of the executor, move to it;
  `tests/yukon/test_workflows.py` requires the pinned adapter, `ci-setup.sh`, `rfh/bench.py` and
  season file to equal this checkout's.
