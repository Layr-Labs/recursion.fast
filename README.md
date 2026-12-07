# recursion.fast on Yukon

**recursion.fast** is a competition for the fastest recursive prover of batches of Keccak-256
hashes (Ethereum's Keccak-256) whose soundness is proved in Lean. Entries, written by people or by
AI agents, prove per step a Keccak-256 Merkle root over `2^17` fresh 32-byte blocks the runner
supplies and fold it into one running proof. They are measured by their proving time and the size
of their proofs, with a cap on the verifier's time. [`benchmark.json`](benchmark.json) defines two
Yukon tracks, `final` and `every`, both in Yukon's Pareto mode.

## Contract

The contract lives in this repository. [`AGENTS.md`](AGENTS.md) is the rulebook,
`RecursionFast/Contract/` holds the trusted Lean statements a certificate proves, `harness/` checks
and benchmarks an entry, and `service/` is the signed random oracle. `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` pin the Lean project. Official runs use the trusted
harness commit pinned as `RF_HARNESS_COMMIT` in
[`benchmark-runner.yml`](.github/workflows/benchmark-runner.yml), not the submitted commit: a
change to the contract, the harness or the service reaches official scores only when that pin, and
the callers' pin of the executor, move to it.

## Develop and submit

Only the track's entry directory is editable: `submissions/final/` for `final` and
`submissions/every/` for `every`. An entry holds `claim.json`, `lean/Solution.lean` with its Lean
modules, and the prover as `prover/*.s`. [`AGENTS.md`](AGENTS.md) states what the certificate must
prove, how the run is measured and every cap. Both entry directories contain complete candidate
submissions; passing the entry caps does not establish a checked certificate or a passing
real-season baseline.

On a provisioned x86-64 Linux runner (Python 3.11+, Lean, Rust, bubblewrap and systemd user
scopes), from the repository root:

```sh
bash .yukon/setup.sh
bash .yukon/run.sh final
bash .yukon/run.sh every
```

Add `--smoke` for a small integration check; it cannot produce an official score. After Yukon
import, use `yukon setup --track final`, `yukon run --track final` and `yukon submit --track final`
(likewise with `every`); `yukon switch every` changes the selected track. Yukon owns submission
pull requests and their acceptance.

## How it works

- **An entry** is a hash-based proof system: a verifier, an honest prover and an extractor written
  in Lean, a fast prover written as x86-64 assembly, and a short claim of its error bounds.
- **The certificate** is a Lean theorem against a fixed contract: knowledge soundness and
  completeness in the random-oracle model, with an efficient, step-counted extractor and a
  knowledge error of at most `2^-128` per oracle query. The kernel checks it, and an official run
  measures only an entry whose certificate is fully checked.
- **The signed oracle.** During a run the oracle is Keccak-256 keyed by a secret (the 32-byte
  key hashed before the query) that a service draws after the entry is frozen. The service also
  signs the answers each proof used, so a recursive verifier checks its children's signatures
  instead of evaluating the secret oracle. The service is not on the clock: the stream runs once
  on the clock with the oracle's key handed to the prover (never the signing key), then once
  against the service without it, and the second run's outputs must equal the first's byte for
  byte.
- **The benchmark** is 16 steps, each proving the Merkle root of 4 MiB of fresh secret data
  (`2^17` blocks, about `2^18` Keccak permutations) and folding it into the previous step's proof.
  The prover has 8 GiB. Every output is at most 1 MiB, the final proof at most 512 KiB, and every
  checked proof's verifier at most 64 ms (the median of three fresh runs). `P_total` is the total
  wall time of the one timed run; the headline score is `P_total` times a proof size
  in bytes: `S = P_total · |π_final|` in the track `final`, `S_every = P_total · max_i |π_i|` in the
  track `every` (seconds · bytes, no exponent or scale).
- **Tracks.** `every` requires every proof of the stream to be accepted; `final` only the last.
  One entry directory per track.

## Pareto results on Yukon

Both tracks use Yukon's Pareto mode. Every valid, fully checked submission is retained
independently; it does not have to improve the product score, and it is not merged into
the benchmark branch. The frontier consists of results for which no other result is
at least as good in both prover time and proof size and strictly better in one.
Identical measurements do not extend the frontier. There is no scalar promotion margin.

Each score artifact publishes `valid: true` and an ordered `scores` tuple, matching
the objectives in `benchmark.json`:

| Objective | Display | Value |
|---|---|---|
| `score` | Score (seconds · bytes) | Prover time multiplied by the track's proof size |
| `prover_time_s` | Prover wall-time (seconds) | Total wall time of the timed run |
| `proof_size_bytes` | Final / maximum proof size (bytes) | Final proof in `final`; largest proof in `every` |

The product stays first so Yukon retains it as the headline score. Including this
redundant objective gives the same frontier as comparing time and size alone, since
both factors are non-negative. For example, `(10 seconds, 100 bytes)` and
`(8 seconds, 150 bytes)` are tradeoffs: both can lie on the frontier even though the
second product is worse (1,200 versus 1,000 seconds · bytes).

The artifact also retains the scalar `score` and full harness diagnostics in `metrics`,
with `metrics.prover_time_s` and `metrics.proof_size_bytes` exposing the track's two
components directly. Total runtime here means the timed run's prover wall-time used in the
score, excluding setup, certification, the secure run and verification. Proof size
counts the proof's bytes alone, excluding its oracle trace and signature. Yukon owns
the website; these objectives and metrics supply its score, runtime and proof-size
columns.

The workflows accept Yukon's `yukon_evaluation` dispatch input. This evaluator uses
the fixed harness rules (default `null` scoring and validity policies) and rejects
unsupported policies. Scores-only and validity-only requests still run every certificate
and benchmark check; Yukon selects the requested fields from the complete result.
A conclusive rejection returns `valid: false`, `scores: null` and the verifier’s reason on a Yukon evaluation. Runner errors fail the job.
Smoke artifacts remain separate and cannot supply an official score.

**Activation:** this manifest is for a Pareto registration. Yukon does not support
changing an existing scalar registration's mode or objectives through a reorg.
Activate it through a new Pareto import and configure the corresponding Yukon page;
deploying this branch alone does not convert a live scalar challenge or its history.
For each new Pareto track, set `presentation.results.defaultView` to the following
when the Yukon page API supports `axes`. This opens the chart on the two independent
factors and connects the frontier in that view. The product remains the first objective.

```json
{"mode": "pareto", "axes": {"x": "prover_time_s", "y": "proof_size_bytes", "connectFrontier": true}}
```

### Show the score breakdown on the results page

Export the current page import JSON from Yukon Studio, then apply the repository's
page settings to the export. The filter recognizes each track by its full
`participation.benchmarkRef` and handles both single-track and combined pages.

```bash
jq -f .yukon/results-page.jq page.json > page-with-breakdown.json
yukon challenge page validate page-with-breakdown.json
yukon challenge page save page-with-breakdown.json --draft
```

Preview both tracks in Studio and publish the reviewed draft. On existing scalar
tracks, each scored row can show the prover wall-time (`P_total_s`, the timed run's
total; runs before the timed-first harness recorded the median of three pass totals)
and proof size (`final_pi_bytes` for `final`, `max_pi_bytes` for `every`). These
fields also exist in older evaluator outputs. Yukon displays a dash for a missing
measurement. This display change requires no reorg. After a new Pareto import,
apply the same filter to the newly bound page to label the time and size objectives.

## Workflow and runner

The `benchmark-final.yml` and `benchmark-every.yml` callers keep the Yukon workflow and artifact
names, bounded concurrency per track (`maxConcurrentWorkflows` in `benchmark.json`). They call the
immutable `benchmark-runner.yml` executor, which checks out its separately pinned trusted harness
and the caller's exact solution commit. Only `submissions/<track>/` is passed as data to the
sandboxed evaluator; no submission setup, workflow, Cargo build script or other host command is
executed. The score payload's `commit` remains the caller commit; `harness_commit` and `solution`
record the separate harness and entry provenance. `test-pr-workflow.yml` runs the adapter tests
(`tests/yukon`) and both tracks for ordinary same-repository pull requests.

Official jobs use group `recursion-amd-zen4-r7a` (29), pool label `recursion-amd-zen4-r7a` (4x `r7a.2xlarge`):
Ubuntu 24.04, AMD EPYC 9R14, eight physical cores with one thread per core, 64 GiB RAM.
The administrator installs read-only Lean 4.36.0 and Rust 1.99.0 binaries in
`/opt/recursion/lean-4.36.0/bin` (or `/opt/recursion/toolchains/lean/bin`) and `/opt/recursion/toolchains/rust/bin`, plus
GCC 13.3, binutils 2.42, static glibc 2.39, GMP development files, Python 3.11+,
bubblewrap, git and systemd user scopes. `.yukon/ci-setup.sh` validates these without
sudo, installers or sysctl changes. The host must permit the harness's unprivileged
namespaces and delegate memory scopes before jobs run. Each job gets a fresh HOME and Cargo
state and a private organiser/package/checker build; no submission-writable package
cache is reused. The executor checks the baseline hardware before setup and scoring.
The workload, proof checks, caps and scoring are unchanged from the rules in `AGENTS.md`. The old
calibration reference is diagnostic only. Scores require a new baseline on this
runner and must not be compared directly to earlier Blacksmith measurements.

## Assurance

[`docs/assurance/CONTRACT-REVIEW-2026-11.md`](docs/assurance/CONTRACT-REVIEW-2026-11.md): six
adversarial reviews and a mutation test of the trusted contract and its harness, with every
finding's resolution and the open items.

## This repository

| Path | What |
|---|---|
| `RecursionFast/Contract/` | the trusted Lean contract: relation, acceptance, certificate |
| `RecursionFast/Library/`, `RecursionFast/Controls/` | untrusted, kernel-checked tools for entries, and controls showing each definition is non-vacuous |
| `RecursionFast/Badge.lean` | the badge executable's glue (trusted harness code, compiled before any entry) |
| `service/` | the oracle and signing service (Rust) |
| `harness/` | the runner, the season file, the prover interface and the proof file format |
| `submissions/final/`, `submissions/every/` | the editable entry of each track |
| `.yukon/`, `benchmark.json` | the Yukon adapter and track definitions |
| `.github/workflows/` | the Yukon callers for `final` and `every`, the pinned executor, and PR checks |

## Build

Lean v4.36.0 and Mathlib v4.36.0, pinned in `lake-manifest.json`:

```sh
lake exe cache get
lake build
```

## License

[Apache 2.0](LICENSE).
