# recursion.fast on Yukon

**recursion.fast** is a competition for the fastest recursive prover of batches of Keccak-256
hashes (Ethereum's Keccak-256) whose soundness is proved in Lean. Entries, written by people or by
AI agents, prove per step a Keccak-256 Merkle root over `2^17` fresh 32-byte blocks the runner
supplies and fold it into one running proof. They are measured by their proving time and the size
of their proofs, with a cap on the verifier's time. [`benchmark.json`](benchmark.json) defines two
Yukon tracks, `final-proof-size` and `max-proof-size`, both in Yukon's Pareto mode.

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

Only the track's entry directory is editable: `submissions/final/` for `final-proof-size` and
`submissions/every/` for `max-proof-size`. An entry holds `claim.json`, `lean/Solution.lean` with its Lean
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
import, use `yukon setup --track final-proof-size`, `yukon run --track final-proof-size` and
`yukon submit --track final-proof-size` (likewise with `max-proof-size`);
`yukon switch max-proof-size` changes the selected track. Yukon owns submission pull requests and
their acceptance.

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
  The prover has 8 GiB. Every output, the final proof included, is at most 1 MiB, and every
  checked proof's verifier at most 64 ms (the median of three fresh runs). `P_total` is the total
  wall time of the one timed run; the headline score is `P_total` times a proof size
  in bytes: `S = P_total · |π_final|` in `final-proof-size` (`final`), `S_every = P_total · max_i |π_i|`
  in `max-proof-size` (`every`) (seconds · bytes, no exponent or scale).
- **Tracks.** `max-proof-size` (`every`) requires every proof of the stream to be accepted;
  `final-proof-size` (`final`) only the last. One entry directory per track. In the space–time
  score, `final-proof-size` prices the **final proof size** (`|π_final|`) and `max-proof-size`
  prices the **max proof size** (`max_i |π_i|`, the largest proof of the stream). The Yukon track
  names are `final-proof-size` and `max-proof-size`; the repository entry directories
  (`submissions/final/`, `submissions/every/`), workflows (`benchmark-final.yml`,
  `benchmark-every.yml`), and internal score fields keep their short `final` and `every`
  identifiers. The results page (`.yukon/results-page.jq`) labels the size readout "Final proof
  size" and "Maximum proof size".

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
| `proof_size_bytes` | Final / maximum proof size (bytes) | Final proof in `final-proof-size` (`final`); largest proof in `max-proof-size` (`every`) |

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

Official jobs use group `recursion-amd-zen4-r7a` (29), pool label `recursion-amd-zen4-r7a` (3x `r7a.2xlarge` paired 1:1 with `r7a.4xlarge` secure machines):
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

### The secure machine

The untimed work, the certificate job (the entry's Lean build within `build_s`, the kernels, the
gate and the badge build) and the secure run's requests and their oracle service, runs on a second
machine, the secure machine (`AGENTS.md` §5, §6), so that nothing the timed run leaves on the
runner, where its requests hold the oracle's key, reaches them, and so that the Lean build has a
larger machine. The secure run's service there is the runner's build of `rf-oracle`, copied there
and started replay-only (`--replay`): it is loaded over SSH with the oracle's key, the public key
and the timed run's signatures, and has no signing seed, which never leaves the runner's service.
The runner drives it over SSH; it is not a GitHub runner. The administrator provisions:

1. **The secure machine**: a separate instance, dedicated to this runner (which runs one job at a
   time) and running nothing else (each job's first step there stops every `rf-*` unit of `rf`'s
   user manager, what a cut-off session left running, and removes the working directories). Its
   CPU is the runner's: AMD EPYC 9R14 (Zen 4) with the same `/proc/cpuinfo` vendor, family, model
   and flags (the same instance family, `r7a`), one thread per core; at least the runner's 8 cores
   and 64 GiB, recommended `r7a.4xlarge` (16 cores, 128 GiB): secure requests start with 8 CPUs as
   their affinity and have the same memory caps (`AGENTS.md` §6 has what still shows the larger
   machine), the rest is for the certificate job. Do not go larger before measuring: the entry's
   Lean build uses every core within the same 12 GiB cap, and its memory grows with the core
   count. Its image is the runner's: Ubuntu 24.04 with the same kernel, KSM off,
   the same transparent-huge-page settings, the same read-only toolchains (`/opt/recursion`: Lean
   4.36.0, Rust 1.99.0; GCC 13.3, binutils 2.42, static glibc 2.39, GMP development files, which
   each job checks there as `.yukon/ci-setup.sh` does here), Python 3.11+, git, GNU tar,
   util-linux (`choom`, `prlimit`), bubblewrap with unprivileged user namespaces allowed, systemd
   (`systemd-run`, `systemctl`, `loginctl`) with delegated memory scopes, and its own
   `/etc/machine-id` (regenerate it if the disk was cloned from the runner's: the check refuses a
   machine with the runner's boot or machine id; whether the two share a physical host is the
   provider's). An unprivileged user (say `rf`) that lingers (`loginctl enable-linger rf`, which
   the check requires): its systemd user manager then runs without a login, so
   `systemd-run --user --scope` works in an SSH session, and logind keeps its files between
   sessions. **Disk**: at least 50 GiB free in `rf`'s home for each job's directory
   (`~/rf-cert.*`: the checkout, its package tree with Mathlib's cache, the organiser and entry
   builds, the proof checkers), and `/dev/shm` a tmpfs, not `noexec`, with room for twice the
   setup (8 GiB) beside the prover's 8 GiB; both are removed after each job.
2. **Its SSH server**: key authentication for `rf` (no forwarding is used: `DisableForwarding`
   may be set); `rf`'s login shell is a POSIX shell (`/bin/sh` or bash: the runner's commands use
   `$(…)`, `&&`, `2>/dev/null` and globs) and prints nothing for a non-interactive command. In
   `~rf/.ssh/authorized_keys`: `from="<runner address>",restrict ssh-ed25519 AAAA… recursion-secure`.
3. **The network**: the runner reaches the secure machine's SSH port 22, and nothing else reaches
   it. The secure machine reaches out, as the runner does for its own setup, to Mathlib's cache
   (`lake exe cache get`), GitHub (the proof checkers' sources, `harness/ci/build-kernels.sh`) and
   crates.io (the service's build in `.yukon/setup.sh`).
4. **On the runner**, the OpenSSH client (`ssh`) and a root-owned directory
   `/etc/recursion/secure-machine/` (mode 0755) with: `destination` (0644), one line
   `rf@<secure machine address>`; `key` (the private key of the pair above, owned by the runner's
   user, mode 0400); `known_hosts` (0644), the secure machine's host key as
   `<secure machine address> ssh-ed25519 AAAA…`, checked out of band. While the directory exists
   every evaluation on the runner uses the secure machine and is an ERROR if it cannot; without
   it, official jobs fail before setup (local runs keep their work on one machine, recorded as
   `machine.secure_machine: null`). The secure machine's address is no secret: a failure's
   message, ssh's included, can name it in the job's log and result.
5. **Check the pair** from a trusted checkout on the runner, as the runner's user, only while the
   runner runs no job (the check removes the secure machine's working directories):
   `RF_RUNNER_LABELS=recursion-amd-zen4-r7a python3 -I .yukon/benchmark.py machine`. It prints the
   runner's record and `Secure machine: {…}` after connecting with that key and host key, copying
   the harness there, trying a sandbox there, and comparing the two machines
   (CPU and flags, image, cores and memory, boot and machine ids, `rf`'s linger); any failure
   names its cause. It does not try the secure machine's toolchains, disk or network: a smoke run
   (`bash .yukon/run.sh final --smoke`, after `.yukon/setup.sh`, in the environment
   `.yukon/ci-setup.sh` gives) runs a whole certificate job and secure run there. The check (the
   CPU flags must be equal, not a superset) and then that smoke run, of the bundled 819-module
   `final` entry, are the acceptance test of the chosen size. Keep the two machines on the same
   kernel release (it is compared): hold unattended kernel upgrades on both, and upgrade and
   reboot them together, else every official job is an ERROR until they match.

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
| `.github/workflows/` | the Yukon callers (`benchmark-final.yml`, `benchmark-every.yml`), the pinned executor, and PR checks |

## Build

Lean v4.36.0 and Mathlib v4.36.0, pinned in `lake-manifest.json`:

```sh
lake exe cache get
lake build
```

## License

[Apache 2.0](LICENSE).
