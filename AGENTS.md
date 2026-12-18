# recursion.fast on Yukon: the rules

This file is the rulebook for submitters, human or agent. It states what an entry is, what its
Lean certificate must prove, how it is run and measured, and what Yukon receives. **Status:
experimental release.** The rules may change; a change is a commit to this repository, and it
governs official runs once the trusted harness pin (`RF_HARNESS_COMMIT` in
[`benchmark-runner.yml`](.github/workflows/benchmark-runner.yml)) moves to it.

**On Yukon.** [`benchmark.json`](benchmark.json) defines two tracks: `final-proof-size` edits only
`submissions/final/`; `max-proof-size` edits only `submissions/every/`. See [README.md](README.md) for setup
and runs. Do not change the evaluator to make a submission pass. Official runs require a fully
checked Lean certificate and runner group `recursion-amd-zen4-r7a` (29), host label
`recursion-r7a-01`: AMD EPYC 9R14, 8 physical cores with one thread per core, 64 GiB RAM and
Ubuntu 24.04. This persistent runner uses preinstalled toolchains and unprivileged setup; smoke
runs cannot score. Both tracks use Yukon Pareto mode: valid submissions are retained
independently without a scalar improvement threshold or a merge into the benchmark branch. Each
artifact's `scores` tuple is `[score, prover_time_s, proof_size_bytes]`, all minimized: the
unchanged product score, the timed run's total in seconds, and the final proof size
(`final-proof-size` / `final`) or maximum proof size (`max-proof-size` / `every`) in bytes. The product is redundant for dominance and
remains the headline metric (§7, §8). Yukon owns submission pull requests and their acceptance
(§15). Evaluator tests are under `tests/`; run the relevant ones when changing the evaluator.

**What is binding, in order.** (1) The Lean contract, `RecursionFast/Contract/*.lean`; (2) the
season file [`harness/season.toml`](harness/season.toml) and the normative interfaces
[`harness/PROVER.md`](harness/PROVER.md), [`harness/FORMAT.md`](harness/FORMAT.md) and
[`service/PROTOCOL.md`](service/PROTOCOL.md); (3) this file. Where two disagree, the higher one is
what is checked, and the disagreement is a bug to report.

## 1. What is contested

The fastest **recursive prover for batches of Keccak-256 hashes** whose soundness is proved in
Lean. An entry is a hash-based non-interactive argument for one relation over 32-byte digests: a
leaf digest commits to a Keccak-256 Merkle root over `n` runner-supplied 32-byte blocks, a node
digest to two accepted children. The benchmark is a stream of 16 steps, each one fresh leaf: each
step proves a Merkle root over `2^17` blocks (about `2^18` permutations) and folds it into the
running proof. It is ranked in two tracks, each with its own best score: `every`, where every proof of
the stream must be accepted, and `final`, where only the last one must. The score is the timed
run's total wall time times a proof size in bytes: the final proof's in `final`, the
largest proof's in `every` (§7). The verifier is capped, not scored. Soundness is not
measured: it is a kernel-checked theorem, knowledge soundness in the random-oracle model, and the
oracle is deployed as a secret-keyed service that signs the answers each proof used (the signed
random oracle, §5). The service is not on the clock: the timed run gets the oracle's key, and a
secure run against the service, without the key, must then reproduce its outputs byte for byte
before any is checked (§6).

## 2. What an entry is

One directory (a *root*), the track's: `submissions/final/` for `final-proof-size` (`final`),
`submissions/every/` for `max-proof-size` (`every`) (`editablePaths` in
[`benchmark.json`](benchmark.json)):

| Path | What | Read by |
|---|---|---|
| `claim.json` | the declared numbers (below) | the challenge renderer |
| `lean/*.lean` | the Lean side: `V`, `P`, `E`, `ext` and the certificate; one module per file, `lean/Solution.lean` required, the module roots `Challenge` and `RFBadge*` refused (the challenge's and the badge's); subdirectories are ignored (a module there cannot be imported) | source rule, `lake build`, comparator, gate, badge |
| `prover/*.s` | the x86-64 prover as GNU assembly ([`harness/PROVER.md`](harness/PROVER.md)) | the prover build |

Everything else in the root (README, NOTES, sources the assembly was generated from) is ignored by
the evaluation and read by people. The root must hold only regular files and directories (no
symbolic links).

The root is size-capped (§9, `[entry]` of the season file), checked before anything else runs.

**`claim.json`** has exactly these keys (strict JSON: no floats, no duplicates;
[`harness/render-challenge.py`](harness/render-challenge.py)). The first recursive entry's:

```json
{"error": "15/5444517870735015415413993718908291383296", "completeness_error": "0",
 "qV": 36000, "fuel_base": 211106232532992, "fuel_per_word": 8192}
```

`error` and `completeness_error` are strings `"a"` or `"a/b"` (non-negative rationals); `qV`,
`fuel_base`, `fuel_per_word` are integers below `2^64`. They are rendered into the challenge
[`harness/challenge/Challenge.lean.in`](harness/challenge/Challenge.lean.in) as `declared : Declared`
(`ε`, `δ`, `qV`, `fuel t = fuel_base + fuel_per_word · t`).

**`lean/Solution.lean`** is the rendered challenge with its two `sorry`s filled: it defines
`RecursionFast.Challenge.submission : Submission` and proves
`RecursionFast.Challenge.certified : CertificateR declared submission`, with `declared` copied
verbatim. The comparator checks that the theorem proved is exactly the rendered one and that
`submission` is the only definition of the rendered challenge that changed. The entry's modules may
add any other declarations, instances and notations included, which the comparator does not
compare. They reach the badge's checks only through `submission`: the gate compiles the badge's
code from the kernel's terms of `submission` and of the declarations its code reaches, not from
the entry's build (§10, rule 4), so the top-level constants that code reaches are evaluated when
the badge starts (untimed, capped by `badge_start_s`) and keep their values across the checks of
one process (§6, §11). A mismatch, like any proof the
kernel rejects, makes
the result PROVISIONAL (§8), not REJECT. A minimal example, certified at errors 0 and not
competitive: the Lean half is [`tests/harness/ws-entry/`](tests/harness/ws-entry/), and the prover
half is [`harness/toy-prover/honest/prover.s`](harness/toy-prover/honest/prover.s), placed as
`prover/prover.s`. It passes the certificate and runs through the benchmark at the smoke's shape
([`harness/smoke.toml`](harness/smoke.toml)). At the season's shape it is REJECTed at step 1,
before any `V` is timed: its first output is a leaf proof that sends the leaf's data whole,
`16 + 2^22` bytes, above `pi_cap` = 1 MiB (§6). It shows the format, not a design.

## 3. The relation and acceptance

*Intuition.* A statement is a digest. A leaf statement says "I know `n` 32-byte blocks whose
Merkle root is this value" (the runner supplies the blocks and computes the root); a node
statement says "I know accepted proofs of these two children". A child is
judged by a *signed proof* `(π, tr, σ)`: the proof, the oracle answers its verifier reads (the
trace), and the service's signature on the trace. Checking a child therefore never evaluates the
secret-keyed oracle: it checks a signature and runs `V` on the trace.

- **Relation** `Rel acc` ([`Relation.lean#L157-L162`](RecursionFast/Contract/Relation.lean#L157-L162)):
  for a leaf witness `xs` (its blocks in order), `c = leafStmt (dataRoot xs) |xs|` with
  `|xs| ≤ leafCap = 2^20` blocks
  ([`#L69-L70`](RecursionFast/Contract/Relation.lean#L69-L70)), or
  `c = nodeStmt c₁ c₂` with `acc c₁ p₁` and `acc c₂ p₂`. Completeness is asked for every leaf up
  to `leafCap`, odd sizes and `n = 0` included
  ([`Certificate.lean`](RecursionFast/Contract/Certificate.lean)), though the benchmark uses one
  `n`.
- **Byte layouts** (normative; the contract, the service and the runner hash the same bytes):
  `leafItem x = Keccak-256(0x48 ‖ x)` (33 bytes, one permutation),
  `dataNode l r = Keccak-256(0x44 ‖ l ‖ r)` (65 bytes, one permutation), `dataLevel` (adjacent
  digests paired by `dataNode`, an odd last digest carried up unhashed), `dataRoot xs` (`dataLevel`
  applied `|xs|` times to the block hashes, then the first digest: the zero digest for no block,
  `leafItem x` for one), `leafStmt h n = Keccak-256(0x4C ‖ h ‖ enc64 n)`,
  `nodeStmt c₁ c₂ = Keccak-256(0x4E ‖ c₁ ‖ c₂)`, `enc64` = 8 bytes little-endian; Keccak-256 is
  Ethereum's: FIPS 202's sponge over `Keccak-f[1600]`, rate 136 bytes, padding `0x01 … 0x80` (not
  SHA3-256's `0x06`), 32-byte output ([`Hash/Keccak.lean`](RecursionFast/Contract/Hash/Keccak.lean));
  eight tags, one per hash input: `H` item, `D` data node, `L` leaf, `N` node, `T` trace, `W`, `K`,
  `M` the signature's
  ([`Relation.lean#L76-L125`](RecursionFast/Contract/Relation.lean#L76-L125)); the trace digest and
  the signature ([`Signature.lean#L18-L32`](RecursionFast/Contract/Signature.lean#L18-L32)). The
  oracle's input `k ‖ q` has no tag: the key's first byte is one of the eight tags with probability
  `8/256`, and its separation from the public domains rests on the PRF assumption (§11), not on a
  tag.
- **Acceptance** `Submission.acc S vk c p`
  ([`Certificate.lean#L102-L110`](RecursionFast/Contract/Certificate.lean#L102-L110)), in this order:
  `|π| < 2^64`; `|tr| ≤ qV`; every query in `tr` at most `queryCap = 2^20` bytes
  ([`Relation.lean#L66-L67`](RecursionFast/Contract/Relation.lean#L66-L67));
  `SigOk vk (traceDigest tr) σ` ([`Signature.lean#L105-L110`](RecursionFast/Contract/Signature.lean#L105-L110));
  and `(V vk c π).runSeq tr = some true`: `V`'s `i`-th query is answered by the `i`-th entry of
  `tr`, which must be for that query, and the trace is used up exactly
  ([`Oracle.lean#L48-L55`](RecursionFast/Contract/Oracle.lean#L48-L55)).
- `acc` is the node clause of the relation, the harness's check of every proof, and anyone's check
  later with the published `vk`. There is no proof-size cap in `acc`: the runner caps `|π|` and the
  verifier's time (§6), and the score prices the proofs' size (§7).

## 4. The certificate

*Intuition.* The entry proves, once and for all, that its verifier is knowledge-sound (from any
prover that convinces it, an efficient extractor recovers a witness) and that its honest prover
convinces it, both in the random-oracle model and **for every public key `vk`**. Every key means
the theorem's adversary may hold the signing key, so a verifier that trusts a signature cannot be
certified; only `acc` trusts signatures.

`Certificate S` ([`Certificate.lean#L112-L124`](RecursionFast/Contract/Certificate.lean#L112-L124))
has four fields, and `CertificateR declared S`
([`#L137-L142`](RecursionFast/Contract/Certificate.lean#L137-L142)) adds that the submission's
`ε`, `δ`, `qV`, `fuel` are within the declared ones and the declared fuel within the budget.

- **`secure : ∀ vk, KS (Rel (S.acc vk)) (S.V vk) S.E S.ε S.qV`**
  ([`Security.lean#L154-L166`](RecursionFast/Contract/Security.lean#L154-L166)). `V` asks at most
  `qV` queries on every input and every oracle function; and for every adversary, a query program
  asking at most `Q` queries on every oracle function and outputting `(c, π)`, with
  `Q + qV ≤ logCap`, run and then followed by `V` against one lazily sampled random oracle
  (`prob`, [`#L144-L152`](RecursionFast/Contract/Security.lean#L144-L152)), the probability that
  `V` accepts on the final query log while `E c π log` returns no witness of the relation is at most
  `(Q + qV) · ε`. The extractor reads the final log, the verifier's answers included (how this
  relates to the textbook notion: §12). The adversary is computationally unbounded, bounded only in
  queries.
- **`complete : ∀ vk, CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) S.δ`**
  ([`Security.lean#L168-L172`](RecursionFast/Contract/Security.lean#L168-L172)): on every statement
  and witness of the relation, `P`'s proof, produced and then verified against one random oracle,
  is rejected with probability at most `δ`. Grinding is admitted. It is required for **every**
  witness, node witnesses with any accepted children included.
- **`computes : Computes S.ext S.E S.fuel`**
  ([`Extractor.lean#L201-L209`](RecursionFast/Contract/Extractor.lean#L201-L209)): the program
  `ext` of the contract's step-counting machine
  ([`Machine.lean#L95-L131`](RecursionFast/Contract/Machine.lean#L95-L131)), on the input tape
  `extractorInput c π L` ([`Extractor.lean#L126-L129`](RecursionFast/Contract/Extractor.lean#L126-L129)),
  halts within `fuel t` steps (`t` the tape's length in words) with at most `outCap` words that
  denote `E c π L` through `decodeWit` ([`#L186-L188`](RecursionFast/Contract/Extractor.lean#L186-L188)).
  This holds for every statement, proof of at most `8 · outCap` bytes (128 MiB) and log whose
  queries are below `2^64` bytes and whose tape is at most `2^64` words. The tape and output formats
  are normative ([`#L11-L32`](RecursionFast/Contract/Extractor.lean#L11-L32)). `E` takes no `vk`.
- **`cap`**: the numbers below.

| Cap | Value | Lean |
|---|---|---|
| `ε ≤ errorCap` (knowledge error per query) | `2^-128` | [`Security.lean#L136-L137`](RecursionFast/Contract/Security.lean#L136-L137) |
| `δ ≤ completenessCap` | `2^-40` | [`Security.lean#L174-L175`](RecursionFast/Contract/Security.lean#L174-L175) |
| `qV ≤` | `2^16` | [`Certificate.lean#L123`](RecursionFast/Contract/Certificate.lean#L123) |
| `fuel t ≤ extractorBudget t` | `2^48 + 2^16 · t` | [`Extractor.lean#L192-L193`](RecursionFast/Contract/Extractor.lean#L192-L193) |
| `ext.body.size ≤ progCap` (statements) | `2^20` | [`Extractor.lean#L198-L199`](RecursionFast/Contract/Extractor.lean#L198-L199) |
| `logCap` (queries for which `KS` is claimed) | `2^120` | [`Security.lean#L139-L141`](RecursionFast/Contract/Security.lean#L139-L141) |
| `outCap` (extractor output words) | `2^24` | [`Extractor.lean#L195-L196`](RecursionFast/Contract/Extractor.lean#L195-L196) |
| `queryCap`, `leafCap` | `2^20` bytes, `2^20` blocks | [`Relation.lean#L66-L70`](RecursionFast/Contract/Relation.lean#L66-L70) |

**Rule change (`logCap = 2^96 → 2^120`).** `logCap` was raised from `2^96` to `2^120`, clamping down on truncated Merkle sibling labels (collision events below 248 bits can no longer be charged at `errorCap` — truncation remains possible only if your security proof accounts for collisions within the `2^-128` budget — and full 256-bit digests require per-query target counting). Pre-cutover `2^96` leaderboard entries remain visible for continuity; where modeled with the conservative full-256-bit proof-size handicap (`Δ|π| = ceil(Σ (256 − w_ℓ) / 8)` bytes, `|π|' = |π| + Δ|π|`, `S' = P_total · |π|'`), displayed sizes and scores differ from the original `2^96` runs and submission notes.

**How to prove it.** Any correct argument is accepted. The organiser library (untrusted,
kernel-checked) offers routes and parts: a potential on logs, `KState`, with its bridge
`KState.ks` to `KS` ([`Library/PaperTheorem.lean`](RecursionFast/Library/PaperTheorem.lean));
`KSTextbook.ks` (textbook soundness implies `KS` at twice the error,
[`Library/KS.lean`](RecursionFast/Library/KS.lean)); the witness-sending entry
([`Library/WitnessSending.lean`](RecursionFast/Library/WitnessSending.lean)); a certified verifier
that asks the oracle and whose extractor finds the witness in the query log, by a program of the
machine that scans the log by query within `32 · t` steps
([`Controls/MaskedLeaf.lean`](RecursionFast/Controls/MaskedLeaf.lean), `certificateR`: a 32-byte
proof masks the one block of a leaf under the answer to the statement's own query; any other proof
is witness-sending); and word-level twins
of Keccak-256 and `SigOk` proved equal to the contract's
([`Library/Fast.lean`](RecursionFast/Library/Fast.lean),
[`Library/KeccakFast.lean`](RecursionFast/Library/KeccakFast.lean)).

**A node witness must fit `outCap`.** A leaf witness of `n` blocks takes `2 + 4n` output words
(at most `2^22 + 2` at `leafCap`). A child's signed file of `f` bytes with `m` trace entries
takes at most `(f + 7(m + 1))/8` words of output; with the previous step's output within the 64 MiB
file cap, the leaf child may take up to about 64 MiB (a leaf proof that sends its `2^20` blocks
whole, `601 + 4n` words as a child, fits beside it: `2^23 + 2^22 + 57,954 < 2^24` words), but two
children both within about 458,800 bytes of the file cap may not fit (with word-aligned fields
they fit up to 40 bytes below it) ([`Extractor.lean#L60-L75`](RecursionFast/Contract/Extractor.lean#L60-L75)). A certified
`V` cannot accept a node whose children do not fit by a proof of at most `8 · outCap` bytes (its
extractor would have no output to give): it bounds the children it accepts.

## 5. The deployment: the signed random oracle

*Intuition.* The theorem is for a random oracle. In the run, the oracle is Keccak-256 of a secret
32-byte key, drawn after the entry is frozen, followed by the query, so no verifier can recognise it, and the service that holds
the key signs the trace of answers each proof used, so a node can check its children without the
key.

- **The service** ([`service/PROTOCOL.md`](service/PROTOCOL.md), normative for provers): one
  process per stream, reached through the Unix socket in `RF_ORACLE`. It draws a fresh PRF key `k`
  and an independent signing seed (WOTS, `w = 4`, 133 chains, under a Merkle tree of `2^16`
  one-time keys whose root is `vk`). `QUERY` returns `PRF_k(q)` for a batch; `SIGN` recomputes the
  answers of a batch, forms the trace and signs its digest with the next unused key; `VK` returns
  `vk` (also in `vk.hex`). The signing seed never leaves the service and is destroyed at exit; a
  crash aborts the run. Before the timed run (§6) the service hands the runner `k` (the control
  line `key`; never the signing seed), which the runner gives every timed request at `go`; the
  timed run's `SIGN`s are signed as usual. After the timed run the runner switches the service to
  **replay mode** for the secure run: a `SIGN` succeeds only if its trace digest is the one signed
  at the same index in the timed run, and then returns that same signature (otherwise status 4,
  `MISMATCH`). Replay mode never signs anything new. On Yukon the secure run's service is on the
  secure machine (§6): the runner's control line `export` switches the stream's service to replay
  mode and hands over `k`, `vk` and the timed run's signatures (each with its trace digest), which
  go only to the stdin of a fresh **replay-only** service there (`rf-oracle --replay`). That service
  checks every signature against `vk`, holds no signing seed and can only replay. The signing seed
  never leaves the runner's service; `k` leaves it only for the timed run's requests and that
  replay-only service, never for a secure request.
- **The prover may:** use any algorithm; precompute in an untimed `setup` (no instance, no service;
  its `/setup` a private tmpfs charged to its memory cap, at most `setup_cap` together with the
  binary, `2^16` entries, paths of at most 2,048 bytes);
  use every CPU and up to 32 connections (each closed when it is idle or its answer unread for
  `step_s`, and every connection closed by the runner after each request, the control line `drop`;
  [`service/PROTOCOL.md`](service/PROTOCOL.md) §1, §6); batch up to `2^18` queries per `QUERY`; make any number of
  `SIGN`s within `2^16` per stream; dispatch on `cpuid`.
- **The prover must:** in the timed run, where `/work/oracle.key` holds `k`, compute
  `PRF_k(q) = Keccak-256(k ‖ q)` itself or ask the service; in the secure run, where there is no
  key, obtain every oracle answer from the service (Merkle and Fiat–Shamir hashes included); be
  **deterministic**: its outputs a function of its inputs, its setup and the oracle's answers, so
  that the secure run reproduces the timed run byte for byte (grinding included: search in a
  fixed order); make one `SIGN` per signed proof with exactly `V`'s query sequence;
  keep every query at most `2^20` bytes, a `SIGN` at most `2^16` items, a request body at most
  16 MiB; carry all state between steps inside `π` (each step is a fresh process; `/setup` is
  read-only after setup).
- **The prover cannot:** reach the network (only Unix sockets can be opened), another process, the
  key in the secure run or in any untimed start-up, the signing seed ever, the leaf data before `go` or the seeds it is
  drawn from, any file outside its sandbox, or the machine's counters (below); work after
  reporting `done` (the clock stops only when its whole process tree is dead); choose its
  statement (the runner computes every statement and checks each output against its own).
- **The machine's counters.** The prover cannot read machine-wide counters: every machine-wide
  `/proc` entry reads empty and `/sys/devices/system/cpu` is a static copy of its description, and
  a seccomp filter refuses the calls that would read or move machine-wide state, listed in one
  table ([`harness/PROVER.md`](harness/PROVER.md) §2, generated from the filter): sockets other
  than `AF_UNIX`, free space (`statfs` and its relatives), pidfds, socket cookies, `setsid`, the
  `mbind` family, the `utime` family (the host's device nodes in every `/dev` are shared inodes),
  inotify and fanotify, and the calls that would swap out or collapse the runner's shared pages; in
  a request (not in the setup or the badge) also `sysinfo` and `sendmsg`/`sendmmsg` (write with
  `write`, `writev`, `send` or `sendto`), and the service refuses a message carrying ancillary data.
  Nothing a request or a badge run sees is on the host's disks or sysfs, but those device nodes:
  `/prover` and `/setup` are the runner's copies on its own tmpfs, a fresh copy for every request,
  and so are the badge's files (fresh copies for every badge run), each
  request's socket directory (with a random name) and, for every sandbox, its own `/proc` mask files
  and its own copy of the CPU tree; each request's `/work` is a private tmpfs. A read-only file on tmpfs still keeps state a process can set through it (its shared
  memory policy), so no copy is shared across requests, badge runs or sandboxes (§12). Before every
  request the runner moves every CPU's inode counters to a fresh batch at a random offset, and
  before every secure request it also takes a random number of fresh batches machine-wide
  ([`harness/PROVER.md`](harness/PROVER.md) §2; what is left open, and what a leaked bit is worth,
  §12).
- The native prover is never proved. Only its signed proofs are checked, by `acc`. It need not
  agree with the Lean `P`.

## 6. The benchmark

*Intuition.* One stream of 16 steps. Each step receives 4 MiB of fresh data from the runner and
must prove its Merkle root, folded into the running proof. The stream runs first on the clock, once:
each step gets the oracle's key when its clock starts and may hash locally. Then it runs again, off
the clock, against the oracle service with no key, and each output must be the timed run's, byte for
byte. Only then is any output checked. So the timed run measures the prover without the service,
and every accepted proof is one a prover without the key reproduced, every hash answered by the
service.

- **Statements.** Step `i` gets its data `xs_i`, `n = 2^17` blocks of 32 bytes, with the leaf
  `L_i = leafStmt (dataRoot xs_i) n`, and
  ```
  c_1 = L_1,      c_i = nodeStmt c_(i-1) L_i      (i = 2 … M, M = 16)
  ```
  Step 1, `prover first`: `leaf.json` (`{"n": N}`) and `leaf.bin` (the data, exactly `32 · N`
  bytes, `x_0 ‖ … ‖ x_(N−1)`), output a signed proof of `c_1`. Step `i ≥ 2`, `prover step`: also
  `prev.stmt` and `prev.bin` (the previous statement and the timed run's output for it), output
  for `c_i`. Every step's leaf is `2^17` block hashes and `2^17 − 1` tree nodes (one permutation
  each, about `2^18`), about `2^22` in the stream. The interface and the files are in
  [`harness/PROVER.md`](harness/PROVER.md) §3 and [`harness/FORMAT.md`](harness/FORMAT.md).
- **Data, seeds and keys.** Per step the runner draws a fresh secret 32-byte seed `s_i` from the
  OS CSPRNG and expands it to the step's data,
  `xs_i = SHAKE-256("recursion.fast/leaf-data/v1" ‖ s_i)` truncated to `32 · n` bytes; the
  service's keys are fresh secret draws per evaluation too. A prover never sees a seed, and a step
  sees its data only when its inputs arrive. The runner writes every step's data before the first
  request to a directory of its own that no sandbox binds (not the store the badge binds), and
  computes every statement from it. After the run the result publishes the seeds, the expansion
  (`stream.leaf_data`: the XOF and the domain string), the leaf digests, the statements and `vk`,
  so anyone can regenerate the data and recompute every statement. The signing seed is never
  written or published.
- **1. The timed run** (scored). Steps 1 … M, a fresh process each, against the service. Each step
  gets its leaf (`leaf.json`, `leaf.bin`), the runner's statement, the previous output as
  `prev.bin`, and the file `oracle.key` (`k` as 64 hex characters), all renamed into `/work` when
  the clock starts; the oracle socket `/run/rf/oracle.sock` also appears only then, in every run,
  so nothing that depends on `k`, the data, the statement or the service can run in the untimed
  start-up (connect after `go`). The start-up (up to `ready_s` = 10 s, on every core) does see
  `vk.hex`, already in `/work`, and may do any work that depends on nothing else (pre-fault
  memory, build tables, map and page in `/setup`: allowed by design, review R8 LOW 5). The timed
  run is the **signing run**: its `SIGN`s take the one-time keys in order. Every output's size is
  at most `pi_cap` = 1 MiB as it arrives (`|π|` if it parses as a signed proof, else its file
  size). No entry code but the timed run's own next step (which holds `k` already) reads a timed
  output before the secure run has reproduced it: no secure request, no verifier.
- **2. The secure run** (untimed). The runner switches the service to replay mode (§5) and runs
  steps 1 … M again, a fresh process each, with the same leaf (the same bytes), the runner's
  statement and the timed run's previous output as `prev.bin`, and **never `oracle.key`**: every
  hash goes through the service. Each output must be byte-identical to the timed run's output of
  that step, compared before the next secure step starts; a difference is the entry's REJECT,
  with the step and the first differing byte. Every `SIGN` must be the timed run's at the same
  index: any `MISMATCH`, or a secure run that re-issues fewer or more signatures than the timed
  run made (the service's `replays` must equal `signatures`, read after the secure run and before
  any check), is the entry's REJECT, so a refused `SIGN` cannot be used as a probe. A secure run
  that does not finish (a request's failure, `stream_s` reached) is the entry's REJECT. Its times
  are recorded, not scored; its requests have the timed run's caps. On Yukon the untimed work, the
  certificate job (§4) and the secure run's requests and service, runs on a **second machine** (the
  secure machine, [`harness/rfh/remote.py`](harness/rfh/remote.py)) of the runner's CPU and image
  with at least its cores and memory, which runs no timed request and never receives the signing
  seed: the runner's machine keeps the stream's service and its signing seed, the timed run, the
  byte comparison, the checks (the badge runs measure `V`) and the calibration. It runs the
  certificate job there from the trusted commit, with its own organiser build and package tree,
  and takes back the certificate and the badge's `verify`, whose digest it checks against the
  certificate's before the badge runs. After the timed run it starts the secure run's service
  there (§5): the stream's service's `export` (`k`, `vk`, the timed run's signatures; from then on
  that service is in replay mode and signs nothing more) is written on the stdin of one SSH
  session that runs the shipped `rf-oracle --replay` under the service's memory cap. That service
  verifies every signature against `vk`, must hold exactly the timed run's `vk` and signatures, and
  takes its control lines (`drop`, `stats`) on that session; its failure, or the session's, is the
  runner's ERROR. It runs each secure request there over SSH, one session per request, with the
  request's fresh copy of the binary and the setup made there, the same memory caps, its CPU
  affinity set to as many CPUs as the runner's job has, and that service's local socket (still in
  `/run/rf` only from `go` on), so no oracle answer of the secure run crosses the network. After
  the secure run the runner audits the replay service's counters (its `replays` equal to the timed
  run's `signatures`, no `MISMATCH`) and stops it; the record keeps them
  (`stream.secure_service_stats`), and its logged refusals, a failed run's too
  (`stream.secure_service_refusals`, `secure_service_mismatches`). The result records the secure
  machine (`machine.secure_machine`, and `certificate.environment.machine` for the certificate
  job; null or absent where the work stayed on the runner's machine, as in local runs without
  one); an official score requires it.
- **Isolation between requests.** Nothing of one request survives into the next: each request's
  `/work` is a private tmpfs of its own, gone with the request, so no file, inode number or
  free-space count of it reaches a later request; `/setup` and `/prover` are read-only copies on the
  runner's tmpfs, every page resident and written by the runner (no lookup leaves a negative
  dentry there, and their page-cache folios keep the runner's shape), **a fresh copy for every
  request**, the previous one removed (a tmpfs file keeps state a process holding it read-only can
  set, its shared memory policy among them, which would otherwise hand the next request's untimed
  start-up work or `k`); before every request on the runner's machine every CPU's inode counters
  are moved to a fresh batch at a random offset; before every secure request (the first is the
  boundary between the runs) the runner waits an untimed random delay, uniform in `[0, 2)` s from
  the CSPRNG, and, if the request runs on the runner's machine, also takes a uniform random number
  in `[0, 4096)` (`[stream] scrub_batches`) of fresh batches of each kind machine-wide (§5, §12; on
  the secure machine, where no timed request ran, neither scrub runs); after every request the
  service closes every connection still open (`drop`) and the runner requires none left (else a
  harness ERROR); the one directory a request sees by a name the runner chose, its socket
  directory (bound at `/run/rf`;
  `/proc/self/mountinfo` shows its path), has 16 random hex characters for a name, fresh for every
  request, so no name a prover can read tells its run or its step (counters that advance with
  every sandbox, and the clock, still roughly do: §12).
- **3. The checks.** After the secure run, with no entry process alive, the runner checks outputs
  with the compiled `acc` against its own statements: the final output (step `M`) always, every
  intermediate output for the track `every`. **Caps:** every output's size is at most `pi_cap` =
  1 MiB (`|π|` if it parses as a signed proof that `acc` accepts, else its file size), the final
  output's included (there is no separate final size cap); a checked output's `V` is at most `v_cap` =
  64 ms.
- **The verifier check.** Every checked proof is judged in three separate badge runs, each a fresh
  process, and `V_i` is the median of its three times, one from each run (published as
  `V_runs_ns`, in run order, and `V_ns`). One time is one check, the file's read and parse
  included, pinned to one core (`sched_setaffinity` refused, `LEAN_NUM_THREADS=1`). All three runs must accept: a proof accepted in one run and
  rejected in another is rejected (`recheck_rejected`). Every output, intermediate or final, is
  judged in three runs of its own that check it and nothing else (48 judged runs per stream; a run costs about 0.2 s beyond its checks, the sandbox and the
  start-up included, measured on an organiser workstation: about 8 s per stream more than judging
  the intermediates in batches).
  Every judged run first checks the organiser's warm-up input (a fixed signed file under a fresh
  random key and statement, never an output; an entry can tell it apart, and that gains nothing)
  and then its one output, copied before the run starts and renamed into its `/store` after the warm-up's answer: no proof is checked twice in one process, and no judged run checks two
  outputs of the stream (output `i + 1` contains `π_i`, so a verifier that memoised its children's
  acceptance would answer the check of `π_i` inside it from the memo). A verifier that remembers
  its work across checks pays it inside every judged window (`tests/harness/accprobe/`:
  `MemoSub`, `MemoChildSub`). The process's start-up, to
  the warm-up's answer, is at most `badge_start_s` = 16 s (the entry's top-level constants are
  evaluated then, untimed; measured about 0.08 s); past it the check fails (a REJECT for the final
  output, the track `every`'s for an intermediate one). Each check is timed twice at once: by the
  runner, around the request to the badge process (about 0.3 ms plus 0.4 ms per MiB of file beyond
  the check itself), and by the badge's own clock; the larger counts
  ([`harness/rfh/checks.py`](harness/rfh/checks.py)). Every badge run is bounded: a judged run, of
  an intermediate or of the final output, by `60 s + 4 · v_cap`, a canary run of `c` canaries (of
  outputs 1 and 2, or of the final output) by `60 s + 2 (c + 1) · v_cap` (so no verifier stalls a
  chosen time, §12). All badge runs share one bound, 30 s past `stream_s`, and none starts once
  `stream_s` is reached (the entry's REJECT, `stream-cap`).
- **Statement canaries.** The final output must be rejected against its statement with one bit
  flipped and against its first child's statement; for the track `every`, the outputs of steps 1
  (a leaf: only the flipped statement) and 2 also. Each canary is checked once, in one badge run:
  canaries test rejection, not time.
- **The tracks.** An entry is REJECTed if the final output is rejected, breaks a cap or a final
  canary is accepted, or any output breaks `pi_cap`. It is scored in the track `final` if not. It is
  also scored in `every` if every intermediate output is accepted, within both caps, and its
  canaries are rejected; otherwise the result says why (`tracks_reason`), and that is not a failure.
  The canaries of outputs 1 and 2 are checked even once the track is lost, and all three judged
  runs of a proof are made even after one fails, so that the number of badge runs (sandboxes)
  never depends on what the entry's verifier did (§12).
- **What is timed.** `P_i`: in the timed run, from just before step `i`'s inputs are renamed
  into `/work` (a constant-time rename) to the death of the last process of the sandbox.
  Start-up to the `ready` line is untimed (capped by `ready_s`). There is one timed run and no
  median: the score sums its steps (§7). The pages of the request's `/work` are freed when the
  runner closes its descriptors on it, after reading the output: that close is timed and added
  (about 0.1–0.3 s per GiB left there).
- **The stream's clock.** `stream_s` bounds **the entry's time**: every request's start-up (its
  process start to `ready`) and timed part, and every badge run (from its release to its last
  answer), summed as each ends. The runner's own work is off that clock: the copies of the setup,
  the scrubs, each sandbox's view and set-up, the staging of the inputs, the outputs' reads and
  walks, the calibration samples, the service's control lines, the untimed delays. The result
  records both (`stream.clock`: `entry_s`, `wall_s`, `runner_overhead_s`, and the runner's
  checkpoints as they change); the runner's overhead has a budget, `[stream] runner_budget_s`,
  inside the benchmark job's `PART_S` (§9). A part killed at `PART_S` is the entry's REJECT
  (`stream-cap`) only when the entry's own clock is past `stream_s` with the overhead within its
  budget; otherwise it is the organiser's ERROR `overhead` (§8, §9).
- **Calibration.** Before the timed run (never between its steps), before the secure run's steps 1
  and 9 (every `every` = 8 steps) and after the secure run (if 30 s of `stream_s` remain), always
  with no entry process alive: three runs of the organiser's prover-shaped workload `calib`
  ([`harness/tools/calib.c`](harness/tools/calib.c), portable C: interleaved Keccak-256 chains and a
  memory sweep on every CPU). `c_P = median(calib) / ref_ns` is recorded as a diagnostic, never part
  of the score. `ref_ns` was measured on an earlier dedicated machine, not on the Yukon runner, so
  the season sets `ref_provisional = true` and the drift check (`|c_P − 1| > c_P_drift`, an
  organiser ERROR) is not enforced.
- **The machine.** Every official run is one GitHub Actions job of the pinned executor
  [`benchmark-runner.yml`](.github/workflows/benchmark-runner.yml), called by the track's
  workflow (`benchmark-final.yml` or `benchmark-every.yml`), one run per track at a time
  (`maxConcurrentWorkflows` in `benchmark.json`), on the persistent runner of group
  `recursion-amd-zen4-r7a`, label `recursion-r7a-01`: an AMD EPYC 9R14 (Zen 4), 8 physical cores
  with one thread per core, 64 GiB, Ubuntu 24.04, with administrator-installed toolchains.
  [`.yukon/benchmark.py`](.yukon/benchmark.py) checks the label the executor sets
  (`RF_RUNNER_LABELS`) and measures the rest before setup and again in the result: 8 available
  CPUs, 8 physical cores, one thread per core, the CPU model `AMD EPYC 9R14`, 60–64 GiB of
  `MemTotal`, x86-64 Ubuntu 24.04 and systemd memory scopes; anything else is refused (§11: the
  label is the workflow's word, not proof). The season's fingerprint is `"any"`: no image hash is
  checked. The machine may change: detect features at run time (`cpuid`) and keep a portable
  fallback. The prover's memory cgroup is 8 GiB and the service's 2 GiB. The result records the
  CPU model and topology, the memory, the OS and kernel and the two memory settings the sandbox
  relies on (`ksm_run`, KSM off; `thp_shmem_enabled`). The secure machine (above), reached from the
  runner over SSH alone, must pair with it: the runner, the certificate job and
  `.yukon/benchmark.py machine` compare its record with the runner's and refuse it unless it has
  the same CPU model, `/proc/cpuinfo` vendor, family, model and flags (the features a prover may
  detect), threads per core, OS, kernel, memory scopes and memory settings; at
  least the runner's CPUs, cores and memory (memory within 1/64); another boot id and
  `/etc/machine-id` (compared and recorded as sha256 digests; it is never the runner itself); and
  a lingering user. An official score needs a result whose
  `machine.secure_machine` pairs so ([README.md](README.md) has the provisioning). A secure
  request there sees the runner's number of CPUs through its affinity (`sched_getaffinity`,
  `nproc`, `Cpus_allowed_list`) and has the same memory cgroup, but the CPU tree copied into its
  sandbox (`/sys/devices/system/cpu`: `online`, the topology masks), `sysconf`'s online count and
  `sysinfo`'s total memory are the secure machine's: an output that depends on them is not a
  function of the prover's inputs, and fails the byte comparison.
- **Throughput.** One run per track at a time. The benchmark's capped entry steps sum to 2,420 s
  (`build_s` 120 + `setup_s` 240 + the setup tree's hash 60 + `stream_s` 2,000 of the entry's
  time), inside the benchmark part's 64 minutes (`PART_S`), which also hold the runner's own
  overhead (§9). The Yukon adapter gives the certificate step at most 50 minutes (on the secure
  machine, after its own organiser build's 40 and the toolchain check's 3) and the benchmark step
  at most 70; the executor gives the organiser's private build 40 minutes and the job at most
  240 minutes.

## 7. The score

One score per track, in seconds · bytes; lower is better. Each track prices its own proofs' size,
as a plain product: no exponent, no size scale.

```
P_total  = Σ_{i=1..M} P_i                                  the timed run's total
S        = P_total · |π_M|                                 the track `final`
S_every  = P_total · max_i |π_i|                           the track `every`
```

`P_i` step `i`'s wall time in the timed run (§6) in seconds, `|π_M|` the bytes of the final
output's `π` alone (not the trace or signature), `max_i |π_i|` the bytes of the largest output's `π`
(every output of an entry in `every` is accepted, so each is its `π`).

**The track names.** In the space–time score, `final-proof-size` prices the **final proof size**
(`S` prices `|π_M|`) and `max-proof-size` prices the **max proof size** (`S_every` prices
`max_i |π_i|`, the largest proof of the stream). The Yukon track names in
[`benchmark.json`](benchmark.json) are `final-proof-size` and `max-proof-size`, while the
repository entry directories (`submissions/final/`, `submissions/every/`), workflows
(`benchmark-final.yml`, `benchmark-every.yml`), and internal score fields keep their short `final`
and `every` identifiers. The results page (`.yukon/results-page.jq`) labels the size readout
"Final proof size" and "Maximum proof size".

- **Wall time, nothing else.** How the work is spread over the steps is the entry's choice, within
  `step_s` (which applies to the secure run too, where every oracle answer is a round trip to the
  service) and
  the memory cap. Hashing cannot be deferred: a step's data (4 MiB) exceeds `pi_cap`, so it
  cannot be carried to a later step, and its hashing is proved in the step that receives it.
  Recursion can: in `final`, where intermediate outputs need not be proofs, an entry may defer
  it, and a final compression wrap of the last proof pays there.
- **Size and time weigh alike.** The score is a product, so only ratios count: a proof 1 %
  smaller is worth exactly a prover 1 % faster, halving the proof halves `S`, and a 10 % faster
  prover is worth a proof 10 % smaller, whatever its size. One cap bounds the factor:
  `pi_cap` (1 MiB) bounds every output in both tracks, so `|π_M| ≤ pi_cap` and `max_i |π_i| ≤
  pi_cap`.
- **Size and time are also reported apart.** Yukon's Pareto mode (§8) keeps `prover_time_s`
  (`P_total`) and `proof_size_bytes` (`|π_M|` in `final`, `max_i |π_i|` in `every`) as separate
  objectives beside the product, so a smaller proof at a slower time can be a valid tradeoff
  without a better product. A size cut is deterministic: `|π|` is the same bytes in every run (the
  secure run reproduces the timed run's), so only `P_total` carries run-to-run noise (§8, §12).
- **The product prices size more steeply than leanVM's own trade-off** (the review of these
  incentives): an entry gains by spending prover time on smaller proofs further than a deployment
  that ships proofs would, so `every` favours compressing every step's proof and `final` a final
  compression wrap of the last one. If that proves a problem, the documented fallback is a floor
  on the priced size, such as `max(|π|, 128 KiB)`; it is not part of these rules.
- **Why `every` prices its largest proof.** With only `|π_M|` priced, an entry would run steps
  1 … 15 with the fastest parameters and proofs up to 1 MiB and shrink only the last. In `every`,
  where every output is a checked proof, every proof's size counts; `final` keeps `|π_M|`, as a
  deployment that ships one last aggregate does.
- **One timed run.** `P_total` is one pass's total, with no median and no best-of: nothing rewards
  variance the prover controls, and nothing forgives a slow step either (§12).
- **The verifier is not scored.** It is capped at 64 ms per checked proof, the median of three
  fresh judged runs (§6).

`score` in [`harness/rfh/bench.py`](harness/rfh/bench.py) computes it from the per-step records
alone and [`harness/aggregate.py`](harness/aggregate.py) recomputes it with the same function; the
result's `score` holds `S` (seconds · bytes), `P_total_s` (seconds), `size_factor`
(`|π_M|`, bytes), `final_pi_bytes` and, when the entry is in `every`, `S_every`, `size_factor_every` (`max_i |π_i|`, bytes) and
`max_pi_bytes`; `tracks = {"final": "S", "every": "S_every"}` names each track's field (without
`every` when the entry is scored in `final` only, with the reason in `tracks_reason`). There is no
size scale, exponent or unit field. Every result also publishes the per-step records
(`stream.jsonl`: the timed time `P_timed_s`, the secure run's record `secure`, `share_P`, `|π_i|`,
`V_i` where checked). A step record without one timed time, or a passed record not of the season's shape (`rfh.bench.check_record`: steps 1 … M,
each `V_i` the median of its three judged times, the final output accepted within its caps), is a
runner fault, an organiser ERROR named `malformed` (§8).

| Symbol | Value | Meaning |
|---|---|---|
| `M` | 16 | stream steps, the same for every entry |
| `n` | `2^17` | blocks of 32 bytes per step (one leaf, 4 MiB) |
| size of `π` | bytes; at most `pi_cap` = 1 MiB (any output, the final one's included) | the score's size factor, unscaled: `S` in seconds · bytes |
| `ref_ns` | 316.2 ms, historical | `calib`'s time (32 rounds, 8 threads) on an earlier dedicated machine; `c_P` against it is a diagnostic (§6), never a factor, and its drift is not enforced on Yukon |

## 8. Verdicts and scores

| Verdict | Meaning |
|---|---|
| ACCEPT | certificate checked (`certificate: ok`) and every benchmark check passed |
| PROVISIONAL | the Lean build succeeds and the only failures are of the certificate: the kernel rejects it (including a theorem that is not the rendered one), its closure uses `sorryAx`, or the kernel exceeds its time or memory cap; the Yukon adapter stops after the certificate, so it is never benchmarked or scored |
| REJECT | the entry failed a rule or a cap; the result names the reason and the stage, `reject_stage`: `certificate` (a rejected certificate; it takes precedence), `prover` (the prover's build, its setup or the setup's hash, anything before the stream, or the benchmark job's `PART_S` reached during them), `request` (a timed-run request failed: an exit, a timeout, no `ready` line, memory, `/work`; or its output's size broke `pi_cap` as it arrived), `check` (a badge run failed: a crash, a timeout, a slow start-up; the final output rejected in any judged run, or its `V` above `v_cap`; a statement canary accepted; an output above `pi_cap` only because a rejection sized it by its file), `secure-run` (a byte mismatch, a failed secure request, the service not entering replay mode, a replay `MISMATCH` or the replay audit) or `stream-cap` (`stream_s` reached before a request or a badge run, or ending a request; `PART_S` reached from the calibration on with the entry's clock past `stream_s` and the runner's overhead within `runner_budget_s`, §9). A failure with no stage of its own (the service dying) takes the phase's: `request` in the timed run, `secure-run` after |
| ERROR | the organiser's side failed: the toolchain, a missing or mismatched benchmark part, a machine with no systemd user manager for the sandboxes' memory scopes, a benchmark run under a test-only override (`machine.memcap_override`, `machine.badge_host_root`, `machine.memcap = prlimit`; all named `fingerprint`), a secure machine that does not pair with the runner (`fingerprint`) or cannot be used, its preparation for the certificate job and the connection to it included (a harness error, bounded by the step's timeouts; an official run without one fails before setup; a stall of the link shorter than ssh's keep-alive window is not one, §9), a stream whose shape is not the season's, a stream record no score can be computed from (`malformed`), or a benchmark part killed at `PART_S` that the entry's own time does not explain (`overhead`, §9: the runner's overhead past `runner_budget_s`, or the entry's clock within `stream_s`; an entry can lengthen the runner's work, so it is a kind an entry might provoke). A failure of the timed run, a byte mismatch of the secure run, or a service refusal during the entry's requests is the entry's REJECT, never ERROR. A benchmark part counts as passed only with its runner's final record (`stage: done`); a runner that died after a checkpoint is an unnamed ERROR, never a pass. Like every verdict but ACCEPT, an ERROR emits no score |

A result is **comparable** iff it is ACCEPT and the job plan matched (an ACCEPT always has the
season's shape: anything else is ERROR). A stream that reaches `stream_s` is the entry's REJECT: the
score needs the final proof, the whole timed run and the whole secure run.

**What Yukon receives.** On Actions, [`.yukon/benchmark.py`](.yukon/benchmark.py) runs from the
trusted harness checkout at `RF_HARNESS_COMMIT` and reads the entry from a separate checkout of the
caller's commit (`github.sha` of `github.repository`), passed as data: the entry directory
`submissions/<track>/` must match that commit exactly, hold only regular files and directories,
and meet the entry caps (§9). It writes a track's score only when all of these hold:

1. the certificate is fully checked (`status: ok`, replayed by the Lean kernel, no provisional
   reason), and its `core_commit` is the trusted harness commit;
2. the result was made at that commit, with the season file (`season_sha256` of
   [`harness/season.toml`](harness/season.toml)), on the runner of §6;
3. its verdict, recomputed by [`harness/aggregate.py`](harness/aggregate.py) from the full records
   and never taken from the reported score, is ACCEPT and `comparable: true`;
4. every step has the season's `n` and is within `pi_cap`, and the entry is scored in the track
   (`every` needs every intermediate output accepted, §6).

The score artifact then holds `valid: true` and `scores = [score, prover_time_s,
proof_size_bytes]`: the track's `S` (`final`) or `S_every` (`every`) in seconds · bytes, `P_total`
in seconds, and `|π_M|` (`final`) or `max_i |π_i|` (`every`) in bytes; `commit` is the entry's
commit, and `harness_commit` and `solution` record the provenance. The executor uploads it as the
artifact named in `benchmark.json`. In a Yukon evaluation (the `yukon_evaluation` input), a
conclusive REJECT, of the certificate or of the benchmark, or an entry the track does not score,
writes `valid: false`, `scores: null` and the reason instead; any other failure (an ERROR, a
PROVISIONAL certificate) fails the job and writes no score.

Acceptance is Yukon's: both tracks are in Pareto mode, so every valid result is retained, with no
scalar improvement threshold. Its frontier holds the results that no other result matches in both
prover time and proof size while beating it in one (README.md). Each track has its own entry
directory, so `final-proof-size` (`final`) and `max-proof-size` (`every`) are submitted separately.

- **Noise.** The relative run-to-run spread of one entry's score on the earlier dedicated machine
  was σ ≈ 1.75 % under earlier rules (ten runs at their smoke shape; mostly per-step process
  overhead). `P_total` is now one 16-step timed run's total, with no median. A model from the
  per-step spread measured on that machine (about 0.9 %, independent steps) gives about 0.2 % for
  it; an estimate for the score is 0.2–0.5 % per evaluation, and a one-off stall in a step is not
  discarded. Neither is measured at this shape or on the Yukon runner. The
  size factor adds no noise: `|π|` is deterministic, so all of the spread is `P_total`'s. Two runs
  of one entry differ by about √2·σ in prover time, so a near-copy of a frontier entry can land
  beside it, or past it, by noise alone.

## 9. Limits

From [`harness/season.toml`](harness/season.toml) (a `--smoke` run uses
[`harness/smoke.toml`](harness/smoke.toml)). A breach is the entry's REJECT unless stated.

| Limit | Value |
|---|---|
| entry root: files; bytes; any one file | 2,048; 512 MiB; 128 MiB |
| `lean/`: files, bytes; `prover/`: files, bytes; `claim.json` | 1,024, 32 MiB; 256, 256 MiB; 64 KiB |
| rendering the challenge; the source rule | 30 s; 120 s |
| entry's `lake build` (challenge and `Solution`'s import closure), memory | 1,200 s, 12 GiB |
| kernel replay (comparator, Lean kernel), memory | 600 s (a breach: PROVISIONAL), 14 GiB |
| gate; badge build | 120 s; 180 s |
| prover build; `prover setup` (untimed); setup directory | 120 s; 240 s; 4 GiB with the prover binary, `2^16` entries, paths of at most 2,048 bytes |
| start-up to `ready`; one request (`step_s`) | 10 s; 20 s |
| the timed run, the secure run, and the checks and canaries (`stream_s`) | 2,000 s of the entry's time: its requests' start-ups and timed parts and its badge runs (reached: REJECT); the runner's own work is off this clock, budgeted by `runner_budget_s` = 900 s inside `PART_S` |
| an output's size, the final output's included (`pi_cap`); a checked proof's `V` (`v_cap`) | 1 MiB; 64 ms (the median of three fresh judged runs) |
| a badge process's start-up to its warm-up answer (`badge_start_s`) | 16 s |
| timed runs; a secure-run output | 1; byte-identical to the timed run's output of its step |
| signed-proof file (`file_cap`); a request's `/work` after the step | 64 MiB; 4 GiB, 65,536 entries |
| memory: prover (incl. `/tmp`, `/work` tmpfs); service; badge | 8 GiB; 2 GiB; 4 GiB |
| service: query; request body; items per `QUERY` / `SIGN`; connections; signatures per stream | `2^20` B; 16 MiB; `2^18` / `2^16`; 32, each closed after `step_s` idle or unread and all after each request; `2^16` |
| executor steps: organiser build; certificate (on Yukon after the secure machine's toolchain check and organiser build); benchmark; the whole job | 40 min; 50 min (after 3 + 40 min); 70 min; 240 min |
| the runner; runs at a time | `recursion-r7a-01`: EPYC 9R14, 8 physical cores, one thread each, 64 GiB, and a secure machine of its CPU and image with at least its cores and memory, for the certificate job and the secure run (§6); 1 per track |

The prover's 8 GiB is its memory cgroup's charge. During `setup` the setup directory is a private
tmpfs of the setup's sandbox, charged to that cap (the setup's files and its memory together: an
unbounded writer fills its cap, never the runner's disk); once the setup is dead the runner checks
it (with the prover binary, at most `setup_cap`; at most `2^16` entries, each costing the runner
inode and dentry memory in every copy) and copies it to the work disk. After `setup` the runner
copies the setup directory and the prover binary to its own tmpfs (§6), a fresh copy for every
request, which binds it, so its pages are charged to the
runner, not the request: read-only setup data (at most 4 GiB) that a prover maps or reads is in
effect outside the 8 GiB. This is open to every entry. One copy exists at a time (the previous
request's is removed before the next is made), resident while its request runs (tmpfs pages are not
reclaimed without swap, and the sandbox refuses the calls that would push them out), so the
runner's memory holds, at once, the prover's 8 GiB, the setup copy's up to 4 GiB and the service's
2 GiB: 14 GiB of caps, which the runner's memory (recorded as `mem_total_kb`) must hold beside the
kernel and the runner itself. The service uses far less than its cap in practice; the badge's
4 GiB is never in use while a prover runs (checks run with no entry process alive), so a badge
run holds at most 4 + 4 + 2 GiB. The tmpfs (`/dev/shm`, half of the runner's memory by default) must
have room for the copy; it is the runner's failure if not. The inputs a request receives at `go`
(`leaf.bin`'s 4 MiB among them) are written by the runner, so their pages are charged to the
runner too; a copy the prover makes counts toward its cap and `work_cap`. Each badge run's copies
(the badge directory, the files `verify` loads, the checked files, the warm-up file: about 140 MiB
for the smoke's Lean badge) are made before it and removed after it.

`stream_s` counts **the entry's time alone** (review R3 L1): the 32 requests' start-ups and timed
parts (16 in the timed run, 16 in the secure run, each up to `ready_s + step_s` = 30 s, 960 s
in all) and the 50 badge runs from each process's release to its last answer (48 judged, 2 of
canaries: about 12 s at `V` near 40 ms, a start-up up to `badge_start_s` = 16 s in each, and a
failed judged run up to `60 s + 4 · v_cap`, which for an intermediate output costs only the track
`every`; all three judged runs of a proof are made even after one fails). So an entry within every
per-request cap has 1,040 s for its badge runs, whatever the runner's own work costs, more than 50
start-ups near `badge_start_s` (about 800 s) take. Reaching `stream_s` is the entry's REJECT. The runner's own work in the stream is
off that clock and recorded in the result (`stream.clock`: `entry_s`, `wall_s`,
`runner_overhead_s`): the copies of the binary and the
setup before every request, each badge run's copies, each sandbox's mask files and CPU tree, the
staging of the inputs, the outputs' reads and walks, the scrubs (about 0.1 s before each request and
badge run, and before each of the 16 secure requests its random machine-wide batches, about 10 s on
average and up to about 20 s), the calibration samples (2 s idle and three short runs each, about
12 s), the untimed delays before the secure requests (under 2 s each) and the service's `drop` after
each request. It has a budget, `[stream] runner_budget_s` = 900 s (15 minutes), inside the benchmark
part's `PART_S` (64 minutes, [`harness/evaluate.py`](harness/evaluate.py)), whose 23.7 minutes
beyond the capped steps hold the budget, the checks' 30 s past `stream_s` and 8.2 minutes for the
organiser's other work; the Yukon adapter's benchmark step allows 70 minutes around it. The runner
checkpoints the clock as each request's prover is spawned, says
`ready`, is given its inputs and dies, as each badge process is released and ends, and as each is
charged (`stream_clock` in its
checkpoint: `entry_s`, `wall_s`, `runner_overhead_s`, whether an entry process is in flight and the
most of the entry's time it can still add, `entry_bound_s`: a request's `ready_s + step_s`, within
what is left of `stream_s`, plus 90 s for the kill and the tracking; a badge run's timeout plus
5 s), so a part killed at `PART_S` is judged by whose time ran it there (`harness/evaluate.py`
`part_timeout`; the time since the last reading is the entry's up to that bound if an entry process
was in flight, the rest the runner's; the runner's work around the process, a request's view,
staging, output read and `/work` walk, a badge run's copies, is outside those windows, so a runner
hung there is never the entry's; a checkpoint that cannot be written is logged and the stream goes on):
the entry's REJECT (`stream-cap`) only when its own clock
is past `stream_s` with the runner's overhead within `runner_budget_s`; the organiser's ERROR
`overhead` (§8) when the overhead is past the budget, when the
entry's clock is within `stream_s`, or with no reading (a kill during the calibration). Measured on
the development host (kernel 7.0, 32 CPUs, `/dev/shm`):

| the runner's work inside the stream | each | in a stream |
|---|---|---|
| the setup at `setup_cap` = 4 GiB, before every request | `Run.publish`, the previous copy's removal included: 3.4–3.8 s for 16 files of 256 MiB (from tmpfs, six runs); 10.2–10.7 s at both caps, 4 GiB in 65,280 files of 65,000 bytes in 256 directories, from a disk's page cache (eight runs, the same pinned to 8 CPUs: the copy is serial; 8.1 s for the first copy, 2.3 s for the last removal) | 32 copies: about 2 min for a few large files, about 5.6 min at both caps |
| one badge run's copies (the smoke's 137 MiB Lean badge, its 6 libraries and `ld.so.cache`) | 0.15–0.25 s to make, 0.02 s to remove | 50 runs: 8–13 s |
| one sandbox's mask files and CPU tree (2,437 entries at 32 CPUs, about 600 at the runner's 8) | 86 ms at 32 CPUs (about 25 ms at 8) | 82 sandboxes: 2–7 s |
| the scrub with random batches (`[0, 4096)` of each kind), before a secure request | median 8.5 s at 32 CPUs, 10.1 s on 8 of them (0.6–15.3 s; up to about 20 s when both draws are near 4,096): about 2.4 µs per inode, nearly serial, so fewer CPUs do not make it shorter (with `[0, 256)`: 0.7 s) | 16 requests: about 2.3–2.7 min |

Under the earlier order (an untimed run, then three timed passes: 48 requests with the random
batches and 4 copies) the overhead of a stream at the season's caps was measured at eight to eleven
minutes on a loaded host (load 15–30 on its 32 CPUs), most of it those scrubs. The order of §6
makes 16 such scrubs and 32 copies. From the figures above, a stream whose setup is at both caps
costs about 5.6 min of copies, 2.3–2.7 min of scrubs (a sum of 32 independent uniform draws: past
4 min with negligible probability, 5.3 min only with every draw at its maximum), about 0.8 min of
samples, 0.3 min of delays and 0.5 min of badge copies, sandbox views and per-CPU scrubs: about ten
minutes, and about thirteen with every scrub draw at its maximum, on this host, with the setup in
the page cache; a setup of a few large files, about six minutes. These figures take each request's
`fresh_copy` at `setup_cap` (4 GiB and 65,536 entries, 32 times), use the 32-CPU scrub median (the
8-CPU one adds about 0.4 min), and leave out the `/work` walks and `drop` waits below, which the
entry drives. Every second of it is outside `stream_s`; the whole stream at the season's shape is
not yet measured, nor is the Yukon runner's own figure (8 physical cores; the scrub is nearly
serial, so fewer CPUs do not shorten it). Besides the copies, which `setup_cap` bounds, some of the
runner's work scales with what the entry does and has no bound of its own beyond `PART_S` (off both
clocks): the walk of each request's `/work` (up to 65,536 entries, 32 requests), the service's
`drop` waits (up to `step_s` each) after a request that left the service work, and on Yukon the
secure run's service's handover (below), which grows with the signatures the timed run made. So the
Yukon runner's overhead is still to be measured twice with a stream at the season's caps: for an
honest entry, and for an adversarial one (the maximum setup, a `/work` of 65,536 entries in every
request, the maximum service work at every request's end, `2^16` signatures); `runner_budget_s` (with `PART_S`) is set from the adversarial
figure with margin. (Until review R3, `stream_s` was wall time and these copies left an entry at
every cap about 3–19 s for its badge start-ups; until the setup was copied to the runner's tmpfs,
the runner re-read it before every request.) A toy setup's copy (the smoke's) takes about 5 ms. The
smoke's honest stream (`M` = 4, 8 requests, 4 of them secure, its `scrub_batches` 256) on the
development host: 5.3 s of the entry's time, 17.2 s wall, 11.9 s of runner overhead, of which the
secure requests' scrubs took 2.2 s (0.30–0.77 s each at 32 CPUs) and the four delays 3.2 s. (Under
the earlier order, with 16 requests: 20.0 s of overhead.)

With a secure machine (§6) the certificate job's limits above (from the rendering to the badge
build, and the kernel's memory) apply there: the same numbers, on a machine with more cores and
memory than the runner. The entry's `lake build` there uses all its CPUs within the same 12 GiB,
and Lake runs about one `lean` per CPU, so the build's memory grows with the core count (not yet
measured there for the bundled entries; README.md bounds the machine's size). Its organiser build
and toolchain check there come first, and a failure of them, of the connection or of the shipment
(the checkout, the solution's git directory and the entry, within 600 s beyond the steps'
timeouts: a solution repository whose git directory takes longer to send is an ERROR) is the
organiser's (an ERROR, within the step's timeouts summed), never the entry's. Each job's first
step there stops every unit `rf-*` of its user's manager (the certificate job runs in one,
`rf-job-*`, and every sandbox in its own) and removes the working directories: a session cut off
before its end (a timeout, a lost connection, a cancelled job) leaves what it ran there running
until then, as no terminal ends it. No scrub runs before a secure request; its overhead is
instead an SSH session (the connection, the inputs and the output across the network, and the copy
of the binary and the setup made there). The binary and the setup (up to 4 GiB) go to the secure
machine once, before the stream: outside the stream's overhead, inside `PART_S` (a part killed
during it is the organiser's `overhead`). The secure machine's tmpfs holds that shipment and the
request's copy (up to 8 GiB together) beside the prover's 8 GiB. The checkpoint does not see a
remote request in flight: a part killed during one counts all of the session as the runner's
(`overhead`), never the entry's, and the entry's start-up and timed part are charged as measured
there once it returns. The secure run's service runs there too (§5, §6), so a secure request's
`QUERY` and `SIGN` are answered on that machine, as on the runner's: no oracle answer crosses the
network. Its handover is the runner's work after the timed run, off the entry's clock (the runner's
`overhead`, inside `PART_S`): the stream's service prints its `export` (`k`, `vk` and one line per
signature, about 9.6 KB each in hex: 630 MB at the `2^16` cap; within 600 s, else, as when it dies
then, the entry's REJECT at `secure-run`, as for `replay` without a secure machine), the runner
writes it through SSH to the replay-only service, which checks every signature against `vk`
before it answers `ready` (within 600 s, else the runner's ERROR). Neither the handover nor a
request's session overhead is measured on the Yukon pair yet. A link silent for about 10 s (ssh's
keep-alive, two missed probes 5 s apart) ends a session: a request's, or the replay service's,
whose end during the secure run is the runner's ERROR; a request is timed there, so a shorter
stall delays only the runner's work around it.

## 10. Hard rules for the Lean side

- **Axioms**: the certificate's closure uses only `propext`, `Classical.choice`, `Quot.sound`. No
  `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, and no other axiom (so
  no `native_decide` or `decide +native`: their proofs depend on an auxiliary axiom
  `…._native.decide.ax_…`).
- **The source rule** ([`scripts/source-rule.py`](scripts/source-rule.py)) rejects, before
  anything is built, every elaboration-time code form: `#eval` and every `#`-command except
  `#check`, `#print`, `#reduce`, `#guard_msgs`; `run_cmd`, `run_meta`, `run_tac`, `by_elab`, …;
  `elab`, `macro`, `syntax`, `simproc`, `declare_…`; `initialize`, `register_…`; `native_decide`
  and the word `native` (`decide +native`, `(native := true)`); `unsafe`,
  `partial`, `unsafeCast` and relatives; the attributes `implemented_by`, `extern`, `csimp`,
  `cpass`, `computed_field`; compiler, elaborator and debug `set_option`s; `import Lean…`,
  `import Lake…`, `import Qq…`, `open Lean…`, `open Qq…` (however the names are spread, quoted or
  commented), `namespace Lean…`, `namespace Lake…`, `namespace Qq…`; the configuration items
  `(config := …)`, `(oracle := …)`, `(preprocessors := …)` (Mathlib's `linarith` evaluates its
  configuration as code and runs those fields while the proof is elaborated; write data options as
  `+opt` or `(opt := v)`; simp's `(discharger := tac)` is tactic syntax, not an item). It scans comments and strings too (reword
  them).
- **The gate** ([`harness/lean-tools/Gate.lean`](harness/lean-tools/Gate.lean)): no `unsafe`,
  `partial` or `opaque` constant of the entry in the certificate's closure; no entry definition
  refers to the compiler's or the environment's API; organiser modules match the olean manifest
  (which may list a module path once only); and (rule 4) `submission` compiles, as a whole, in the
  gate's own process from the kernel's terms: the badge's `main := RFBadge.main
  RecursionFast.Challenge.submission` and every entry definition its code reaches are compiled
  there and linked with organiser objects only, never the entry's. A definition by structural or
  well-founded recursion compiles from its unfolding theorem `f.eq_def` (Lean's own, proved in the
  gate for structural recursion; the entry's, as Lean writes it at the definition, for well-founded
  recursion, rechecked by the kernel); mutual recursion, and recursion whose unfolding theorem Lean
  cannot generate, fail to compile; so can code using a `private` definition whose name another
  entry module's `private` declaration also has (rename one). The compiler reduces types by the
  kernel's values only (smart unfolding off: a declaration named `T._sunfold` is not `T`'s), and
  native reduction (`Lean.reduceBool`, `Lean.reduceNat`) in what it compiles rejects, as does an
  entry declaration named as code the compiler generates (`f._redArg`, `f._boxed`, `f._closed_0`,
  …). A `casesOn` tag, which makes the compiler split on the inductive instead of running the
  value, is kept only on core's own construction (a sparse `casesOn` also needs its inductive's
  `casesOn` to be core's). The entry's `@[implemented_by]`, `@[extern]`, `@[csimp]`, `[init]` and
  the compiler's stored data are ignored (the source rule still rejects them).
- **Imports**: an entry module imports only its own modules and the import closure of `Mathlib`,
  `RecursionFast.Contract`, `RecursionFast.Library`, `RecursionFast.Controls`,
  `CompPoly.Fields.Binary.BF64.Ext3` and `CompPoly.Fields.Binary.BF64.Bytes`
  ([`harness/org-setup.sh`](harness/org-setup.sh)). Module root names must be new (not `Mathlib`,
  `RecursionFast`, `Challenge`, a package's, …).
- **Only `Solution`'s import closure is built**; other files under `lean/` are still scanned by the
  source rule.

## 11. What is trusted

- **The contract**: 10 Lean files, 339 code lines at this commit (`scripts/loc.py`; the budget is
  at most 500), Lean core and Mathlib only, no theorem.
- **One kernel**: Lean v4.36.0's, replayed by the comparator (`leanprover/comparator` at `d03acab`
  with lean4export `076e8e5`, pinned and built by
  [`harness/ci/build-kernels.sh`](harness/ci/build-kernels.sh)), with Lean core, Mathlib and the
  pinned packages as hashed in the olean manifest.
- **Keccak-256** (FIPS 202's `Keccak-f[1600]` sponge with Keccak's padding): collision resistance
  on the eight tagged domains (that every collision the walks and `wotsReduce` return is between
  preimages of those domains is by inspection of the constructions: `Collision` carries no tag
  predicate), and `Keccak-256(k ‖ ·)` with a secret
  32-byte key `k` as a PRF (also under the signing seed: the chain starts `chainStart` are
  pseudorandom), and **tweakable multi-target one-wayness of the WOTS chain step** `wotsStep`
  with pseudorandom starts: no adversary outputs *the honest* chain value at a position below
  every position the signer revealed of that chain, except with small probability (about
  `2^16 · 133` targets, each tweak `(j, i, s)` targeting one value; for a key the signer never
  used, that is guessing a value derived from the PRF). It is hard only because the starts are
  random and unknown: a forger with `sk` built in reaches it for every fixed `sk`. The assumption
  is **interactive**: the adversary chooses, through its `SIGN` requests, which positions are
  revealed before it outputs. It is not reduced here to a non-interactive one; the standard WOTS+
  and SPHINCS+ reductions (Hülsing 2013; Bernstein et al. 2019) reach it from one-wayness and
  second-preimage resistance (SPHINCS+: SM-TCR, PRE, undetectability) of the tweakable chain step,
  guessing the forged key and chain, at a loss in the number of targets. The
  signature's unforgeability (EUF-CMA, one message per index) is reduced in the kernel to a
  Keccak-256 collision or such a chain inversion
  ([`Library/WotsReduce.lean`](RecursionFast/Library/WotsReduce.lean), `wotsReduce`,
  `eufReduce`), given that the signed traces are the service's transcript (`Transcript`: every
  signature the reference signer's `sign sk j (traceDigest tr)`, one message per index, replays
  allowed) and that it is **complete**, which is on paper: `Transcript` does not say so (the empty
  list meets it, `Controls/WotsReduce.lean`, `transcript_nil_any`); an issued signature missing
  from it can be replayed and is then reported as an inversion. The inversion's probability stays
  on paper. The composition across
  the stream needs collision resistance, the PRF and the chain's one-wayness only. The leaves' data
  the walk extracts are the runner's, or two block lists of one leaf, of one length and one root,
  give an explicit collision over the data tree (`dataCollision`, `Outcome.data_or_collision`). A signed trace
  the log does not hold is reduced, for any tree shape, to an EUF-CMA forgery against the
  service's signed traces or an explicit collision
  ([`Library/Compose.lean`](RecursionFast/Library/Compose.lean), `Forgery.reduce`); the walk
  around it is kernel for the stream (`walkStreamSigned`, `compose_prob_stream_signed`, a union
  bound over its `2M - 1` members, and `compose_prob_stream_wots`, its EUF-CMA term split into a
  collision and a chain inversion; `compose_prob_stream_wots_runner`, the same against the runner's
  data, bounds the probability that the walk does not return them) and for balanced trees
  (`walkSigned`, `compose_prob_signed`,
  `compose_prob_wots`). Security against signature-only forgery, which the original
  signed-oracle construction (Chiesa–Tromer, ICS 2010) also assumes, is not used: the walk
  matches a signed proof to the log by its trace, the signed message, not by its signature.
- **The badge**: the code Lean's compiler emits for `acc` from the kernel's terms, in the gate's
  own process (rule 4, §10), and the badge's glue (the file and hex parsers, the timer, the command
  line: [`RecursionFast/Badge.lean`](RecursionFast/Badge.lean)), compiled with the organiser's package
  before any entry exists (its `.olean` in the olean manifest, and the compiled code a badge links,
  the glue's and every organiser module's `.c` and objects, hashed after `org-setup.sh` builds them
  and checked after every badge build, which sees the organiser's build read-only). The gate's
  process imports the organiser's modules only, adds the entry's declarations that `submission`'s
  code reaches through the kernel, and runs no code of the entry (it refuses native reduction,
  the one way the compiler's type reduction would run some); the badge links that C with
  organiser objects only, in a Lake package of its own that the harness creates after the
  entry's build, so no code the entry's build compiled or wrote, and no module initialiser of an
  entry module, runs in it
  (`tests/harness/recompile/`: a forgery of the compiler's data that the badge linked before is
  ignored, an accept-all `verify` planted in the tree's build directory is not the badge, and
  each forgery of the data rule 4 reads is rejected). Trusted there: Lean's compiler and C emitter, the C compiler, the
  organiser's compiled code, and the statements of the theorems the comparator replays with
  `submission`, which rule 4 takes as given when it proves an unfolding theorem; the entry's inline
  and specialise attributes and match shapes steer how the code is compiled, not what it
  computes. And the harness tools (gate, source rule, manifest, renderer, sandbox).
- **The runner and the service**, tested, not proved (the service's replay mode included: it
  re-issues only signatures it already made at the same index; and its `export` and the
  replay-only start mode `--replay` that loads it on the secure machine, which checks every loaded
  signature against `vk` and has no signer, so it re-issues only the signatures it was loaded
  with) ([`tests/`](tests/)).
- **The runner**: the trust anchor is GitHub Actions, the persistent runner `recursion-r7a-01`,
  its secure machine (§6, reached with an SSH key and a pinned host key provisioned on the runner;
  the runner takes the certificate it reports as it would its own, checking only the commit,
  season and solution it names and the badge's digest) and their administrator, who installs the toolchains read-only and keeps the host's namespaces and
  memory scopes. The executor [`benchmark-runner.yml`](.github/workflows/benchmark-runner.yml), pinned
  by commit in each caller, checks out the trusted harness at `RF_HARNESS_COMMIT` and the entry's
  commit as data, never runs the entry's setup, workflows or build scripts, gives each job a fresh
  HOME and Cargo state and a private organiser build, removes them at the end, and uploads the score
  artifact; Yukon reads that artifact. Results are not signed with artifact attestations. The
  runner's labels and hardware record are what the workflow and the runner report;
  `.yukon/benchmark.py` checks them for consistency, which proves nothing by itself. Jobs share
  one persistent host, so the isolation between consecutive jobs is the executor's clean-up and the
  sandbox, not a fresh machine.
- Not trusted: `RecursionFast/Library/`, `RecursionFast/Controls/`, every entry, every prover.

## 12. Known limitations

- **One kernel.** Scores are not cross-checked by a second kernel (nanoda reached 17.6–20.9 GB
  without finishing on the first entries). A Lean kernel bug, or a proof exploiting one, would stand.
- **One machine.** Every official result is measured on one persistent runner (§6), which an
  entry can overfit (its cache sizes, its ISA extensions); the result records its CPU model and
  topology. The machine may change, and results on another machine are not comparable: a new
  runner needs a new baseline.
- **No margin against noise.** Pareto mode retains every valid result, with no improvement
  threshold (§8). Under earlier rules the spread of one entry's score was σ ≈ 1.75 % (measured at
  their smoke shape), so two runs differed by about √2·σ ≈ 2.5 %. At this shape one timed run's
  total is estimated at 0.2–0.5 % per evaluation, but it is not measured on this runner. So a
  resubmission of a frontier entry, or a near-copy, can land on the frontier by noise in prover
  time alone; only its proof size is deterministic.
- **`c_P` is a diagnostic only**: `ref_ns` (316.2 ms) was measured on an earlier dedicated machine,
  so on Yukon `ref_provisional = true` and `c_P`'s drift is recorded but never an ERROR; neither
  moves `S`. A runner in an unusual state is therefore not caught by the calibration.
- **The end of the stream is known** (`M = 16`), and an entry may defer recursion to the last
  step (§7); hashing cannot be deferred. The verifier cap (64 ms) bounds what can be left to the
  verifier itself.
- **The leaf is an emulation, not leanXMSS.** It has the hash count and witness density of
  signature aggregation (`2^17` blocks: about the Keccak calls of 1,400 leanXMSS signatures; 4 MiB,
  16 bytes per permutation), but none of its irregular work (digit-dependent chain lengths,
  checksums, selection) and no per-signature authentication paths.
- **The split between hashing and fixed cost is measured on a proxy.** Fitted on the earlier dedicated
  machine over the previous season's best entry, whose leaf committed one 32-byte digest per hash:
  about 1.6 µs per permutation and a fixed 0.39 s per step. That projects hashing at about 44–55 %
  of a step of about 0.85 s for the best code today. The committed-data leaf commits a different number of words per
  permutation, and with one fixed `n` the split cannot be watched in season. A later season can move
  `n` without a contract change.
- **Short steps weigh fixed costs more.** About 0.4 s of a 0.85 s step is fixed cost, mostly the
  commitment's opening and the recursion.
- **The verifier cap is tighter.** The best entries' `V` averaged 39–41 ms under the previous
  rules, and a larger committed witness may raise opening costs.
- **One timed run, no median.** A one-off stall in one timed step (an OS hiccup) counts in full;
  the entrant's remedy is to resubmit. Determinism is checked once, across two code paths (local
  hashing in the timed run, the service's answers in the secure run).
- **The `final` track allows a final compression wrap**: its intermediate proofs may be up to
  1 MiB, and only the last one is priced.
- **The product favours small proofs over leanVM's own trade-off** (§7): an entry may spend prover
  time on compression further than a deployment would, every step's in `every`, a final wrap in
  `final`. A floor on the priced size (such as `max(|π|, 128 KiB)`) is the documented fallback, not
  adopted.
- **The scored size is `|π|` alone.** A signed file also carries the trace's answers and a
  4,768-byte signature, which a public-hash deployment would not ship; the result publishes the
  whole file size beside `|π|`.
- **The order trusts isolation and determinism.** The timed run is the stopwatch and the secure run
  the evidence: every checked output is one the secure run reproduced byte for byte without `k`,
  every hash it needed answered by the service, and no verifier reads an output before that.
  Leaks **into the timed run** from an earlier run are closed by construction: no entry code sees
  `k` or a statement before the timed run, and there is no later pass for it to help. Within the
  timed run they are not: from step 1's `go` on `k` is in entry hands while later steps' untimed
  start-ups run, and a prover could leave step `i`'s grinding to step `i + 1`'s start-up, which needs
  about 480 bits per hop (`k` and the transcript state) for at most about 30 grinding bits; the
  per-request copies and the per-CPU scrub stand against that. **The secure run's guarantee rests on
  isolating `k` between the two runs** on one machine: missing bits of `k` can be searched against
  one `QUERY`, but not in the 10 s start-ups, which have no socket: the secure run's 16 steps of
  20 s on 8 cores try about `2^31`–`2^36` guesses (`2^27`–`2^32` per step, since each request has
  its own copy of the setup and cannot hand its search to the next), and a verifier can add about
  15 bits inside `v_cap`. So **a leak of about 205–229 bits** of `k` into the secure run recovers
  it in practice (formally, any leak weakens the argument). The known channels below carry about
  30 bits per stream, far below that **only while the per-CPU scrub stays** (without it each CPU's inode
  counters carry about 10 bits: about 160 bits per hop on 8 CPUs and two counters); an unknown wide
  channel could reach it (the `mbind` channel, now closed, carried 6,144 bits). A leaked `k` is
  worse than Fiat–Shamir with a known hash: a certified `V` can contain a check that only a holder
  of `k` passes (the proof supplies `e` and `V` checks `Keccak(e ‖ q) = O(q)` at fixed points, sound
  in the model, the class of `Controls/Backdoor.lean`), which a leaked `k` turns into accept-all
  with a tiny proof; reading `V`'s public Lean source for such a pattern is part of the defence.
  The runner itself holds `k` (a Python string it cannot wipe) until it exits. **On Yukon the two
  runs are on separate machines** (§6), which makes the isolation of `k` structural for the state
  of the machine where timed requests held `k`: none of its files, counters, caches, tmpfs,
  scheduler or micro-architectural state is visible to a secure request, so the channels in the
  tables below reach from a timed request to a secure one only where the secure run stays on the
  runner's machine (a run without a secure machine, where the per-request copies and the scrub
  carry this guarantee as before); between requests of one run, and within the timed run, they
  stand as stated (on the secure machine they join secure requests, and the certificate job's
  build before them, none of which holds `k`). That the two are separate machines is checked (their
  boot and machine ids); whether they share a physical host is the provider's, not checked. The
  secure run's service is a fresh process on the secure machine (`rf-oracle --replay`, §5), started
  after the timed run, which never served a timed request: its heap, allocator and caches, and the
  timing of its answers, owe nothing to the timed requests' traffic. What it is loaded with, the
  stream's service's `export`, is `k`, `vk` and the timed run's signatures with their digests:
  `vk` is public, and the signatures and digests are what the runner's service held in replay mode
  before: a secure request reaches them only through the `SIGN`s it makes, each audited (§6). It
  holds no signing seed (it can only replay: a signature it was not loaded with it cannot make), and
  it reads `k` from its stdin, never from a file, argv or the environment. Still
  open with two machines: **the clocks** (a timed request still stretches its own duration and the
  runner's work after it, which a secure request can read against a timestamp kept in `/setup`;
  the random delay is the only noise; the handover's duration grows with the timed run's
  signatures); **what reaches the secure machine from the runner's**: the inputs, the timed run's
  outputs once reproduced, `vk`, the seconds left of `stream_s` (a function of the timed requests'
  durations, read by the runner there, not by the request), the timing of the SSH sessions, and
  the replay service's state, never to a secure request as `k`; **`k` is on both machines**: on
  the runner's in its service (in replay mode from the `export` on, and stopped at the stream's
  end) and in the runner itself (a Python string, and the `export` it writes, which it cannot
  wipe), which drives the SSH sessions; on the secure machine in the replay service's memory (its
  copy of the key line is wiped after parsing, but its standard input's read buffer is not), a
  process outside every sandbox, under its own memory scope, that a sandboxed request reaches only
  through its socket. A secure request's CPU affinity is the runner's count, but the
  sandbox does not refuse `sched_setaffinity`, so a request may run on more of the secure
  machine's CPUs: it gains speed in a run that is not scored, but whose time is charged to
  `stream_s`, so also room under that cap. A stall of the link between the two machines no longer
  reaches a secure request's answers, which come from the secure machine's own service (§9). The per-request sandbox (a private tmpfs `/work` and a fresh `/tmp`,
  read-only `/setup`) is the same isolation that keeps state between steps inside `π`. The
  channels the runner and the sandbox close (the filter's refusals are one table,
  [`harness/PROVER.md`](harness/PROVER.md) §2; the tests are `tests/harness/test_sandbox.py`'s
  items):

  | the channel (what a request could leave for a later one) | closed by | shown by |
  |---|---|---|
  | the host's dcache: a lookup of an absent name leaves a negative dentry on a disk filesystem or in sysfs, which a later sandbox that sees the directory can time (97.8 % of the bits of 100,000 names read back, about 170 kbit/s per thread, review LR4 H1) | nothing a request or a badge run sees is on the host's disks or sysfs: the binary, the setup, the badge, its libraries and its checked files, every socket directory and the `/proc` masks are the runner's copies on its tmpfs, and the CPU tree is a static copy | 12.: 0.50 of the names read right in every directory a request sees; 0.93 in a work-disk directory bound as a control |
  | the page cache: a disk file's folios keep a shape (a PMD folio after an eviction and a `MADV_HUGEPAGE` fault, small ones after the runner's re-read: 1 bit per 2 MiB of setup in `/proc/self/smaps`, H2) | the tmpfs copies: every byte written, read-only, order-0 pages, resident; `MADV_PAGEOUT`, `MADV_COLD`, `MADV_COLLAPSE` and `process_madvise` refused (a kernel may collapse tmpfs pages whatever the mount says, review R4b LOW 6) | 12.: the folio shape does not move; on a disk file, the control, it shows the written regions |
  | state a tmpfs file keeps that a read-only handle sets: its shared memory policy (`mbind` on a read-only `MAP_SHARED` mapping, read back with `get_mempolicy(MPOL_F_ADDR)`: 6,144 of 6,144 bits across requests, badge runs and the CPU tree's copy, LR5 H1), plausibly page flags (`Referenced`) | no tmpfs file shared across a boundary that matters: every request binds its own copy of the binary and the setup (made before it, the previous one removed: a request could otherwise hand the next one's untimed start-up its work or `k`); every badge run fresh copies of all it sees; every sandbox its own mask files and CPU tree; the `mbind` family refused besides | 13.: with `mbind` allowed for the test, 6,144 of 6,144 bits read back on a shared copy (the control), none after the next request's copy, through a later sandbox's own copies or in a later badge run |
  | the timestamps of the host's device nodes (`null`, `zero`, `full`, `random`, `urandom`, `tty`, bound into every `/dev`, and the host's `/dev/null` as the setup's and the build's fd 0): `utimensat` needs only write permission, and any later sandbox reads them with `stat` (about 100–250 bits per write, R4b HIGH 1) | the `utime` family refused in every sandbox; bubblewrap cannot bind a device node read-only (its read-only remount adds `nodev`, and the node then fails to open), so the six nodes are the only read-write mounts of a superblock other sandboxes see | 11.: every `utime` call fails, by path and by descriptor, and `/dev/null`'s times do not move; the mount table of a request, a setup and a badge run holds no other read-write mount of a superblock the host has mounted (with a read-write host directory, the control, it does) |
  | inotify's rename cookie, drawn from a machine-wide counter that every rename moves (about 15–20 bits per stream, R4b HIGH 2) | inotify (and fanotify) refused in every sandbox | 11. |
  | the replay service's answers | a refused `SIGN` is a REJECT | |
  | the service's refusal log: the first 32 refusals are logged, so whether a request's refusal is still logged (timed) tells how many came before | the count restarts at `replay`, so a secure request reads nothing of the timed run's (the lifetime total stays in `stats`) | `tests/service/test_service.py` 18. |
  | `/proc`'s machine-wide counters; network counters | masked; only Unix sockets | 11. |
  | `/work`'s inode numbers and free space, and the number of inodes the runner stages there before `go` | a tmpfs of its own per request; five staged in every request (placeholders for the inputs it does not get, so a prover counting inode numbers cannot tell a timed request from a secure one, LR4 L1) | 11., 12. |
  | free space; pidfs inode numbers, which count every process the machine started; socket cookies | `statfs`, `fstatfs`, `ustat` refused; no pidfd can be made; `SO_COOKIE` refused | 11. |
  | the autogroup counter in `/proc/self/autogroup`, which every new session moves (about 23 bits per stream before, M1) | `setsid` refused | 12. |
  | the scheduler's per-CPU state of a shared cgroup (`/proc/self/sched`'s `se.vruntime`, about 10 bits per CPU, M2) | each sandbox in a transient systemd scope of its own; a benchmark where the caps would fall back to `prlimit` (every sandbox in the runner's cgroup) is an organiser ERROR | |
  | the per-CPU inode counters behind pipe, socket and memfd inode numbers | moved to a fresh batch at a random offset on every CPU before every request and every badge run ([`harness/tools/scrub.c`](harness/tools/scrub.c), about 0.1 s, `scrub_s` in each request's record), so that no judged run hands its answer to the next either; it covers the CPUs the runner can pin itself to, and neither the runner's cgroup nor the user manager's slice, where a request's scope runs, had a cpuset on the earlier dedicated machine, and this is not yet checked on the Yukon runner (a cpuset on the runner's cgroup alone would leave CPUs unscrubbed, which the runner does not check) | 11. |
  | the service's connections: a slot, an unread answer, a descriptor parked in a receive queue, a connection queued in the listen backlog and never accepted (served after the request's death, R4b LOW 4) | after every request `drop` closes every connection, the queued ones too, and the runner requires none left; `sendmsg` and `sendmmsg` refused, ancillary data refused | `test_request_filter.py` 3.; the service's unit tests (`drop` empties a backlog of 40) |
  | the service's allocator and threads: glibc's arenas and its cache of thread stacks follow how many threads an earlier request kept busy (about 5 bits, R4b LOW 5) | one malloc arena, a fixed mmap threshold, 32 workers started with the service (none per connection) | |
  | the request directories' names | random | |

  Left open, from a timed request (which knows `k`) to a secure one, or from one request to the next
  (each an upper estimate for a writer that spends its untimed time on it; none measured; open for
  the organiser's decision, below):

  | the channel | at most | the noise on it |
  |---|---|---|
  | **the machine-wide batch counters** behind pipe, socket and memfd inode numbers: the batch a CPU takes next counts the batches taken machine-wide, which a request moves by making inodes on every CPU (about 1.5 ms per batch of 1,024 on one CPU: about `2^17` batches in one step on 8 CPUs, `2^21` in all 16 timed steps) | about 5 bits per counter from one step's work, about 9 from all 16 timed steps' (`log2` of the batches over the noise's 4,096: `log2(2^21 / 2^12 + 1)`); the two counters together about 16 bits per stream, the writer's time split between them (`2^20` batches each, 8 bits each). With `[0, 256)` (until the final review's follow-up) these were 9, 13 and 24 bits | before every secure request the scrub takes a uniform random number in `[0, 4096)` of fresh batches of each kind (the season's `[stream] scrub_batches`; review R8 HIGH 1; about 10 s per secure request, §9; the smoke keeps 256 for its time limits), so a secure request reads the count under at least one draw; the first secure request can decode it and re-encode it for the later ones (review R4b NIT 7), so later draws add nothing |
  | **the clocks**: a timed request stretches its own duration (up to `ready_s + step_s` = 30 s), and a request can slow the runner's off-clock work after it (its `/work`'s walk, the next copies); a secure step reads the clock against a timestamp kept in `/setup` (badge runs come after every request, so their durations reach none) | about 11 bits per stream: `log2` of the stretch the benchmark job allows (`PART_S` = 3,840 s, of which `stream_s` = 2,000 s is the entry's time) over the noise | an untimed delay before each secure request, uniform in `[0, 2)` s from the CSPRNG |
  | **the service's heap**: one arena's free lists and top, which a request's allocations shape (everything from 128 KiB up is a fresh mapping) | a few bits | none |
  | **the service's refusal log within the secure run**: the count restarts only at `replay`, so whether a secure request's refusal is still logged (timed) tells how many earlier secure requests were refused (a refusal other than MISMATCH is not a REJECT) | about 5 bits per stream (32 logged); a secure request has no `k` to pass on | none |
  | **micro-architectural state** (CPU caches, predictors), not cleared between requests | not estimated | the calibration runs between requests disturb it |

  `sysinfo(2)` (load averages, process count, free, shared and buffer memory, all machine-wide;
  masked in `/proc/loadavg` and `/proc/meminfo`) fails with ENOSYS in every request since review
  R8 HIGH 1; `prover setup` and the badge keep it (the Lean runtime calls it), and neither is read
  by a later request through it.

  **What a leaked bit is worth.** Into the secure run these channels can carry `k` (above). Within
  the timed run they matter for state an output must reproduce: the one search whose answer a
  timed step could take from an earlier one's untimed start-up is grinding (a proof-of-work nonce,
  searched in a fixed order, PROVER.md §4), and each leaked bit of it buys one free grinding bit at
  the same timed cost, which an entry can trade for fewer queries in its proof. The review's model
  of a WHIR-like final proof (review R8 HIGH 1) gives about 1.1–2.8 KiB of `|π_16|` per grinding
  bit. `S` is proportional to `|π_16|` (§7), so a leaked bit is worth about 0.4–1.3 % of `S` at a
  final proof of 209–294 KiB (leanVM's published sizes), more for a smaller one (0.9–2.2 % at 128
  KiB). Such a hop needs `k` and the transcript state at the next step's start-up, about 480 bits,
  far above what the channels above carry. **This residue is open**: the organiser has not
  accepted it, and it is listed for the organiser's decision with these estimates, measured by no
  entry yet.

  A request can tell its run and its step from counters that advance with every sandbox (unique
  mount ids, namespace inode numbers, the network namespace's cookie, the inode numbers of the
  runner's tmpfs) and roughly from the clock; nothing it wrote passes through them: the number of
  sandboxes and of copies the benchmark makes before a request does not depend on the entry (all
  three judged runs of a proof are made even after one fails, and the canaries of outputs 1 and 2
  are checked even once the track `every` is lost; before review LR5 L1 a verifier crashing on
  chosen intermediate outputs changed it, about 5 bits). Its outputs' sizes and `V` are the entry's
  and reach the result, not a later request.

  The price is determinism: a prover whose output depends on thread timing or fresh randomness
  fails the byte comparison.
- **A global out-of-memory kill is reported, not judged.** A request killed by the OOM killer
  reads `killed: out of memory (cap …)` only when its scope's `memory.events` (its usage reached
  `MemoryMax`) or its peak at the cap say so; a kill of the machine's OOM killer below the cap
  reads `killed (SIGKILL) by a global out-of-memory kill …`, and one the runner could not tell
  `killed by the OOM killer (…; its cap's, or possibly a global OOM …)`. Either is still the
  request's failure (a REJECT at `request` or `secure-run`); the caps of §9 are meant to leave the
  machine room, so a global OOM is the organiser's question: such an entry is run again.
- **A trace is not size-capped beyond `file_cap`.** The caps count `|π|`; an accepted proof's trace
  (at most `qV ≤ 2^16` queries of at most `2^20` bytes, all asked by `V`) is bounded only by the
  file cap. Its queries are a function of `vk`, `c`, `π` and the answers, so it moves no data out of
  `π`. Asking them takes `V`'s time, which `v_cap` bounds where `V` is capped: the final output,
  and every output for the track `every`; an intermediate output of an entry scored in `final`
  only is accepted or rejected but not `V`-capped. An output `acc` rejects is sized by its whole
  file. A signed proof is one `SIGN`, whose request body the service caps at 16 MiB, below the
  `qV · 2^20` bytes `acc` admits: an entry whose honest traces are larger can be complete in the
  model and still unable to sign them.
- **`k` is revealed to the timed run.** No signature can be made with it alone: the signing seed
  never leaves the service (on Yukon, the runner's: the replay-only service on the secure machine
  has `k` but no seed), and replay mode re-issues only the timed run's own signatures (signing
  the same digest at the same index twice gives the same signature). What `k` must not reach is the
  secure run (above).
- **Not adopted this season** (from the review of these rules): a paired, interleaved confirmation
  run of a candidate against the track's best entry; a proof-size cap inside `acc` (the caps are
  the runner's, so `acc` itself accepts larger proofs); per-signature digit vectors drawn per run;
  a public, unkeyed hash in place of the signed oracle, which is how leanVM deploys and would need a
  new contract.
- **The score's form and constants** (the product `P_total · |π|`, which has no size scale; the
  caps, `n`, `M`) are the organiser's choices for this season, set from the previous season's entries
  and leanVM's published proof sizes (209–294 KiB), not from entries measured at this shape.
  `stream_s` binds only in the corner where an entry uses nearly every cap at once (§9).
- **Malformed and crafted inputs are not tested, and `acc` has no time bound.** The benchmark
  checks the entry's own outputs and the statement canaries only. Inputs assembled from published
  parts (for example a deep chain of nodes over public signed leaves) took an earlier entry's `acc`
  68–183 s before its authors bounded it; nothing in the rules bounds what such an input costs a
  third party who checks it.
- **The service is trusted runtime**: a bug that signs a wrong answer, reuses an index or exposes
  the key would be accept-all.
- **On paper, not in the kernel**: that the signature's chain starts are pseudorandom, and the
  bounds on the probabilities of the walk's collision and chain-inversion outcomes (the per-run
  reduction to them is kernel: `Forgery.reduce`, then `eufReduce` from EUF-CMA to a collision or
  the honest chain value below every revealed position, given the service's signing transcript,
  `Transcript`: the reference signer's signatures, one message per index; the model has no
  signing oracle), lazy sampling against a random function, randomised adversaries (an average of
  deterministic ones), and the PRF step from the random oracle to the keyed deployment. Also:
  * that `T` is the service's **complete** transcript (not a hypothesis: the empty transcript meets
    `Transcript` and `Honest` for every run);
  * that the reductions are **efficient**: the collision finder runs the walk, `2M - 1` runs of
    `S.E` (each within its proved fuel) and `2(M - 1)` runs of `acc` (the `Rel` checks of the node
    witnesses), besides leaf checks of at most `2^21` hashes each; `acc` runs `V`, whose time the
    contract does not bound (only its queries), so the reduction is efficient only if `V` runs in
    bounded time on every input within the caps;
  * the **union over the `M` outputs** for the track `every`, each output's walk bounded alone
    (`Σ (2i - 1) = M²` members, `Contract/Security.lean`).
  The composition across the stream is kernel for one deterministic query program against the
  lazily sampled oracle and one accepted output, given the service's signed traces
  (`compose_prob_stream`, `compose_prob_stream_signed`, `compose_prob_stream_wots`,
  `compose_prob_stream_wots_runner`).
- **`KS` is textbook knowledge soundness only for adversaries that ask the verifier's queries
  themselves**: its extractor also reads the verifier's answers, so for an adversary that leaves
  fresh queries to the verifier it is weaker than the textbook notion (`Controls/Security.lean`,
  `lucky_ks`). Completeness does not close the gap: joined with the witness-sending decision such a
  verifier is complete (`Controls/MaskedLeaf.lean` certifies a verifier extracted from its own
  query's answer). The deployment's normalisation does: in the secure run every signed answer is
  in the run's log (`SIGN` computes the
  answers it signs), so the run as a whole, the prover together with the service's evaluations,
  is of the normalised kind; the composition matches every signed trace to that log or reduces it
  to a forgery (`Library/Compose.lean`).
- **Efficient extraction** is claimed only for proofs up to 128 MiB and logs whose queries are
  below `2^64` bytes each and whose tape is at most `2^64` words (about `2^61` entries); beyond,
  `KS` holds with an unconstrained extractor. (One query of `2^64` bytes takes a log out of the
  domain; `acc` rejects any query above `2^20` bytes, so no accepted trace has one.)
- **The source rule raises the bar; it is not a proof** that no elaboration-time code runs. Such
  code no longer reaches the badge (gate rule 4 compiles it from the kernel's terms); it can still
  forge what rule 4 reads to steer the compilation (inline and specialise attributes, match shapes,
  the bodies Lean's equation generator starts from), which changes how fast the badge's code is,
  not what it computes nor which definitions are compiled (only the kernel's closure of
  `submission`), and it runs, sandboxed, during the entry's build. That holds because rule 4
  accepts nothing else that makes the compiler read a declaration other than by its kernel value
  (§10: `casesOn` tags only on core's constructions, smart unfolding off, native reduction and the
  compiler's own names refused); a bug in Lean's compiler, or a panic (which does not reject), is
  trusted.
- **A provisional certificate's badge is not kernel-backed**: rule 4 takes the statements of the
  theorems the comparator replays with `submission` as given; when the comparator did not accept,
  or gate rule 1 found `sorryAx` (PROVISIONAL, never ranked), they, and `submission` itself, are
  unchecked.
- **Per-step service traffic is not published** (the service keeps lifetime totals only).

## 13. Consequences that bit real entries

From the first two certified entries (`spartan-srom`, `flock-recursive`) and the organiser's toy
prover. Their timings were measured on GitHub-hosted runners with a different chain hash, so they
are indicative only.

- **Size counts as much as time.** `S = P_total · |π|`: a proof 1 % smaller is worth a prover 1 %
  faster, at any size (§7), and on the Pareto frontier a smaller proof can stand at a slower time (§8). Weigh a final
  compression wrap in `final`, or smaller per-step proofs in `every`, by the ratio of the bytes saved to the
  time added, not by bytes.
- **The verifier cap is per proof and includes parsing.** The first recursive entry's verifier
  took about 500 ms per check; the optimised lvm2-style entries about 40 ms. A recursive `V` that
  re-checks history grows with the stream and breaks the 64 ms cap.
- **Your verifier's start-up is on the stream clock.** Each output starts three badge processes
  (one per judged run: 48 per stream) and the canaries two more, each start-up capped by
  `badge_start_s` (16 s); one entry's `V` took 11.7 s to initialise on a runner.
- **Determinism is a rule.** Seed every randomised choice from the inputs and the oracle's answers;
  search grinding nonces in a fixed order and take the first; never let the thread schedule pick
  between valid outputs. One-time signature indices follow the order in which `SIGN`s arrive, so
  issue your `SIGN`s in an order fixed by the inputs (not from racing threads: indices follow the
  order in which concurrent `SIGN`s complete). Run your prover twice locally and compare the bytes.
- **The certificate build is tight**: a 199-module entry used 968–984 s of the 1,200 s cap on a
  4-vCPU runner (on Yukon the build runs on the secure machine, §6, larger than the runner). The gate compiles the code `submission` reaches inside its 120 s and the badge
  build compiles that C as one file inside its 180 s (an 819-module entry, 3,636 definitions in that
  code, 45 MB of C: the gate about 96 s in all, 66 s of it before rule 4, and the badge build about
  120 s, on an organiser workstation), with the
  objects of the organiser modules the entry imports beyond the precompiled closure
  (`RecursionFast`, the CompPoly roots, `Mathlib.Tactic`); `import Mathlib` does not fit.
- **Every step is a `2^17`-block leaf** (about `2^18` permutations, 4 MiB of data to commit to)
  within `step_s = 20 s`, in the secure run too (where every answer is a round trip to the
  service, on Yukon on a second machine: batch your queries; size thread pools from the
  affinity, as `nproc` does, not from `sysconf` or `/sys`, which show that machine's larger count),
  and more if
  you defer recursion. Test the secure run's time, not only the timed one.
- **`queryCap` is per query**: a transcript that absorbs a long message in one query (a Ligero row
  of 1.57 MB at the earlier `n = 2^18`) is refused by the service and the proof fails. Absorb in
  pieces.
- **A signed child restates every byte its verifier hashed**: a signed `n = 16` leaf was 538,698
  bytes for a `π` of 143,711. Sending children in the clear does not scale.
- **`errorCap = 2^-128` excludes plain GF(2^128) sumcheck** (a degree-2 round costs `2^-127`):
  draw challenges from a larger field (the recursive entry used GF(2^256) and claimed
  `15/2^132`), or repeat.
- **The extractor budget fits unique decoding only.** The fixed `2^48` steps cover a quasi-linear
  Reed–Solomon decoder of the about `2^29` symbols a node extractor decodes
  ([`Extractor.lean`](RecursionFast/Contract/Extractor.lean), the budget); a list decoder
  (Guruswami–Sudan, about `n² ≥ 2^58` field operations at that size) does not fit. A port of a
  proximity-gap PCS (leanVM's WHIR, FRI) must extract within the unique-decoding radius: choose its
  parameters for unique decoding, not list decoding.
- **`acc` takes the submission**, so a recursive `V` cannot call it: restate it and prove the two
  equal; mirror every conjunct.
- **`ε` and `δ` must not block compilation**: the badge compiles `submission`; a `noncomputable`
  real literal fails the badge build. Write them as casts from `ℚ≥0`.
- **Compiled `ByteArray.data` copies the array**: a parser reading through it is quadratic (88 s on
  539 KB). Read in place (`b[i]`, `ByteArray.get!`) or use the library's twins.
- **The kernel is slow on evaluation** (Keccak-256: about 11 s per permutation for the contract's
  `keccakF`, about 0.4 s for the word-level twin of `Library/KeccakFast.lean`); large case splits
  or `decide` over concrete words can exhaust the kernel cap. Prove symbolically.
- **Assemble with binutils 2.42** (Ubuntu 24.04's, as on the Yukon runner): GCC 15's `.base64`
  and newer directives do not assemble; [`harness/tools/asm-compat.py`](harness/tools/asm-compat.py)
  rewrites them. The runner (§6) is a Zen 4 EPYC 9R14 (AVX-512 among its extensions) but may
  change: dispatch on `cpuid` with a portable fallback; a `SIGILL` fails the run.
- **The setup is in memory while it runs**: `/setup` is a tmpfs charged to the setup's 8 GiB cap,
  so a 4 GiB setup leaves 4 GiB for the setup's own process; and the prover binary counts toward
  `setup_cap` with it. In a request `sysinfo` fails (ENOSYS) and `sendmsg` fails (EPERM): size
  buffers from the season's caps, and talk to the service with `write`/`send`.
- **Memory**: the 8 GiB cap counts `/tmp` and `/work` (a Spartan+Ligero leaf prover peaked at
  15.1 GiB at `n = 2^16`, 2.47 GiB after restructuring; an lvm2-style GKR prover peaked at 8.2 GiB
  at `2^20` hashes under the old 11 GiB cap). Stream the leaf's hashes in batches if they do not
  fit.
- **Fiat–Shamir must bind the statement**: the canaries flip a statement bit and substitute other
  statements.

## 14. Checking locally

Local runs are not results: only the track's workflow on the Yukon runner produces an official
score. In your own clone (never on a shared package tree):

```sh
lake exe cache get          # Mathlib from its cache
lake build                  # the contract, library and controls
```

The Yukon adapter runs a track's whole evaluation, as the workflow does:

```sh
bash .yukon/setup.sh                 # the pinned organiser build, proof checkers and service
bash .yukon/run.sh final --smoke     # the smoke's small shape (below); never an official score
bash .yukon/run.sh final             # the season's shape; refuses any machine but the Yukon runner
```

It needs Linux x86-64, `bubblewrap` with unprivileged user namespaces (on Ubuntu 24.04:
`sysctl kernel.apparmor_restrict_unprivileged_userns=0`), a systemd user manager for the memory
caps, a tmpfs for the runner's copies (`/dev/shm`, with room for the setup), Rust (pinned by
`service/rust-toolchain.toml`) and Ubuntu 24.04's GCC 13.3 and binutils 2.42, the Yukon runner's.
The adapter refuses `RF_ALLOW_PRLIMIT`, `RF_TEST_BADGE_HOST_ROOT` and `RF_TEST_OVERRIDES`, smoke runs
included. Outside Actions it reads the entry from this checkout's `submissions/<track>/`; on Actions
it requires the pinned trusted harness and a separate solution checkout (§8).

The harness can also run directly, on any root and with any season file:

```sh
harness/org-setup.sh "$PWD"                                     # organiser build, tools, allowlist, manifest, service
set -a; eval "$(harness/ci/build-kernels.sh "$HOME/rf-kernels")"; set +a   # comparator + lean4export
python3 -I harness/evaluate.py all --entry PATH/TO/ROOT --org "$PWD" \
  --work /tmp/rf-work --out result.json --season harness/smoke.toml   # --work must not exist
```

Without a systemd user manager the sandbox falls back to `prlimit`, under which the benchmark stops
with an organiser ERROR, since every sandbox would share the runner's cgroup; set
`RF_ALLOW_PRLIMIT=1` to run anyway (then the setup's and the build's private tmpfs are not capped
either: an address-space limit does not count tmpfs pages), which the result records and
`aggregate.py` refuses as an organiser ERROR unless the tests' `--allow-test-overrides`; the tests'
stand-in badge with the host's /usr, `RF_TEST_BADGE_HOST_ROOT=1`, also needs `RF_TEST_OVERRIDES=1`.
`evaluate.py all` also benchmarks a PROVISIONAL certificate; the Yukon adapter runs
`evaluate.py cert` and `evaluate.py bench`, the two halves, separately, and benchmarks only a fully
checked certificate.

`harness/smoke.toml` is a small shape (4 steps of 6 blocks each; the season's size caps, its own
verifier and time caps: its `v_cap` is 128 ms, because the toy's witness-sending `V` grows with the
stream and a smoke may run on shared runners, its `[certificate] build_s` 600 s (the season's
1,200 s), its `step_s` and `stream_s` its own, 60 s and 300 s); `harness/season.toml` is the real
one. Its fingerprint is `"any"` and its `c_P` drift is not enforced (§6), so it runs on any machine
that meets the requirements above, at that machine's speed, not the Yukon runner's. The
witness-sending example of §2 is REJECTed at this shape at step 1 by `pi_cap`, as expected.
[`harness/local-season.py`](harness/local-season.py) prints a copy of the season file named as a
local run.

Set `RF_HARNESS_COMMIT` when the checkout is not a git checkout. `harness/ci/build-kernels.sh` holds the
kernels' pins; [`scripts/tools.env`](scripts/tools.env) sets the variables from `RF_KERNELS` instead.

## 15. Submitting

Submit through Yukon: `yukon setup --track final-proof-size`,
`yukon run --track final-proof-size` and `yukon submit --track final-proof-size` (likewise with
`max-proof-size`). A submission changes only the track's entry directory, `submissions/final/` or
`submissions/every/`, never the contract, the harness, the
adapter or the workflows. Notes for readers (`NOTES.md`: the idea, the result, what failed and why,
what to try next) may sit in the entry directory; the evaluation ignores them. Yukon owns the
submission pull request and its acceptance; what it reads is the score artifact the executor
uploads (§8).

**Score breakdown (optional, display only).** Yukon can show a self-reported split of prover time
and proof size on the leaderboard and in the submission's detail view. It is not part of the rules:
the harness never reads it, it never affects a verdict or a score, and Yukon's note parser
validates the block and is authoritative if anything below disagrees.

Report only what you measured. Omit either metric, or the whole block, rather than estimate, model
or apportion one. Give shared components their own label (commitment Merkle paths and opened rows
that serve both the leaf and the recursion, or a commit or opening phase run once for both); never
split a shared WHIR/commitment cost arbitrarily between `Keccak leaf` and `Recursion`. Say in
`method` what you measured, on which machine, and over which steps.

`prover_time` splits `P_total`, the timed run's total (§7); `proof_size` splits the scored size,
`|π_M|` in `final-proof-size` (`final`) and `max_i |π_i|` in `max-proof-size` (`every`). Yukon
automatically scales your reported percentages against the official verified `P_total` and proof
size in the detail view, so percentages alone are enough. Label parts as your prover and proof
format actually divide them (in `final`, step `M` can be a pure node with `0%` Keccak leaf).

Put the block at the top of the `--note` / `--note-file` body, which `yukon submit` places after
its `Model:` and `Harness:` lines; list views cut notes at 2,048 characters. The block is:

- one line ```` ```score-breakdown ```` with nothing else on it, and a closing line ```` ``` ````;
  a second ```` ```score-breakdown ```` line anywhere in the note disables both;
- one JSON object of at most 2,048 UTF-8 bytes with only these keys: `version` (the number `1`),
  `method` (optional, 1–120 characters, no newlines or control characters), and at least one of
  `prover_time` and `proof_size`;
- each array 2–10 objects with only `label` (1–48 characters, no control characters, unique
  ignoring case) and `pct` (a number, decimals allowed, 0–100), the `pct`s summing to 98–102.

If any check fails, Yukon shows no breakdown and the block appears as plain code in your note. An
illustrative `final` example showing both a multi-stage `prover_time` split and a `proof_size`
split (omit either array if you did not measure it):

```score-breakdown
{
  "version": 1,
  "method": "stage timers across all steps on Zen 4 (final track); proof format section bytes for step M",
  "prover_time": [
    { "label": "Recursive steps: Keccak tree GKR", "pct": 48.0 },
    { "label": "Recursive steps: WHIR open & Merkle", "pct": 10.1 },
    { "label": "Recursive steps: commit (encode + hash)", "pct": 5.8 },
    { "label": "Recursive steps: witness, sponge & typed", "pct": 12.0 },
    { "label": "Final step: WHIR L0 & payload grind", "pct": 13.7 },
    { "label": "Final step: commit, sponge & other", "pct": 10.4 }
  ],
  "proof_size": [
    { "label": "Merkle sibling labels", "pct": 45.6 },
    { "label": "Merkle opened rows", "pct": 32.9 },
    { "label": "Sponge GKR rounds", "pct": 7.3 },
    { "label": "WHIR final poly & folds", "pct": 7.0 },
    { "label": "Typed zerocheck & header", "pct": 7.2 }
  ]
}
```
