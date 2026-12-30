# Vendored leanVM code (leanVM fdb317982, MIT OR Apache-2.0; LICENSE-MIT, LICENSE-APACHE copied from its root)

| crate here | leanVM path | `src/` |
|---|---|---|
| `crates/parallel` (`experimental_parallel`) | `crates/experimental_prover/parallel` | byte-identical |
| `crates/primitives` (`experimental_primitives`) | `crates/experimental_prover/primitives` | byte-identical |
| `crates/pcs` (`experimental_pcs`) | `crates/experimental_prover/pcs` | byte-identical |
| `crates/keccak_gkr` (`experimental_keccak_gkr`) | `crates/experimental_prover/keccak_gkr` | byte-identical |
| `crates/verifier` | `crates/verifier` | byte-identical |
| `crates/keccak256` | `crates/keccak256` | byte-identical |
| `crates/fiat_shamir_prover` | `crates/fiat_shamir_prover` | byte-identical |

Check: `diff -r ~/leanEthereum/leanVM/crates/experimental_prover/pcs/src crates/pcs/src` (and so on) prints nothing.
File headers (the flock-core / Hashcaster credits and copyright lines) are kept as written.

Edits outside `src/` only:

| file | edit | why |
|---|---|---|
| `crates/*/Cargo.toml` | `[dev-dependencies]`, `[[bench]]` dropped; `license` added; features `test-util` (primitives) and `bench` (keccak_gkr) kept as empty names, never enabled; the macOS-only `libc` of `parallel` dropped | offline, std-only: no crates.io dependency (rand, sha3, bench_harness, isa, allocator/jemalloc, tracing-subscriber stay out) |
| `crates/tracing` (new) | a no-op `info_span!` with `.in_scope`/`.entered`/`.enter`, fields evaluated by reference | leanVM's only `tracing` use (35 sites); the real crate would pull `tracing-core` and its global dispatcher into the `.s` |
| workspace `Cargo.toml` | `[profile.release]` fat LTO, one codegen unit, `panic = "abort"` | one LLVM module per tier for `--emit asm` |

Not vendored: `lean_vm_core` (Route B has no VM) and `stable_prover/*`.

## Edits to vendored `src/` (from R0, 2026-11-22)

The table above held until R0; these crates' `src/` now differ from leanVM by the edits below only, each marked
`lvm6` in a comment at the site. Every edit is a seam: with `fs6::v6()` off (the default) leanVM's flows are
byte-identical to leanVM's (checked: `smoke 14` gives P1's proof hash `20706a33…e5c7` and verifies natively).
`diff -r` against leanVM shows exactly these hunks.

| file | edit | why |
|---|---|---|
| `fiat_shamir_prover/src/transcript.rs` | `ProverState` holds `Backend::{Sponge, Chain}`; new `ProverState::v6(fs6::Transcript)` (sets `fs6::set_v6(true)`), `into_v6`, `chain`, `add_commitment`; every method dispatches: chain mode absorbs scalars/caps into `BODY`, `grind(g)` = `G(g)` (least nonce; `g = 0` nothing), `sample` = the pending ground draw, else `G(1)` if anything is pending or no group is open, else `D(1)`; `grind_sample` = least nonce that passes and is usable; `hint_merkle` writes leaf ‖ siblings to `BODY` and records V's leaf/node queries; `add_root` panics in chain mode | FORMAT6 §3–§5 (M1 D1/D2) behind leanVM's API, so pcs/keccak_gkr call sites are unchanged |
| `fiat_shamir_prover/src/lib.rs` | `grinding_bits` is a fn: v6 mode → `fs6::params::grind_for` (least `g ≥ 1` with `8c ≤ 7·2^g`, PARAM's rule), else `verifier::grinding_bits` (leanVM's `⌈log₂c⌉−3`); no longer `const` | FORMAT6 §6 grinds (`s` G(6), rounds G(2), `β` G(2), `r_seg/r_lane` G(3)) from the same call sites (R2's request) |
| `fiat_shamir_prover/Cargo.toml`, `pcs/Cargo.toml` | `fs6` path dependency | the seams |
| `pcs/src/merkle.rs` | `MerkleBuilder::new_committed`; v6 mode (`o6`): no cut, leaves = the trailing committed words of a row (no zero image) hashed through the oracle on the absorbing worker's connection, `finish` builds whole levels up to `fs6::log_cap_for_height` (P18: caps 2^7,6,5,5,5); `CutTree::commitment()` (root or cap), `open` returns committed-word leaves and siblings below the cap; `root()` panics in v6 mode | FORMAT6 §5 (368 B / 256 B leaves, caps, no root), oracle Merkle batched by levels |
| `pcs/src/whir.rs` | `config_for_rate`: v6 mode → `fs6::params::frozen_whir` (params6.json) or an error, never the f64 search; `Commitment.cap`; `commit` passes `n_lanes` as the committed words; the level commitment is sent with `add_commitment(tree.commitment())`; `LigeroWitness::root` `allow(dead_code)` | D1 frozen parameters (P1 §5); caps |
| `pcs/src/whir_config.rs` | `TAIL_GRINDING_BITS` uses `verifier::grinding_bits` | `fiat_shamir::grinding_bits` is no longer `const` |
| `keccak_gkr/src/batch_bench.rs` | `add_commitment(&commitment.cap)` | caps |
| `keccak_gkr/src/lib.rs` | one line: `pub mod tree;` (R2) | the tree batch |
| `keccak_gkr/src/tree.rs` (new, R2) | FORMAT6 §6.2: heap witness (`Tree`: rows, raw slots 0–7, middle at 8–32), the start (`δ`, `ρ`, `D^b`, `u`, `o₄…o₂₄`, then `Witness::prove`'s first claim with the middle at slot `8+l`), the middle opening on slots `8+l`, the input opening (constants off with the post-layer `r'_seg`, 4 low + top + 6 slot rounds, `pw^P/pw^L/pw^M`, 64 slices); calls leanVM's `prover::prove_layer` and `crate::first` unchanged; `open.rs`'s private round helpers copied verbatim; dev `Tamper`, `Tree::forge` | BLUEPRINT §2.3 v3; `prover.rs`, `open.rs`, `witness.rs`, `protocol.rs` untouched |

New crate `crates/fs6` (lvm6's own, not leanVM's): FORMAT6's codec, oracle (moved from the binary), transcript,
Merkle, frozen params, schedule and KATs. Binary: `oracle.rs` re-exports `fs6::oracle`; `stream.rs` is R4's driver;
`smoke6` mode; `kat` runs FORMAT6 KATs.

## Changelog

The [full changelog through Relay](https://github.com/Layr-Labs/recursion.fast/blob/ff3292a568230041072799f1384bbaad993a5ccc/submissions/final/prover/PATCHES.md#changelog) is available at the pinned parent. [Fleet notes](../NOTES.md) describe the changes to this version. The assembled code and the Rust source are included here.
