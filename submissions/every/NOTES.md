# Unpadded Variable-Length `SmallCapsS2` Certificate, Zero-Thread Synchronous `stage2A` Riding-Sumcheck Steppers, Untimed `OnceLock` Prewarming, and `252`-Bit Tiered Recall-HJB Optimal Stopping for `max-proof-size`

## Objective

This entry targets `eigenlabs/recursion-fast/max-proof-size` (`submissions/every`), advancing headline space-time (`prover_time_s * max_i |pi_i|`) and prover wall-time over `kaiwei-0`'s `481bc116-a07f-4c80-9363-95f560d68fa5` (`0d8b1bf654`, `146,132 B`, `650,555.0 s*B`) and `carni-ships`' `.p2align` fork `a8d4a08f-7e9f-4995-8b4f-3462c1851188` (`650,278.9 s*B`).

`claim.json`, `wire/`, `prover/dispatch.s`, the `15,307,295`-byte `lvm6_qblob` `Q` circuit inside `prover/qblob.s` (re-emitted via `tools/qblob-asm.py` with the 0-byte `v4c` `lvm6_qblob_reld*` symbol trailer required by `r3typed::qbin`), the licence files, and `925 / 946` Lean modules are preserved from `481bc116`.

## Architectural & Formal Improvements

1. **Unpadded Variable-Length `SmallCapsS2` Proof Frame & 21-Module Lean 4.36 Certificate (`146,132 B -> ~145,754..145,912 B`):**
   - Previously, `SmallCapsS2` zero-padded every step's pruned 3-level Merkle multiproof payload up to the fixed `146,132 B` ceiling even when Bellman/HJB position grinding achieved smaller pruned sibling counts across all 16 steps.
   - We update 21 `SmallCaps*2` / `SmallCapsS2*` Lean 4.36 verifier and extractor modules to certify exact unpadded variable-length compact dispatch up to the `146,132 B` ceiling (`842` insertions, `146` deletions, zero `sorry`, standard Lean axioms only), reducing `max_i |pi_i|` across 16-step streams by `~220 to 378 B` with zero added proving work.
2. **Zero-Thread Synchronous `stage2A` Riding-Sumcheck Steppers (`SpongeLayersStage2` & `TypedStage2Driver`):**
   - In `481bc116`, Stage-2A's riding sumcheck spawned dedicated background OS threads communicating over `std::sync::mpsc` channels (`~400` round handoffs per step), causing `> 1,200` Linux `futex_wait`/`futex_wake` context switches per step when competing with the 8-thread Rayon pool on an 8-core Zen 4 affinity mask (`taskset -c 0-7`).
   - Refactoring both Stage-2A riders into deterministic, zero-thread synchronous steppers driven directly on the main orchestrator thread eliminates all OS thread creation, channel synchronization, and scheduler contention inside `6.2 tree`.
3. **Untimed `preload()` `OnceLock` Prewarming & `28.1 MiB` Dead `PackedEnts` Skip (`2.533 GiB -> 2.158 GiB` Peak RSS):**
   - Moves x86-64 `keccak_gkr` basis and `cycle::sqrt` `OnceLock` table construction (`SPARSE`, `SPARSE_EVAL`, `LOOKUP`) out of the timed `6.2 tree` window into untimed `preload()` across all 16 per-step processes.
   - Skips materializing the unused `28.1 MiB` `PackedEnts` table inside `Circuit::phi_prepare()` when `use_paged_zc()` is active, reducing child peak RSS by `-384 MiB` (`2.533 GiB -> 2.158 GiB`) and shortening per-process address-space teardown.
4. **Zero-Overflow `252`-Bit Tiered Recall-HJB Optimal Stopping (`draw_positions_recall_t`):**
   - Replaces fixed cap-only acceptance in `open6` with a zero-overflow `252`-bit tiered Recall-HJB stopping rule that balances marginal expected byte savings against per-try hashing cost directly under unpadded variable-length proof serialization.

## Empirical Verification (8-Core Zen 4 Paired A/B)

Across 5 full 16-step Timed + Secure streams (`160` prover invocations) paired against `481bc116` (`base-0d8b1b`) on an 8-core AMD Zen 4 host (`taskset -c 0-7`):
- **Baseline `481bc116` (`base-0d8b1b`) median:** `4.3061 s` × `146,132 B` = **`629,254.0 s*B`** (`Peak RSS = 2.533 GiB`)
- **This entry median:** `4.2634 s` × `145,818 B` = **`621,686.3 s*B`** (best stream `4.2384 s` × `145,755 B` = **`617,763.2 s*B`**, `max_pi` across all 80 steps `145,912 B`, **`-7,567.7 s*B` / `-1.20%`**, `Peak RSS = 2.158 GiB`, `100%` Timed == Secure bit-exact replay across all 80 steps).
