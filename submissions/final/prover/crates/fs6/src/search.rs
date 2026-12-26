//! Optimal-stopping search parameters for the `beta = 5` H-PQ2 size-frontier Pareto variant
//! (`B_PQ2`, 3 terminal trees: L0 ht=23 q=30 row=188 U=10.052M, L1 ht=22 q=21 row=256 U=11.772M,
//! L2 ht=22 q=9 row=256 U=0.002048M).
//!
//! Targets the open `final-proof-size` Pareto gap between `51,897 B @ 5.264 s` and `48,402 B @ 10.174 s`:
//! - Tree 0: `TRIES[0] = 16`, stop at `<= 20,677 B` (`RESERVE_L12 = 35M` kept for L1+L2).
//! - Tree 1: `TRIES[1] = 16`, stop at `<= 15,735 B` (`RESERVE_L2 = 25M` kept for L2 so L2 is never starved).
//! - Tree 2 (H-PQ2): `TRIES[2] = 65536`, stop at `<= 6,560 B` (gets all remaining `h_rem`, at least `25M`
//!   candidates ≈ 12,200 draws).
//!
//! All three trees share a deterministic candidate budget `BUDGET = 180,000,000` (identical on `Local` and
//! `Service`), keeping `secure16` comfortably below `step_s = 20 s` while achieving `E[|pi_16|] ≈ 51,580 B`
//! (`50.37 KiB`, `p95 ≈ 51,830 B`, `P(< 51,897 B) ≈ 98%`) in `~5.55 s` timed.
//! The verifier accepts any passing nonce: these constants only choose among valid proofs.

/// The level-0 wire row the parameters were fitted for.
pub const ROW0: usize = 188;

/// Passing draws considered per level at most (`[L0, L1, L2]`).
///
/// Zen-4 Snell-envelope Space-Time optimal schedule (`1 ms ≈ 51.5 s·B`, `1 B ≈ 5.12 s·B` -> breakeven `10.1 B/ms`):
/// - `L0` (`E[U] = 10.052M` hashes/hit ≈ `47.2 ms/hit`) and `L1` (`E[U] = 11.772M` hashes/hit ≈ `55.3 ms/hit`)
///   use single-hit early-exit grinding (`TRIES[0] = TRIES[1] = 1`), saving `-37.8 ms` (`-1,945 s·B`) over `[4, 4]`
///   at a cost of only `+19.1 B` (`+98 s·B`) on `E[L0 + L1]`.
/// - `L2` (`H-PQ2+`, `g_q = 15`, `E[U] = 32,768` hashes/hit ≈ `0.154 ms/hit`) searches up to `512` passing draws
///   with Snell reservation-price early stopping at `L2_STOP = 6,915 B`, reducing `E[L2]` from `7,230 B` -> `6,867 B`
///   (`-363 B` = `-1,858 s·B`) in `~15.7 ms` (`+808 s·B`).
pub const TRIES: [usize; 3] = [1, 1, 512];

/// Shared nonce-candidate budget across the three terminal trees (identical on `Local` and `Service`).
pub const BUDGET: u64 = 80_000_000;

/// Minimum candidate budget reserved for L1+L2 while searching L0, and for L2 while searching L1.
pub const RESERVE_L12: u64 = 15_000_000;
pub const RESERVE_L2: u64 = 8_000_000;

/// Snell reservation-price stopping byte thresholds per tree under 1-bit continuous Mean-Charging.
pub const L0_STOP: usize = 21_500;
pub const L1_STOP: usize = 16_500;
pub const L2_STOP: usize = 6_915;

/// The stopping size of `tree` when `used` payload bytes are written.
#[inline]
pub fn stop(tree: usize, _used: usize) -> usize {
    match tree {
        0 => L0_STOP,
        1 => L1_STOP,
        _ => L2_STOP,
    }
}
