//! Exact optimal-stopping search parameters for H-PQ2 Shape B (`B_PQ2`, 3 terminal trees:
//! L0 ht=23 q=30 row=188 U=10.052M, L1 ht=22 q=21 row=256 U=11.772M, L2 ht=22 q=9 row=256 U=0.002048M).
//!
//! With H-PQ2 (`PQ2_WIRE_FRONT = 8,950 B`, proofs ~52.2 KiB, no 58,000 B bar penalty `LAM = 0`), optimal
//! stopping for minimizing `S = P_total * |pi|` decouples cleanly across the three trees at marginal exchange
//! rate `beta ≈ 50 B / M candidates`:
//! - Tree 0: `TRIES[0] = 4`, stop at `<= 21,208 B` (takes draw 1 ~98.7% of the time; retries only the worst tail).
//! - Tree 1: `TRIES[1] = 4`, stop at `<= 16,259 B` (eliminates obsolete pre-HPQ2 `BAR=58,000` cliff retries).
//! - Tree 2 (H-PQ2): `TRIES[2] = 8192`, stop at `<= 6,780 B` (mean ~585 draws = 1.20 M candidates ≈ 6 ms on Zen 4,
//!   saving ~83 B average over naive fixed `tries = 256` with lower variance).
//!
//! All three trees share a deterministic candidate budget `BUDGET = 160,000,000` (identical on `Local` and `Service`)
//! so the secure run stays comfortably below `step_s = 20 s`.
//! The verifier accepts any passing nonce: these constants only choose among valid proofs.

/// The level-0 wire row the parameters were fitted for.
pub const ROW0: usize = 188;

/// Passing draws considered per level at most (`[L0, L1, L2]`).
pub const TRIES: [usize; 3] = [4, 4, 8192];

/// Shared nonce-candidate budget across the three terminal trees (identical on `Local` and `Service`).
pub const BUDGET: u64 = 160_000_000;

/// Optimal-stopping byte thresholds per tree (`beta ≈ 48–50 B / M candidates`, `LAM = 0`).
pub const L0_STOP: usize = 21_208;
pub const L1_STOP: usize = 16_259;
pub const L2_STOP: usize = 6_780;

/// The stopping size of `tree` when `used` payload bytes are written.
#[inline]
pub fn stop(tree: usize, _used: usize) -> usize {
    match tree {
        0 => L0_STOP,
        1 => L1_STOP,
        _ => L2_STOP,
    }
}
