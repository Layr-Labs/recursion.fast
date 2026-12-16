//! Product-optimal independent stopping limits for shape B's three terminal trees
//! (`ROW0 = 300`, `FRONT = 11,698 B` 6-round Frobenius switch, `PAYLOAD_CAP = 50,238 B`).
//!
//! Fitted on `10^6` empirical samples per tree (`tools/search/dist.rs 300 1000000`) at a
//! marginal product-optimal price of `120 B` per million nonce candidates (`dSize/dM` for a
//! `~4.75-5.0 s`, `~60.3 KiB` prover at `~12-15 ms/M` on Zen 4):
//! - Tree 0 (`U_0 = 12.445 M` trials/draw): `22,922 B` (accepts 1st passing draw across the
//!   entire 1M-sample support, eliminating expensive +12.4M-trial L0 retries and tail variance).
//! - Tree 1 (`U_1 = 1.414 M` trials/draw): `15,276 B`, cap `8`.
//! - Tree 2 (`U_2 = 1.167 M` trials/draw): `11,368 B`, cap `8`.
//!
//! Model expectation: `60,276.7 B` mean compact proof (`<= 61,936 B` verifier cap), `15.63 M`
//! expected nonce candidates (down from `33.09 M` in `66e4350b`, saving `17.46 M` trials).
//! The verifier accepts any passing nonce; these limits only select among valid proofs.

/// The level-0 wire row the limits were fitted for.
pub const ROW0: usize = 300;
/// Passing draws considered per level at most (retains the shortest passing draw seen).
pub const TRIES: [usize; 3] = [2, 8, 8];
/// Per-tree stopping limits in payload bytes (`[L0, L1, L2]`).
pub const LIMITS: [usize; 3] = [22922, 15276, 11368];

/// The stopping size of `tree` when `used` payload bytes are written.
#[inline]
pub fn stop(tree: usize, _used: usize) -> usize {
    LIMITS[tree]
}
