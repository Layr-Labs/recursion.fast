//! Coupled 3-tree Bellman-Snell optimal-stopping envelope for `Shape B` (`B_PQ2`, 1-bit Mean-Charging:
//! L0 `ht=23, q=30, row=188, U_0=10.052M`; L1 `ht=22, q=21, row=256, U_1=11.772M`; L2 `ht=22, q=9, row=256, U_2=32,768`).
//!
//! Calibrated to single-block AVX-512 `PowTemplate` throughput (`~1.45 ms` per `1M` candidates = `14.8 B/1M`):
//! - Tree 0 (`E[X_0] = 20,674 B, sigma_0 = 207.8 B`): `TRIES[0] = 2`, `L0_STOP = 20,840 B` (`RESERVE_L12 = 35M`).
//! - Tree 1 (`E[X_1] = 15,696 B, sigma_1 = 175.6 B`): `TRIES[1] = 2`, `L1_STOP = 15,900 B` (`RESERVE_L2 = 24M`).
//! - Tree 2 (`E[X_2] = 7,214 B, sigma_2 = 114.0 B`): `TRIES[2] = 16,384`, `L2_STOP = 6,955 B` coupled via `stop(2, used)`
//!   across `[6,940 .. 6,970] B` around `TARGET_USED_01 = 36,260 B`.

/// The level-0 wire row the parameters were fitted for.
pub const ROW0: usize = 188;

/// Passing draws considered per level at most (`[L0, L1, L2]`).
pub const TRIES: [usize; 3] = [2, 2, 16384];

/// Shared nonce-candidate budget across the three terminal trees (identical on `Local` and `Service`).
pub const BUDGET: u64 = 120_000_000;

/// Minimum candidate budget reserved for L1+L2 while searching L0, and for L2 while searching L1.
pub const RESERVE_L12: u64 = 35_000_000;
pub const RESERVE_L2: u64 = 24_000_000;

/// Bellman-Snell stopping byte thresholds per tree under 1-bit continuous Mean-Charging.
/// Calibrated for minimum E[T * |pi_16|] at ~10.0 B/ms break-even: L2_STOP = 6955 saves ~85 ms
/// of Tree 2 search (from ~1,931 draws to ~85 draws) for ~+105 B = net ~-3,850 s*B.
pub const L0_STOP: usize = 20_840;
pub const L1_STOP: usize = 15_900;
pub const L2_STOP: usize = 6_955;

/// Expected `sz_0 + sz_1` payload bytes entering Tree 2 after 1-retry right-tail clipping (`36,260 B`).
const TARGET_USED_01: isize = 36_260;

/// The coupled stopping size of `tree` conditioned on `used` payload bytes already written.
#[inline]
pub fn stop(tree: usize, used: usize) -> usize {
    match tree {
        0 => L0_STOP,
        1 => L1_STOP,
        _ => {
            let adj = ((TARGET_USED_01 - used as isize) / 25).clamp(-15, 15);
            (L2_STOP as isize + adj) as usize
        }
    }
}
