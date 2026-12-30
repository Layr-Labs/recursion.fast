//! Coupled 3-tree Bellman-Snell optimal-stopping envelope for `Shape B` (`B_PQ2`, 1-bit Mean-Charging:
//! L0 `ht=23, q=30, row=188, U_0=10.052M`; L1 `ht=22, q=21, row=256, U_1=11.772M`; L2 `ht=22, q=9, row=256, U_2=32,768`).
//!
//! Calibrated to single-block AVX-512 `PowTemplate` throughput (`~1.45 ms` per `1M` candidates = `14.8 B/1M`):
//! - Tree 0 (`E[X_0] = 20,674 B, sigma_0 = 207.8 B`): `TRIES[0] = 2`, `L0_STOP = 20,840 B` (`RESERVE_L12 = 35M`).
//! - Tree 1 (`E[X_1] = 15,696 B, sigma_1 = 175.6 B`): `TRIES[1] = 2`, `L1_STOP = 15,900 B` (`RESERVE_L2 = 24M`).
//! - Tree 2 (`E[X_2] = 7,214 B, sigma_2 = 114.0 B`): `TRIES[2] = 16,384`, `L2_STOP = 6,840 B` coupled via `stop(2, used)`
//!   across `[6,820 .. 6,856] B` around `TARGET_USED_01 = 36,260 B`.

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
pub const L0_STOP: usize = 20_840;
pub const L1_STOP: usize = 15_900;
pub const L2_STOP: usize = 6_840;

/// Expected `sz_0 + sz_1` payload bytes entering Tree 2 after 1-retry right-tail clipping (`36,260 B`).
const TARGET_USED_01: isize = 36_260;

/// The coupled stopping size of `tree` conditioned on `used` payload bytes already written.
#[inline]
pub fn stop(tree: usize, used: usize) -> usize {
    match tree {
        0 => L0_STOP,
        1 => L1_STOP,
        _ => {
            let adj = ((TARGET_USED_01 - used as isize) / 20).clamp(-20, 16);
            (L2_STOP as isize + adj) as usize
        }
    }
}

/// Horizon-Decaying 2-tree `Step H` Bellman-HJB optimal-stopping envelope (`final-P1-546`):
/// - Tree 0 (`ht=23, q=31, row=188`, `E[U_0]=2.771M`, `E[X_0]=21,338 B, sigma_0=212.4 B`)
/// - Tree 1 (`ht=22, q=9,  row=512`, `E[U_1]=8.307M`, `E[X_1]=9,499 B,  sigma_1=115.3 B`)
/// Targets the open `[5.063 s .. 5.464 s] x [< 42,991 B]` 3D Pareto canyon (`E[T] ≈ 5.37 s`, `E[|pi_16|] ≈ 42,921 B`,
/// `secure16 ≈ 8.9 s << 20.0 s`) by relaxing Tree 0's stopping bar linearly with deterministic nonce index `v`
/// (`stop_step_h_l0(v)`), transferring early-saved candidate budget directly into Tree 1 (`Local == Service`).
pub const STEP_H_BUDGET: u64 = 74_000_000;
pub const STEP_H_RESERVE_L1: u64 = 20_000_000;
pub const STEP_H_TRIES: [usize; 2] = [40, 12];
pub const STEP_H_L0_STOP: usize = 20_790;
pub const STEP_H_L0_SLOPE_100M: usize = 130;
pub const STEP_H_L1_STOP: usize = 9_195;

/// Horizon-decaying Tree-0 stopping threshold evaluated at deterministic candidate nonce `v`.
#[inline]
pub fn stop_step_h_l0(v: u64) -> usize {
    let relax = ((v as u128 * STEP_H_L0_SLOPE_100M as u128) / 100_000_000) as usize;
    STEP_H_L0_STOP + relax.min(260)
}

/// Coupled 2-tree `Step H` stopping threshold: when Tree 0 stops above `STEP_H_L0_STOP` (or hits `lim`),
/// Tree 1 tightens its stopping bar proportionally (`-1 B` per `+2 B` excess, clamped to `[-180, +60] B`)
/// to concentrate remaining candidate budget on recovering the total `sz_0 + sz_1` byte target.
#[inline]
pub fn stop_step_h(tree: usize, sz0: usize) -> usize {
    if tree == 0 {
        STEP_H_L0_STOP
    } else {
        let diff = STEP_H_L0_STOP as isize - sz0 as isize;
        let adj = diff.div_euclid(2).clamp(-180, 60);
        (STEP_H_L1_STOP as isize + adj) as usize
    }
}

#[cfg(test)]
mod step_h_policy_tests {
    use super::*;

    #[test]
    fn coupled_step_h_stopping_is_monotone_and_bounded() {
        assert_eq!(stop_step_h(0, 0), STEP_H_L0_STOP);
        assert_eq!(stop_step_h_l0(0), STEP_H_L0_STOP);
        assert_eq!(stop_step_h_l0(100_000_000), STEP_H_L0_STOP + STEP_H_L0_SLOPE_100M);
        assert!(stop_step_h_l0(10_000_000) <= stop_step_h_l0(50_000_000));
        assert_eq!(stop_step_h(1, STEP_H_L0_STOP), STEP_H_L1_STOP);
        assert_eq!(stop_step_h(1, STEP_H_L0_STOP - 200), STEP_H_L1_STOP + 60);
        assert_eq!(stop_step_h(1, STEP_H_L0_STOP + 500), STEP_H_L1_STOP - 180);
        for s in (20_200..=21_400).step_by(17) {
            assert!(stop_step_h(1, s) >= stop_step_h(1, s + 17));
        }
    }
}
