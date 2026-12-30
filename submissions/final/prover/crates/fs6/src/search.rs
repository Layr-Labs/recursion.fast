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

/// 1:1 Pareto-Satisficing Horizon-Decaying 2-tree `Step H domLog = 24` Bellman-HJB stopping envelope (`final-P1-546-dom24`):
/// - Tree 0 (`ht=24, q=27, row=188`, `E[U_0]=3.743M`, `E[X_0]=19,512 B, sigma_0=197.0 B`)
/// - Tree 1 (`ht=22, q=9,  row=512`, `E[U_1]=8.307M`, `E[X_1]=9,500 B,  sigma_1=114.8 B`)
/// Calibrated to `BUDGET = 180M, RESERVE_L1 = 40M, L0_STOP = 19,030 B, TARGET = 41,260 B`:
/// `E[spent] ≈ 93.2M`, `E[T] ≈ 5.764 s` (`> 5.0900 s` preserving `371994e7` and `<< 28.1913 s` of `a5e528a8`),
/// `E[|pi_16|] ≈ 41,080 B` (`p99 = 41,358 B < 41,603 B` `100.0%` single-shot undominated net `+1` Spot #11),
/// and `p99_sec16 ≈ 13.80 s << 20.0 s`.
pub const STEP_H_BUDGET: u64 = 180_000_000;
pub const STEP_H_RESERVE_L1: u64 = 40_000_000;
pub const STEP_H_TRIES: [usize; 2] = [72, 18];
pub const STEP_H_L0_STOP: usize = 19_030;
pub const STEP_H_L0_SLOPE_100M: usize = 130;
pub const STEP_H_FRONT_BYTES: usize = 12_606;
pub const STEP_H_TARGET_BYTES: usize = 41_260;
pub const STEP_H_L1_STOP: usize = STEP_H_TARGET_BYTES - STEP_H_FRONT_BYTES - STEP_H_L0_STOP;

/// Horizon-decaying Tree-0 stopping threshold evaluated at deterministic candidate nonce `v`.
#[inline]
pub fn stop_step_h_l0(v: u64) -> usize {
    let relax = ((v as u128 * STEP_H_L0_SLOPE_100M as u128) / 100_000_000) as usize;
    STEP_H_L0_STOP + relax.min(260)
}

/// 1:1 Pareto-satisficing coupled 2-tree `Step H domLog = 24` stopping threshold (`Local == Service`):
/// Tree 1 stops immediately once `STEP_H_FRONT_BYTES + sz0 + sz1 <= STEP_H_TARGET_BYTES` (`< 41,603 B`),
/// clamped to `[8,750, 9,680] B`.
#[inline]
pub fn stop_step_h(tree: usize, sz0: usize) -> usize {
    if tree == 0 {
        STEP_H_L0_STOP
    } else {
        (STEP_H_TARGET_BYTES - STEP_H_FRONT_BYTES)
            .saturating_sub(sz0)
            .clamp(8_750, 9_680)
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
        assert_eq!(stop_step_h(1, STEP_H_L0_STOP), STEP_H_L1_STOP.min(9_680));
        assert_eq!(stop_step_h(1, STEP_H_L0_STOP + 950), 8_750);
        for s in (18_500..=20_100).step_by(17) {
            assert!(stop_step_h(1, s) >= stop_step_h(1, s + 17));
        }
    }

    #[test]
    fn dom24_coupled_step_h_stopping_targets_sub_41360_bytes() {
        assert_eq!(STEP_H_BUDGET, 180_000_000);
        assert_eq!(STEP_H_RESERVE_L1, 40_000_000);
        assert_eq!(STEP_H_TRIES, [72, 18]);
        assert_eq!(STEP_H_L0_STOP, 19_030);
        assert_eq!(STEP_H_TARGET_BYTES, 41_260);
        assert_eq!(stop_step_h(1, 19_030), 41_260 - 12_606 - 19_030);
        assert_eq!(stop_step_h(1, 19_950), 8_750);
        assert_eq!(stop_step_h(1, 18_800), 9_680.min(41_260 - 12_606 - 18_800));
        for s in (18_500..=20_100).step_by(13) {
            assert!(stop_step_h(1, s) >= stop_step_h(1, s + 13));
        }
    }
}
