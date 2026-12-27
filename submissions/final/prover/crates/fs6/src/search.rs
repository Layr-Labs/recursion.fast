//! Stationary-capped 1-bit stochastic-dominance Bellman-Snell envelope for `Shape B` (`B_PQ2+`, 1-bit Mean-Charging:
//! L0 `ht=23, q=30, row=188, U_0=10.052M, mu_0=20,674 B (-91 B vs 4-bit)`;
//! L1 `ht=22, q=21, row=256, U_1=11.772M, mu_1=15,696 B (-63 B vs 4-bit)`;
//! L2 `ht=22, q=9, g_q=15, U_2=32,768, mu_2=7,214 B (-41 B vs 4-bit)`).
//!
//! Because `B_PQ2+` sets `g_q = 15` (`U_2 = 32,768` candidates per passing L2 draw), capping `TRIES[2] = 600`
//! bounds worst-case L2 search to `<= 19.66M` candidates (`~34 ms` hard ceiling, eliminating 110M-candidate
//! `+220 ms` exhaustion stalls) while still drawing up to `600` passing L2 openings (`E[min] ~ 6,850 B`),
//! preserving ~480 B 1-bit proof-size dominance AND ~55 ms speed dominance over `db6fc781`.

/// The level-0 wire row the parameters were fitted for.
pub const ROW0: usize = 188;

/// Passing draws considered per level at most (`[L0, L1, L2]`).
pub const TRIES: [usize; 3] = [4, 4, 600];

/// Shared nonce-candidate budget across the three terminal trees (identical on `Local` and `Service`).
pub const BUDGET: u64 = 120_000_000;

/// Minimum candidate budget reserved for L1+L2 while searching L0, and for L2 while searching L1.
pub const RESERVE_L12: u64 = 25_000_000;
pub const RESERVE_L2: u64 = 15_000_000;

/// Stationary-capped 1-bit Bellman-Snell stopping byte thresholds.
pub const L0_STOP: usize = 20_920;
pub const L1_STOP: usize = 15_985;
pub const L2_STOP: usize = 6_810;

/// Expected `sz_0 + sz_1` payload bytes entering Tree 2 (`36,345 B`).
const TARGET_USED_01: isize = 36_345;

/// The coupled stopping size of `tree` conditioned on `used` payload bytes already written.
#[inline]
pub fn stop(tree: usize, used: usize) -> usize {
    match tree {
        0 => L0_STOP,
        1 => L1_STOP,
        _ => {
            let adj = ((TARGET_USED_01 - used as isize) / 16).clamp(-16, 16);
            (L2_STOP as isize + adj) as usize
        }
    }
}
