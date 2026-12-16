//! R13 terminal search. Each level keeps the best valid draw until its
//! opening fits the threshold or its draw budget is exhausted. Thresholds
//! come from the expected improvement of one further passing draw using a
//! price of 52 bytes per million nonce candidates. Same proof format,
//! verification rule and required amount of work for every chosen nonce.
pub const ROW0: usize = 300;
pub const TRIES: [usize; 3] = [2, 8, 8];
pub const LIMITS: [usize; 3] = [22922, 15136, 11256];

pub fn stop(tree: usize, _used: usize) -> usize {
    LIMITS[tree]
}
