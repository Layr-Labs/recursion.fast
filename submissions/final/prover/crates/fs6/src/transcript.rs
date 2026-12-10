//! FORMAT6 §3–§4: the transcript is a hash chain over the oracle.
//!
//! - start: `a₀ = O(q₀)`, `q₀ = "lvm6/1" ‖ 0` (7 bytes); `st = O(a₀ ‖ c ‖ HDR)` (the seed; v2.2: `vk` is in `HDR`);
//!   `buf = []`;
//! - absorb: a prover message (scalars, words, nonces, caps) is written to `BODY` and appended to `buf`; Merkle
//!   openings are written to `BODY` only;
//! - draw: ask `st ‖ buf`; the answer becomes `st`, `buf = []`; the value is `χ(a)`;
//! - ground group `G(g)`: the least nonce `ν` (8 bytes LE, absorbed last) whose draw has PoW lane `< 2^(64−g)`;
//!   then further draws `D(k)` with an empty buffer (32-byte queries). No draw outside a group;
//! - bind `B` (v2.2): a draw whose value is discarded (only `st` moves), so the next ground query is short.
//!
//! The recorder keeps every query V asks, in V's order, with its answer: `q₀`, the seed, every chain query (a
//! grind's candidates are not V's queries; only the passing one is), and for an opening its leaf and node queries.
//! That list is what `SIGN` gets.
//!
//! Enforced here (panics: a prover bug, never input-dependent): the length rule (no chain query of 64, 256 or 368
//! bytes), every query `≤ 2^20` bytes, `1 ≤ g ≤ 23`, further draws only inside a group and with an empty buffer.

use crate::codec::{self, E};
use crate::merkle::{self, Tree6};
use crate::oracle::{self, Oracle};
use crate::{Digest, Trace};

/// `q₀ = "lvm6/1" ‖ 0`.
pub const Q0: [u8; 7] = *b"lvm6/1\0";

/// `P18`'s lengths no chain query may have (the leaf and node classes: 368, 256, 64). Another shape's list is
/// `Shape::forbidden_lengths` (FORMAT6 §3: `fsLenOK` per `Shape`), installed with [`Transcript::forbid`].
pub const FORBIDDEN_CHAIN_LENGTHS: [usize; 3] = [64, 256, 368];

/// `queryCap`.
pub const QUERY_CAP: usize = 1 << 20;

pub struct Transcript<'o> {
    o: &'o dyn Oracle,
    st: Digest,
    buf: Vec<u8>,
    body: Vec<u8>,
    trace: Trace,
    in_group: bool,
    forbidden: Vec<usize>,
    pub nonces: usize,
    pub draws: usize,
    pub binds: usize,
    /// Candidates the nonce searches asked (grinding work).
    pub candidates: u64,
}

impl<'o> Transcript<'o> {
    /// `q₀`, then the seed `a₀ ‖ HDR` (v2.5; `c` is bound natively, `c = stmtOf(HDR)`, before any query).
    pub fn start(o: &'o dyn Oracle, hdr: &[u8]) -> Self {
        let a0 = oracle::ask(o, &Q0);
        let seed = [&a0[..], hdr].concat();
        let st = oracle::ask(o, &seed);
        Self {
            o,
            st,
            buf: Vec::new(),
            body: Vec::new(),
            trace: vec![(Q0.to_vec(), a0), (seed, st)],
            in_group: false,
            forbidden: FORBIDDEN_CHAIN_LENGTHS.to_vec(),
            nonces: 0,
            draws: 0,
            binds: 0,
            candidates: 0,
        }
    }

    /// The length rule of another shape (default: `P18`'s list).
    pub fn forbid(mut self, lengths: Vec<usize>) -> Self {
        self.forbidden = lengths;
        self
    }

    pub fn oracle(&self) -> &'o dyn Oracle {
        self.o
    }

    /// The chain state `st` (the last chain answer).
    pub fn state(&self) -> Digest {
        self.st
    }

    pub fn body_len(&self) -> usize {
        self.body.len()
    }

    pub fn trace_len(&self) -> usize {
        self.trace.len()
    }

    /// Whether a ground draw has opened a group (further draws are allowed with an empty buffer).
    pub fn in_group(&self) -> bool {
        self.in_group
    }

    /// Bytes absorbed since the last draw.
    pub fn pending(&self) -> usize {
        self.buf.len()
    }

    // ---------------------------------------------------------------- absorb

    /// A prover message: written to `BODY` and absorbed.
    pub fn absorb(&mut self, m: &[u8]) {
        self.body.extend_from_slice(m);
        self.buf.extend_from_slice(m);
    }

    /// `E(k)`: scalars, 16 bytes each.
    pub fn absorb_e(&mut self, es: &[E]) {
        for &e in es {
            let mut b = Vec::with_capacity(16);
            codec::put_e(&mut b, e);
            self.absorb(&b);
        }
    }

    /// `K(k)`: words, 8 bytes each.
    pub fn absorb_k(&mut self, ws: &[u64]) {
        for &w in ws {
            self.absorb(&w.to_le_bytes());
        }
    }

    /// `CAP(i)`: `2^lv` digests, absorbed.
    pub fn absorb_cap(&mut self, cap: &[Digest]) {
        for d in cap {
            self.absorb(d);
        }
    }

    /// Bytes of `BODY` that are not absorbed (Merkle openings).
    pub fn write_unabsorbed(&mut self, b: &[u8]) {
        self.body.extend_from_slice(b);
    }

    // ---------------------------------------------------------------- draws

    fn chain_step(&mut self, q: Vec<u8>, a: Digest) -> E {
        assert!(!self.forbidden.contains(&q.len()), "length rule: a chain query of {} bytes", q.len());
        assert!(q.len() <= QUERY_CAP, "a query above queryCap");
        self.trace.push((q, a));
        self.st = a;
        self.buf.clear();
        self.draws += 1;
        codec::chi(&a)
    }

    /// `G(g)`: the least nonce whose draw passes, absorbed last; the draw's `χ`.
    pub fn ground(&mut self, g: u32) -> E {
        self.ground_with(g, |_| true)
    }

    /// `G(g)` where the prover also needs the challenge to be `usable` (e.g. leanVM's layer point `s ∉ K`): the
    /// least nonce whose draw passes the PoW and is usable. V checks only the PoW (it accepts any passing nonce).
    pub fn ground_with(&mut self, g: u32, usable: impl Fn(E) -> bool) -> E {
        assert!((1..=32).contains(&g), "a group's grind is 1..=32 bits");
        let mut prefix = Vec::with_capacity(32 + self.buf.len() + 8);
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        let (nonce, a, asked) = least_nonce(self.o, &prefix, g, &usable);
        self.candidates += asked;
        self.absorb(&nonce.to_le_bytes());
        prefix.extend_from_slice(&nonce.to_le_bytes());
        self.nonces += 1;
        self.in_group = true;
        self.chain_step(prefix, a)
    }

    /// `B`: ask `st ‖ buf`, keep only the new state (value and PoW lane ignored). Opens no group: a `G` follows.
    pub fn bind(&mut self) {
        let mut q = Vec::with_capacity(32 + self.buf.len());
        q.extend_from_slice(&self.st);
        q.extend_from_slice(&self.buf);
        let a = oracle::ask(self.o, &q);
        self.chain_step(q, a);
        self.draws -= 1;
        self.binds += 1;
        self.in_group = false;
    }

    /// One further draw of the current group (empty buffer: the query is `st`, 32 bytes).
    pub fn draw(&mut self) -> E {
        assert!(self.in_group, "no draw outside a group: a further draw follows a ground draw");
        assert!(self.buf.is_empty(), "a further draw has an empty buffer (messages are bound by the next G)");
        let q = self.st.to_vec();
        let a = oracle::ask(self.o, &q);
        self.chain_step(q, a)
    }

    /// `D(k)`.
    pub fn draws(&mut self, k: usize) -> Vec<E> {
        (0..k).map(|_| self.draw()).collect()
    }

    // ---------------------------------------------------------------- openings

    /// `OPEN(i)` of `tree` at `positions` (in drawn order, repeats included): each opening's leaf bytes and
    /// siblings go to `BODY` (not absorbed), and V's `1 + ht − lv` queries with their answers to the trace.
    pub fn open(&mut self, tree: &Tree6, positions: &[usize], leaf: &dyn Fn(usize, &mut Vec<u8>)) {
        let mut b = Vec::new();
        for &p in positions {
            b.clear();
            leaf(p, &mut b);
            tree.opening_trace(p, &b, &mut self.trace);
            self.body.extend_from_slice(&b);
            for s in tree.siblings(p) {
                self.body.extend_from_slice(&s);
            }
        }
    }

    /// An opening given as leaf bytes and siblings (leanVM's `MerklePath`): written to `BODY`, V's queries asked and
    /// recorded.
    pub fn open_asked(&mut self, p: usize, leaf: &[u8], siblings: &[Digest]) {
        merkle::opening_trace_asked(self.o, p, leaf, siblings, &mut self.trace);
        self.body.extend_from_slice(leaf);
        for s in siblings {
            self.body.extend_from_slice(s);
        }
    }

    /// Compact `OPEN(i)` of `tree` at `positions` (`CompactBCodec.openCompressed`): writes deduplicated leaf rows
    /// and pruned sibling digests to `payload` (NOT `self.body`), and appends the level-major queries to `self.trace`.
    pub fn open_compact(
        &mut self,
        tree: &Tree6,
        positions: &[usize],
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        payload: &mut Vec<u8>,
    ) {
        tree.open_compact(positions, leaf, payload, &mut self.trace);
    }

    /// Deterministic adaptive PoW position draw for compact multiproofs: scans PoW-passing nonces in increasing
    /// order up to `max_tries`, stopping at the first nonce whose pruned batch size is `<= target_bytes` (or keeping
    /// the smallest batch among `max_tries`), then commits that nonce and its `position_draws() - 1` draws.
    pub fn draw_positions_adaptive(
        &mut self,
        l: &crate::params::Level,
        target_bytes: usize,
        max_tries: usize,
    ) -> (Vec<usize>, usize) {
        assert!((1..=32).contains(&l.grind_query), "a group's grind is 1..=32 bits");
        assert!(max_tries >= 1);
        let mut prefix = Vec::with_capacity(32 + self.buf.len() + 8);
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        let n_draws = l.position_draws();
        let path = l.path();
        let mut best: Option<(u64, Digest, Vec<Digest>, Vec<usize>, usize)> = None;
        if max_tries > 1 && l.grind_query >= 8 {
            if let Some(tmpl) = self.o.pow_template(&prefix) {
                use std::sync::Mutex;
                use std::sync::atomic::{AtomicU64, Ordering};
                let t = std::time::Instant::now();
                let mask = !0u64 << (64 - l.grind_query);
                let chunk: u64 = (1u64 << l.grind_query.saturating_sub(5)).clamp(128, 16384);
                let next = AtomicU64::new(0);
                let stop = AtomicU64::new(u64::MAX);
                let asked = AtomicU64::new(0);
                let hits: Mutex<Vec<(u64, Digest, Vec<Digest>, Vec<usize>, usize)>> = Mutex::new(Vec::new());
                let o = self.o;
                parallel::for_each(parallel::num_threads(), |_| loop {
                    let c = next.fetch_add(1, Ordering::SeqCst);
                    let lo = c.saturating_mul(chunk);
                    if lo >= stop.load(Ordering::SeqCst) || lo == u64::MAX {
                        return;
                    }
                    let hi = lo.saturating_add(chunk);
                    let mut cur = lo;
                    while cur < hi {
                        if cur >= stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let Some((nonce, a0)) = tmpl.first_nonce_bounded(cur..hi, mask, Some(&stop)) else {
                            asked.fetch_add(hi - cur, Ordering::Relaxed);
                            break;
                        };
                        asked.fetch_add(nonce - cur + 1, Ordering::Relaxed);
                        let mut cur_st = a0;
                        let mut draws = Vec::with_capacity(n_draws);
                        let mut extra = Vec::with_capacity(n_draws.saturating_sub(1));
                        draws.push(codec::chi(&a0));
                        for _ in 1..n_draws {
                            cur_st = oracle::ask(o, &cur_st);
                            extra.push(cur_st);
                            draws.push(codec::chi(&cur_st));
                        }
                        let pos = merkle::positions(&draws, l.ht, l.queries);
                        let sz = merkle::compact_batch_bytes(&pos, path, l.leaf_bytes);
                        {
                            let mut h = hits.lock().unwrap();
                            h.push((nonce, a0, extra, pos, sz));
                            if sz <= target_bytes {
                                stop.fetch_min(nonce, Ordering::SeqCst);
                            }
                            if h.len() >= max_tries {
                                h.sort_unstable_by_key(|x| x.0);
                                let cap = h[max_tries - 1].0;
                                stop.fetch_min(cap, Ordering::SeqCst);
                            }
                        }
                        if nonce == u64::MAX {
                            break;
                        }
                        cur = nonce + 1;
                    }
                });
                let total_asked = asked.into_inner();
                let q = prefix.len() + 8;
                oracle::note_counts(total_asked, (q as u64) * total_asked, oracle::perms(q) * total_asked, t);
                self.candidates += total_asked;
                let mut hits = hits.into_inner().unwrap();
                hits.sort_unstable_by_key(|x| x.0);
                for (nonce, a0, extra, pos, sz) in hits.into_iter().take(max_tries) {
                    if best.as_ref().is_none_or(|b| sz < b.4) {
                        best = Some((nonce, a0, extra, pos, sz));
                    }
                    if sz <= target_bytes {
                        break;
                    }
                }
            }
        }
        if best.is_none() {
            let mut from = 0u64;
            for _ in 0..max_tries {
                let (nonce, a0, asked) = next_pow_nonce(self.o, &prefix, from, l.grind_query);
                self.candidates += asked;
                from = nonce + 1;
                let mut cur_st = a0;
                let mut draws = Vec::with_capacity(n_draws);
                let mut extra = Vec::with_capacity(n_draws.saturating_sub(1));
                draws.push(codec::chi(&a0));
                for _ in 1..n_draws {
                    cur_st = oracle::ask(self.o, &cur_st);
                    extra.push(cur_st);
                    draws.push(codec::chi(&cur_st));
                }
                let pos = merkle::positions(&draws, l.ht, l.queries);
                let sz = merkle::compact_batch_bytes(&pos, path, l.leaf_bytes);
                let take = best.as_ref().is_none_or(|b| sz < b.4);
                if take {
                    best = Some((nonce, a0, extra, pos, sz));
                }
                if sz <= target_bytes {
                    break;
                }
            }
        }
        let (nonce, a0, extra, pos, sz) = best.unwrap();
        self.absorb(&nonce.to_le_bytes());
        prefix.extend_from_slice(&nonce.to_le_bytes());
        self.nonces += 1;
        self.in_group = true;
        self.chain_step(prefix, a0);
        for a in extra {
            let q = self.st.to_vec();
            self.chain_step(q, a);
        }
        (pos, sz)
    }

    /// `BODY` and the trace (V's queries in order, `q₀` and the seed first).
    pub fn finish(self) -> (Vec<u8>, Trace) {
        (self.body, self.trace)
    }
}

/// The least `ν ≥ from` with `pow_ok(O(prefix ‖ LE64 ν), g)`: the nonce, its answer, and candidates hashed.
fn next_pow_nonce(o: &dyn Oracle, prefix: &[u8], from: u64, g: u32) -> (u64, Digest, u64) {
    if let Some((v, a, n)) = o.least_pow_nonce(prefix, from, g) {
        return (v, a, n);
    }
    let w = window(g);
    let mut answers = vec![[0u8; 32]; w as usize];
    let mut first = from;
    let mut asked = 0u64;
    loop {
        let least = std::sync::atomic::AtomicUsize::new(usize::MAX);
        oracle::batch_nonces_then(o, prefix, first, &mut answers, &|off, sub| {
            if let Some(i) = sub.iter().position(|a| codec::pow_ok(a, g)) {
                least.fetch_min(off + i, std::sync::atomic::Ordering::Relaxed);
            }
        });
        asked += w;
        let idx = least.into_inner();
        if idx < answers.len() {
            return (first + idx as u64, answers[idx], asked);
        }
        first += w;
    }
}

/// Candidates a window of the search asks: 64 up to `g = 8` (one round trip on the calling thread), then a
/// quarter of the expected `2^g`, at most 2^16 (spread over the connections). A function of `g` alone, and the
/// result is the least passing nonce for any window size anyway.
///
/// `small-window`: 8 for `g ≤ 4` (one 8-way permutation batch) and 16 for `g ≤ 6`, was 64. A step makes about a
/// thousand grinds of one to three bits (a sumcheck round's), each of which hashed 64 nonces (≈ 3 µs on one thread)
/// where the first passing one is expected within `2^g`. The expected nonces hashed, `w / (1 − (1 − 2^−g)^w)`, are
/// least at `w = 8` up to `g = 4` (`g = 2`: 8.9 against 64); a window that finds nothing is followed by the next.
pub fn window(g: u32) -> u64 {
    if g <= 4 {
        8
    } else if g <= 6 {
        16
    } else if g <= 8 {
        64
    } else {
        (1u64 << (g - 2)).clamp(256, 1 << 16)
    }
}

/// The least `ν ≥ 0` with `pow_ok(O(prefix ‖ LE64 ν), g)` and `usable(χ)`: the nonce, its answer, candidates asked.
pub fn least_nonce(o: &dyn Oracle, prefix: &[u8], g: u32, usable: &dyn Fn(E) -> bool) -> (u64, Digest, u64) {
    // `grind-once`: one parallel search where the oracle has one (the same least nonce as the windows below); a
    // passing nonce that is not usable resumes the search after it
    let (mut from, mut asked) = (0u64, 0u64);
    while let Some((v, a, n)) = o.least_pow_nonce(prefix, from, g) {
        asked += n;
        if usable(codec::chi(&a)) {
            return (v, a, asked);
        }
        from = v + 1;
    }
    assert!(from == 0, "an oracle's search is there for every call or none");
    let w = window(g);
    let mut answers = vec![[0u8; 32]; w as usize];
    let mut first = 0u64;
    loop {
        // `scan-in-task`: each chunk's task finds its first answer passing the PoW (was one thread's scan of the
        // whole window after the batch); the least of them is where the scan for the least usable one starts, so
        // the same nonce is found
        let least = std::sync::atomic::AtomicUsize::new(usize::MAX);
        oracle::batch_nonces_then(o, prefix, first, &mut answers, &|off, sub| {
            if let Some(i) = sub.iter().position(|a| codec::pow_ok(a, g)) {
                least.fetch_min(off + i, std::sync::atomic::Ordering::Relaxed);
            }
        });
        let from = least.into_inner().min(answers.len());
        if let Some(i) = answers[from..].iter().position(|a| codec::pow_ok(a, g) && usable(codec::chi(a))) {
            return (first + (from + i) as u64, answers[from + i], first + w);
        }
        first += w;
    }
}
