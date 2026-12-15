//! FORMAT6 §3–§4: the transcript is a hash chain over the oracle.
//!
//! - start: `a₀ = O(q₀)`, `q₀ = "lvm6/1" ‖ 0` (7 bytes); `st = O(a₀ ‖ c ‖ HDR)` (the seed; v2.2: `vk` is in `HDR`);
//!   `buf = []`;
//! - absorb: a prover message (scalars, words, nonces, caps) is written to `BODY` and appended to `buf`; Merkle
//!   openings are written to `BODY` only;
//! - draw: ask `st ‖ buf`; the answer becomes `st`, `buf = []`; the value is `χ(a)`;
//! - ground group `G(g)`: a nonce `ν` (8 bytes LE, absorbed last) whose draw has PoW lane `< 2^(64−g)`;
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

/// `P18`'s lengths no chain query may have (the leaf and node classes: 368, 256, 64, and projected 237). Another
/// shape's list is `Shape::forbidden_lengths` (FORMAT6 §3: `fsLenOK` per `Shape`), installed with [`Transcript::forbid`].
pub const FORBIDDEN_CHAIN_LENGTHS: [usize; 4] = [64, 256, 368, 237];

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
    narrow: Narrow,
}

/// `narrow` (`params::B_NARROW`, DIET-Wire v2, step 16): inside an armed section (§6.3, §6.4a, §6.4b) an early `G(2)`
/// nonce sends its low `NARROW_G2_BITS` bits and each `2^NARROW_G2_BITS` above them costs one of the six shared
/// selectors (`units`, counted over both armed `G(2)` sections); every other ground group after the section's first
/// sends `G(1)` in 4 bits, `G(3)` in 6 and `G(4)` in 7 (`diet::wire_nonce_bits`). The least passing nonce stays the nonce; one
/// that does not fit only sets `overflow`, and the caller rewinds the section ([`Transcript::rewind`]) and proves it
/// again with the section's first ground group taking its `attempt`-th next passing nonce (V accepts any passing
/// nonce), which re-rolls every later challenge of the section. Unarmed (every other group, every step but 16)
/// nothing changes.
#[derive(Clone, Copy, Default)]
struct Narrow {
    armed: bool,
    grounds: usize,
    skip: usize,
    overflow: bool,
    /// Selector units used by armed `G(2)` nonces so far (kept across sections, restored by a rewind).
    units: usize,
}

/// A rewind point of a [`Transcript`] (`narrow`): the chain state and the lengths of what is append-only.
#[derive(Clone)]
pub struct Mark {
    st: Digest,
    buf: Vec<u8>,
    body: usize,
    trace: usize,
    in_group: bool,
    nonces: usize,
    draws: usize,
    binds: usize,
    units: usize,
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
            narrow: Narrow::default(),
        }
    }

    /// `narrow`: a rewind point (taken outside any armed section).
    pub fn mark(&self) -> Mark {
        assert!(!self.narrow.armed, "a mark inside an armed section");
        Mark {
            st: self.st,
            buf: self.buf.clone(),
            body: self.body.len(),
            trace: self.trace.len(),
            in_group: self.in_group,
            nonces: self.nonces,
            draws: self.draws,
            binds: self.binds,
            units: self.narrow.units,
        }
    }

    /// `narrow`: forget everything after `m` (BODY, V's queries, the chain state, selector units). Only the candidate
    /// count stays.
    pub fn rewind(&mut self, m: &Mark) {
        assert!(!self.narrow.armed, "a rewind inside an armed section");
        self.st = m.st;
        self.buf.clone_from(&m.buf);
        self.body.truncate(m.body);
        self.trace.truncate(m.trace);
        self.in_group = m.in_group;
        (self.nonces, self.draws, self.binds) = (m.nonces, m.draws, m.binds);
        self.narrow.units = m.units;
    }

    /// `narrow`: arm a section; its first ground group skips `attempt` passing nonces.
    pub fn narrow_begin(&mut self, attempt: usize) {
        assert!(!self.narrow.armed, "nested narrow sections");
        let units = self.narrow.units;
        self.narrow = Narrow { armed: true, grounds: 0, skip: attempt, overflow: false, units };
    }

    /// `narrow`: disarm; whether a nonce of the section did not fit its field (or the selectors ran out).
    pub fn narrow_end(&mut self) -> bool {
        assert!(self.narrow.armed, "narrow_end without narrow_begin");
        let n = self.narrow;
        self.narrow = Narrow { units: n.units, ..Narrow::default() };
        n.overflow || tamper::narrow_overflow(n.skip)
    }

    /// `narrow`: a ground nonce of grind `g` was chosen; check that it fits its narrowed field.
    fn narrow_note(&mut self, g: u32, nonce: u64) {
        if !self.narrow.armed {
            return;
        }
        if g == 2 {
            self.narrow.units += (nonce >> crate::params::NARROW_G2_BITS) as usize;
            if self.narrow.units > crate::params::NARROW_SELECTORS {
                self.narrow.overflow = true;
            }
        } else if self.narrow.grounds > 0 {
            let cap = match g {
                1 => 4,
                3 => 6,
                4 => 7,
                _ => g + 4,
            };
            if nonce >> cap != 0 {
                self.narrow.overflow = true;
            }
        }
        self.narrow.grounds += 1;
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

    /// Shape B has three runs of consecutive G(1) groups without intervening
    /// messages. Search nonce vectors in lexicographic order. The first draw
    /// includes any pending messages and each successor uses just the last
    /// answer. Each draw still has the usual one-bit PoW requirement.
    ///
    /// A failed search changes only the candidate counter. The trace and BODY
    /// receive the first complete path, never a rejected branch.
    pub fn terminal_g1(&mut self, count: usize) -> Option<Vec<E>> {
        const LIMIT: u64 = 4096;
        assert!(matches!(count, 14 | 19 | 21), "unexpected terminal point");
        tamper::reserve_terminal_g1(count);
        let mut prefix = Vec::with_capacity(32 + self.buf.len());
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        for len in [prefix.len() + 8, 40] {
            assert!(len <= QUERY_CAP && !self.forbidden.contains(&len), "invalid terminal query length");
        }

        // At most 21 frames. Append to the temporary path on unwind, so an
        // unsuccessful suffix never modifies it. No oracle answer is inferred.
        fn walk(o: &dyn Oracle, prefix: &[u8], depth: usize, choices: u64, left: &mut u64, path: &mut Trace) -> bool {
            let mut q = Vec::with_capacity(prefix.len() + 8);
            q.extend_from_slice(prefix);
            for nonce in 0..choices {
                if *left == 0 {
                    return false;
                }
                *left -= 1;
                q.truncate(prefix.len());
                codec::put_k(&mut q, nonce);
                let a = oracle::ask(o, &q);
                if codec::pow_ok(&a, 1) && (depth == 1 || walk(o, &a, depth - 1, if depth <= 12 { 2 } else { 4 }, left, path)) {
                    path.push((q, a));
                    return true;
                }
            }
            false
        }

        let mut left = LIMIT;
        let mut path = Vec::with_capacity(count);
        let complete = walk(self.o, &prefix, count, 256, &mut left, &mut path);
        self.candidates += LIMIT - left;
        if !complete {
            return None;
        }
        assert_eq!(path.len(), count);
        let mut draws = Vec::with_capacity(count);
        for (q, answer) in path.into_iter().rev() {
            self.absorb(&q[q.len() - 8..]);
            self.nonces += 1;
            self.in_group = true;
            draws.push(self.chain_step(q, answer));
        }
        Some(draws)
    }

    /// `G(g)` where the prover also needs the challenge to be `usable` (e.g. leanVM's layer point `s ∉ K`): the
    /// least nonce whose draw passes the PoW and is usable. V checks only the PoW (it accepts any passing nonce).
    pub fn ground_with(&mut self, g: u32, usable: impl Fn(E) -> bool) -> E {
        assert!((1..=32).contains(&g) || (crate::params::B_OOD2 && g == 0), "a group's grind is 1..=32 bits");
        let mut prefix = Vec::with_capacity(32 + self.buf.len() + 8);
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        // L11a B_OOD2: grind 0, the nonce is the constant 0 (one query)
        // `narrow`: the armed section's first group skips `skip` passing (and usable) nonces
        let skip = std::cell::Cell::new(if self.narrow.armed && self.narrow.grounds == 0 { self.narrow.skip } else { 0 });
        let (nonce, a, asked) = match tamper::ground(self.o, &prefix, g) {
            Some(t) => t,
            None if g == 0 => {
                let mut q = prefix.clone();
                q.extend_from_slice(&0u64.to_le_bytes());
                (0, oracle::ask(self.o, &q), 1)
            }
            None if skip.get() > 0 => least_nonce(self.o, &prefix, g, &|e| {
                usable(e)
                    && (skip.get() == 0 || {
                        skip.set(skip.get() - 1);
                        false
                    })
            }),
            None => least_nonce(self.o, &prefix, g, &usable),
        };
        if g > 0 {
            self.narrow_note(g, nonce);
        }
        self.candidates += asked;
        self.absorb(&nonce.to_le_bytes());
        prefix.extend_from_slice(&nonce.to_le_bytes());
        self.nonces += 1;
        self.in_group = true;
        self.chain_step(prefix, a)
    }

    /// L11a B_FRAC: `G` at a fractional threshold `T`: the least nonce whose draw has PoW lane `< T`, absorbed last.
    pub fn ground_t(&mut self, t: u64) -> E {
        assert!(crate::params::B_FRAC && t >= 1 << 32, "a fractional threshold is a B_FRAC group's, at most 32 bits");
        let mut prefix = Vec::with_capacity(32 + self.buf.len() + 8);
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        let (nonce, a, asked) = least_nonce_t(self.o, &prefix, t);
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
        self.open_cached(tree, positions, leaf, None);
    }

    /// Same as [`Self::open`], supplying `cache` for a pruned [`Tree6`].
    pub fn open_cached(
        &mut self,
        tree: &Tree6,
        positions: &[usize],
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        cache: Option<&merkle::SubtreeCache>,
    ) {
        let mut b = Vec::new();
        for &p in positions {
            b.clear();
            leaf(p, &mut b);
            if tamper::open(tree.ht) {
                // dev tamper: a wrong leaf byte, its opening's queries asked of the oracle (an honest trace of a
                // wrong opening: V's path ends off the cap)
                b[0] ^= 1;
                let sib = tree.siblings_cached(p, cache);
                merkle::opening_trace_asked(self.o, p, &b, &sib, &mut self.trace);
                self.body.extend_from_slice(&b);
                for s in sib {
                    self.body.extend_from_slice(&s);
                }
                continue;
            }
            tree.opening_trace_cached(p, &b, &mut self.trace, cache);
            self.body.extend_from_slice(&b);
            for s in tree.siblings_cached(p, cache) {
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
    /// (stripping `zeros` known zero bytes and `tail_omit` trailing recoverable bytes) and pruned sibling digests
    /// to `payload` (NOT `self.body`), and appends the level-major queries to `self.trace`.
    pub fn open_compact(
        &mut self,
        tree: &Tree6,
        positions: &[usize],
        zeros: usize,
        tail_omit: usize,
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        payload: &mut Vec<u8>,
    ) {
        self.open_compact_cached(tree, positions, zeros, tail_omit, leaf, payload, None);
    }

    /// Same as [`Self::open_compact`], supplying `cache` for a pruned [`Tree6`].
    #[allow(clippy::too_many_arguments)]
    pub fn open_compact_cached(
        &mut self,
        tree: &Tree6,
        positions: &[usize],
        zeros: usize,
        tail_omit: usize,
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        payload: &mut Vec<u8>,
        cache: Option<&merkle::SubtreeCache>,
    ) {
        tree.open_compact_cached(positions, zeros, tail_omit, leaf, payload, &mut self.trace, cache);
    }

    /// Deterministic adaptive PoW position draw for compact multiproofs: scans PoW-passing nonces in increasing
    /// order up to `max_tries`, stopping at the first nonce whose pruned batch size is `<= target_bytes` (or keeping
    /// the smallest batch among `max_tries`), then commits that nonce and its `position_draws() - 1` draws.
    pub fn draw_positions_adaptive(
        &mut self,
        l: &crate::params::Level,
        zeros: usize,
        tail_omit: usize,
        target_bytes: usize,
        max_tries: usize,
    ) -> (Vec<usize>, usize) {
        self.draw_positions_adaptive_t(l, None, zeros, tail_omit, target_bytes, max_tries)
    }

    /// [`Transcript::draw_positions_adaptive`]; L11a B_FRAC: with `Some(T)`, the PoW test is `lane < T` (the level's
    /// `grind_query` is then `⌈64 − log₂ T⌉`, for the window size only).
    pub fn draw_positions_adaptive_t(
        &mut self,
        l: &crate::params::Level,
        t_pow: Option<u64>,
        zeros: usize,
        tail_omit: usize,
        target_bytes: usize,
        max_tries: usize,
    ) -> (Vec<usize>, usize) {
        assert!((1..=32).contains(&l.grind_query), "a group's grind is 1..=32 bits");
        let t_pow = t_pow.unwrap_or(1u64 << (64 - l.grind_query));
        assert!(max_tries >= 1);
        let wire_leaf = l.leaf_bytes - zeros - tail_omit;
        let mut prefix = Vec::with_capacity(32 + self.buf.len() + 8);
        prefix.extend_from_slice(&self.st);
        prefix.extend_from_slice(&self.buf);
        let n_draws = l.position_draws();
        let n_extra = n_draws.saturating_sub(1);
        let path = l.path();
        let from = 0u64;
        const MAX_DRAWS: usize = 32;
        let eval_buf = |o: &dyn Oracle, a0: Digest, extra_out: &mut [Digest], pos_out: &mut [usize]| -> usize {
            let mut cur_st = a0;
            if n_draws <= MAX_DRAWS {
                let mut draws = [[0u64; 2]; MAX_DRAWS];
                draws[0] = codec::chi(&a0);
                for d in 1..n_draws {
                    cur_st = oracle::ask(o, &cur_st);
                    extra_out[d - 1] = cur_st;
                    draws[d] = codec::chi(&cur_st);
                }
                merkle::positions_into(&draws[..n_draws], l.ht, pos_out);
            } else {
                let mut draws = Vec::with_capacity(n_draws);
                draws.push(codec::chi(&a0));
                for d in 1..n_draws {
                    cur_st = oracle::ask(o, &cur_st);
                    extra_out[d - 1] = cur_st;
                    draws.push(codec::chi(&cur_st));
                }
                merkle::positions_into(&draws, l.ht, pos_out);
            }
            merkle::compact_batch_bytes(pos_out, path, wire_leaf)
        };
        let (nonce, a0, extra, pos, sz) = if let Some((nonce, a0, cached, sz, asked)) = self.o.find_pow_matching_t(
            &prefix,
            from,
            t_pow,
            max_tries,
            target_bytes,
            n_extra,
            l.queries,
            &eval_buf,
        ) {
            self.candidates += asked;
            let (extra, pos) = cached.unwrap_or_else(|| {
                let mut extra = vec![[0u8; 32]; n_extra];
                let mut pos = vec![0usize; l.queries];
                let _ = eval_buf(self.o, a0, &mut extra, &mut pos);
                (extra, pos)
            });
            (nonce, a0, extra, pos, sz)
        } else {
            let eval_hit = |o: &dyn Oracle, nonce: u64, a0: Digest| -> (u64, Digest, Vec<Digest>, Vec<usize>, usize) {
                let mut extra = vec![[0u8; 32]; n_extra];
                let mut pos = vec![0usize; l.queries];
                let sz = eval_buf(o, a0, &mut extra, &mut pos);
                (nonce, a0, extra, pos, sz)
            };
            let mut best: Option<(u64, Digest, Vec<Digest>, Vec<usize>, usize)> = None;
            if max_tries == 1 {
                let (nonce, a0, asked) = next_pow_nonce_t(self.o, &prefix, from, t_pow);
                self.candidates += asked;
                best = Some(eval_hit(self.o, nonce, a0));
            } else {
                // Reuse each fetched nonce window across all passing nonces in strictly increasing order before
                // asking the next window, preserving bit-identical nonce selection with `find_pow_matching`.
                let g = l.grind_query;
                let w = window(g);
                let mut answers = vec![[0u8; 32]; w as usize];
                let mut first = from;
                let mut tries = 0usize;
                'search: loop {
                    let hits = std::sync::Mutex::new(Vec::<usize>::new());
                    oracle::batch_nonces_then(self.o, &prefix, first, &mut answers, &|off, sub| {
                        let mut local = Vec::new();
                        for (i, a) in sub.iter().enumerate() {
                            if codec::pow_ok_t(a, t_pow) {
                                local.push(off + i);
                            }
                        }
                        if !local.is_empty() {
                            hits.lock().unwrap().extend(local);
                        }
                    });
                    self.candidates += w;
                    let mut hits = hits.into_inner().unwrap();
                    hits.sort_unstable();
                    for idx in hits {
                        let cand = eval_hit(self.o, first + idx as u64, answers[idx]);
                        let sz = cand.4;
                        if best.as_ref().is_none_or(|b| sz < b.4) {
                            best = Some(cand);
                        }
                        tries += 1;
                        if sz <= target_bytes || tries >= max_tries {
                            break 'search;
                        }
                    }
                    first += w;
                }
            }
            best.unwrap()
        };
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

/// L11a B_FRAC: the least `ν ≥ from` with `pow_ok_t(O(prefix ‖ LE64 ν), T)`.
fn next_pow_nonce_t(o: &dyn Oracle, prefix: &[u8], from: u64, t: u64) -> (u64, Digest, u64) {
    if let Some((v, a, n)) = o.least_pow_nonce_t(prefix, from, t) {
        return (v, a, n);
    }
    let w = window(codec::t_ceil_bits(t));
    let mut answers = vec![[0u8; 32]; w as usize];
    let mut first = from;
    let mut asked = 0u64;
    loop {
        let least = std::sync::atomic::AtomicUsize::new(usize::MAX);
        oracle::batch_nonces_then(o, prefix, first, &mut answers, &|off, sub| {
            if let Some(i) = sub.iter().position(|a| codec::pow_ok_t(a, t)) {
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

/// L11a B_FRAC: the least `ν ≥ 0` with `pow_ok_t(O(prefix ‖ LE64 ν), T)`: the nonce, its answer, candidates asked.
pub fn least_nonce_t(o: &dyn Oracle, prefix: &[u8], t: u64) -> (u64, Digest, u64) {
    next_pow_nonce_t(o, prefix, 0, t)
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

/// m2a (dev, refv's negative controls on real proofs; never set in a timed run): one wrong prover message, the rest of
/// the proof honest. `LVM6_TAMPER_GROUND=g:n`: the `n`-th ground draw of grind `g` (0-based, in transcript order)
/// takes the least nonce that passes `g − 1` bits and fails `g` (so `V` must reject exactly at that group's PoW).
/// `LVM6_TAMPER_OPEN=ht:n`: the `n`-th opening of a tree of height `ht` gets its leaf's byte 0 flipped, its queries
/// asked of the oracle. Read once; unset, every call is one relaxed load.
pub mod tamper {
    use super::*;
    use std::sync::OnceLock;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn spec(var: &str) -> Option<(u32, usize)> {
        let v = std::env::var(var).ok()?;
        let (a, b) = v.split_once(':').unwrap_or_else(|| panic!("{var}: A:N"));
        Some((a.parse().expect("A"), b.parse().expect("N")))
    }
    static G: OnceLock<Option<(u32, usize)>> = OnceLock::new();
    static O: OnceLock<Option<(u32, usize)>> = OnceLock::new();
    static GN: AtomicUsize = AtomicUsize::new(0);
    static ON: AtomicUsize = AtomicUsize::new(0);

    /// Reserve logical G(1) indices exactly once per point, independently of
    /// rejected candidates. Never produce a path with an invalid PoW.
    pub(super) fn reserve_terminal_g1(count: usize) {
        if let Some((1, target)) = *G.get_or_init(|| spec("LVM6_TAMPER_GROUND")) {
            let first = GN.fetch_add(count, Ordering::Relaxed);
            assert!(!(first..first + count).contains(&target), "cannot tamper with a bounded G(1) point");
        }
    }

    pub(super) fn ground(o: &dyn Oracle, prefix: &[u8], g: u32) -> Option<(u64, Digest, u64)> {
        let (tg, tn) = (*G.get_or_init(|| spec("LVM6_TAMPER_GROUND")))?;
        if tg != g || GN.fetch_add(1, Ordering::Relaxed) != tn {
            return None;
        }
        let mut q = prefix.to_vec();
        q.extend_from_slice(&[0; 8]);
        let at = q.len() - 8;
        for nu in 0u64.. {
            q[at..].copy_from_slice(&nu.to_le_bytes());
            let a = oracle::ask(o, &q);
            if (g == 1 || codec::pow_ok(&a, g - 1)) && !codec::pow_ok(&a, g) {
                eprintln!("LVM6_TAMPER_GROUND: ground #{tn} of grind {g}: nonce {nu} (PoW lane {:#018x}: passes {} bits, fails {g})", codec::pow_lane(&a), g - 1);
                return Some((nu, a, nu + 1));
            }
        }
        unreachable!()
    }

    /// `narrow` (dev, exercises the rewind; never set in a timed run): `LVM6_NARROW_FORCE=n` reports an overflow
    /// on the first attempt of the `n`-th armed section (0-based, in proof order: 6.3, 6.4a, 6.4b of step 16).
    pub(super) fn narrow_overflow(attempt: usize) -> bool {
        static F: OnceLock<Option<usize>> = OnceLock::new();
        static SN: AtomicUsize = AtomicUsize::new(0);
        let Some(n) = *F.get_or_init(|| std::env::var("LVM6_NARROW_FORCE").ok().map(|v| v.parse().expect("LVM6_NARROW_FORCE=n")))
        else {
            return false;
        };
        if attempt != 0 {
            return false;
        }
        let hit = SN.fetch_add(1, Ordering::Relaxed) == n;
        if hit {
            eprintln!("LVM6_NARROW_FORCE: armed section #{n} rewound");
        }
        hit
    }

    pub(super) fn open(ht: u32) -> bool {
        let Some((th, tn)) = *O.get_or_init(|| spec("LVM6_TAMPER_OPEN")) else { return false };
        let hit = th == ht && ON.fetch_add(1, Ordering::Relaxed) == tn;
        if hit {
            eprintln!("LVM6_TAMPER_OPEN: opening #{tn} of a height-{ht} tree: leaf byte 0 flipped");
        }
        hit
    }
}

#[cfg(test)]
mod terminal_g1_tests {
    use super::*;
    use std::sync::Mutex;

    // Prefix tags 0..=21 are a valid path, 200 and 201 are dead ends.
    // Return exactly the PoW boundary for a miss and one less for a hit.
    struct Script {
        next: fn(u8, u64) -> Option<u8>,
        requests: Mutex<Vec<(u8, u64)>>,
    }

    fn hit(tag: u8) -> Digest {
        let mut a = [0; 32];
        a[0] = tag;
        a[8] = tag ^ 0x5a;
        a[16..24].copy_from_slice(&((1u64 << 63) - 1).to_le_bytes());
        a
    }

    impl Oracle for Script {
        fn name(&self) -> &'static str {
            "test"
        }
        fn ask(&self, q: &[u8]) -> Digest {
            if q == Q0 {
                return hit(255);
            }
            if q == hit(255) {
                return hit(0);
            }
            let nonce = codec::le64(&q[q.len() - 8..]);
            self.requests.lock().unwrap().push((q[0], nonce));
            match (self.next)(q[0], nonce) {
                Some(tag) => hit(tag),
                None => {
                    let mut a = [0; 32];
                    a[23] = 0x80;
                    a
                }
            }
        }
    }

    #[test]
    fn terminal_g1_backtracks_and_commits_only_the_successful_chain() {
        for (n, pending) in [(14, 32), (19, 1008), (21, 0)] {
            let o = Script {
                next: |state, nonce| match (state, nonce) {
                    (0, 0) => Some(200),
                    (0, 1) => Some(1),
                    (1, 0) => Some(201),
                    (1, 3) => Some(2),
                    (2..=20, 0) => Some(state + 1),
                    _ => None,
                },
                requests: Mutex::default(),
            };
            let mut tr = Transcript::start(&o, &[]);
            let mut body = vec![0x83; pending];
            tr.absorb(&body);
            let draws = tr.terminal_g1(n).unwrap();
            let mut expected = vec![(0, 0), (200, 0), (200, 1), (200, 2), (200, 3), (0, 1), (1, 0),
                                    (201, 0), (201, 1), (201, 2), (201, 3), (1, 1), (1, 2), (1, 3)];
            expected.extend((2..n as u8).map(|k| (k, 0)));
            assert_eq!(*o.requests.lock().unwrap(), expected);
            assert_eq!(tr.candidates, expected.len() as u64);
            assert_eq!((tr.draws, tr.nonces, tr.binds, tr.trace_len()), (n, n, 0, n + 2));
            assert!(tr.in_group() && tr.pending() == 0);
            assert_eq!(tr.state(), hit(n as u8));
            for i in 0..n {
                let nonce: u64 = match i { 0 => 1, 1 => 3, _ => 0 };
                let mut q = hit(i as u8).to_vec();
                if i == 0 {
                    q.extend_from_slice(&body);
                }
                body.extend_from_slice(&nonce.to_le_bytes());
                q.extend_from_slice(&nonce.to_le_bytes());
                let answer = hit(i as u8 + 1);
                assert_eq!(draws[i], codec::chi(&answer));
                assert_eq!(tr.trace[i + 2], (q, answer));
            }
            assert_eq!(tr.body, body);
        }
    }

    #[test]
    fn terminal_g1_accepts_last_nonce_in_each_field() {
        let o = Script {
            next: |s, n| (n == if s == 0 { 255 } else if s >= 10 { 1 } else { 3 }).then_some(s + 1),
            requests: Mutex::default(),
        };
        let mut tr = Transcript::start(&o, &[]);
        assert_eq!(tr.terminal_g1(21).unwrap().len(), 21);
        assert_eq!(tr.candidates, 256 + 9 * 4 + 11 * 2);
        assert_eq!(codec::le64(&tr.body), 255);
        assert!(tr.body[8..].chunks_exact(8).enumerate().all(|(i,q)| codec::le64(q) == if i < 9 { 3 } else { 1 }));
    }

    #[test]
    fn terminal_g1_failure_is_bounded_and_transactional() {
        for limit in [256, 4096] {
            let o = Script {
                next: if limit == 256 { |_, _| None } else { |s, _| (s < 13).then_some(s + 1) },
                requests: Mutex::default(),
            };
            let mut tr = Transcript::start(&o, &[]);
            tr.absorb(&[0x35; 32]);
            let before = (tr.state(), tr.buf.clone(), tr.body.clone(), tr.trace.clone());
            assert!(tr.terminal_g1(14).is_none());
            assert_eq!(tr.candidates, limit);
            assert_eq!(o.requests.lock().unwrap().len() as u64, limit);
            assert_eq!((tr.draws, tr.nonces, tr.binds), (0, 0, 0));
            assert!(!tr.in_group());
            assert_eq!(before, (tr.state(), tr.buf, tr.body, tr.trace));
        }
    }

    #[test]
    fn terminal_g1_keyed_oracle_and_exact_request_replay() {
        struct Record(oracle::Local, Mutex<Trace>);
        impl Oracle for Record {
            fn name(&self) -> &'static str { "local" }
            fn ask(&self, q: &[u8]) -> Digest {
                let a = self.0.ask(q);
                self.1.lock().unwrap().push((q.to_vec(), a));
                a
            }
        }
        struct Replay(Mutex<std::vec::IntoIter<(Vec<u8>, Digest)>>);
        impl Oracle for Replay {
            fn name(&self) -> &'static str { "service" }
            fn ask(&self, q: &[u8]) -> Digest {
                let (want, a) = self.0.lock().unwrap().next().expect("extra candidate");
                assert_eq!(q, want.as_slice());
                a
            }
        }
        fn run(o: &dyn Oracle) -> (u64, Vec<u8>, Trace) {
            let mut tr = Transcript::start(o, b"terminal G(1) test");
            for (n, pending) in [(14, 32), (19, 1008), (21, 0)] {
                let msg = vec![n as u8; pending];
                tr.absorb(&msg);
                let mut prefix = tr.state().to_vec();
                prefix.extend_from_slice(&msg);
                let (first, start) = (tr.trace_len(), tr.body_len());
                let values = tr.terminal_g1(n).unwrap();
                for (i, (q, a)) in tr.trace[first..].iter().enumerate() {
                    let nonce = codec::le64(&tr.body[start + 8 * i..]);
                    assert!(nonce < if i == 0 { 256 } else if i+11 >= n { 2 } else { 4 });
                    prefix.extend_from_slice(&nonce.to_le_bytes());
                    assert_eq!(*q, prefix);
                    assert!(codec::pow_ok(a, 1));
                    assert_eq!(values[i], codec::chi(a));
                    prefix = a.to_vec();
                }
            }
            assert_eq!(tr.trace_len(), 2 + 14 + 19 + 21);
            (tr.candidates, tr.body, tr.trace)
        }
        let record = Record(oracle::Local::keyed(&[0x69; 32]), Mutex::default());
        let result = run(&record);
        let requests = record.1.into_inner().unwrap();
        assert_eq!(requests.len() as u64, 2 + result.0);
        let replay = Replay(Mutex::new(requests.into_iter()));
        assert_eq!(run(&replay), result);
        assert_eq!(replay.0.lock().unwrap().len(), 0);
    }
}
