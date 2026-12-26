//! FORMAT6 §3–§4, the verifier's side of the hash chain, reading `BODY` and asking an [`Ask`].
//!
//! `fs6::transcript::Transcript` is the prover's side (it searches nonces and records the trace); this is the
//! reader of the same bytes: a ground group *reads* its nonce from `BODY` and checks the PoW lane, it never searches.
//! The codec (`χ`, the PoW lane, the PoW test) is `fs6::codec`'s.

use crate::{Digest, E, Part, Reject, Res, e_of, require};
use fs6::codec;
use std::collections::BTreeMap;

/// The oracle as `V_S` sees it.
pub trait Ask {
    fn ask(&mut self, q: &[u8], part: Part) -> Res<Digest>;
    /// Queries asked so far.
    fn asked(&self) -> usize;
}

/// Dev control: `REFV_FROZEN` is set (see [`TraceAsk`]'s `ask`).
pub fn frozen() -> bool {
    std::env::var_os("REFV_FROZEN").is_some()
}

/// `OProg.runSeq`: the `i`-th query is answered by the `i`-th trace entry, whose query must be the one asked.
/// With `key`, also the dev check that every answer is `Keccak-256(k ‖ q)` (the service's `SIGN` guarantees it in
/// the contract; a toy signature does not).
pub struct TraceAsk<'t> {
    tr: &'t [(Vec<u8>, Digest)],
    next: usize,
    key: Option<fs6::oracle::Local>,
}

impl<'t> TraceAsk<'t> {
    pub fn new(tr: &'t [(Vec<u8>, Digest)], key: Option<&[u8; 32]>) -> Self {
        Self { tr, next: 0, key: key.map(fs6::oracle::Local::keyed) }
    }

    /// `runSeq` uses every entry.
    pub fn finish(&self) -> Res<()> {
        require(self.next == self.tr.len(), Reject::TraceLeft(self.tr.len() - self.next))
    }
}

impl Ask for TraceAsk<'_> {
    fn ask(&mut self, q: &[u8], part: Part) -> Res<Digest> {
        let i = self.next;
        let (tq, ta) = self.tr.get(i).ok_or(Reject::TraceShort(part))?;
        // Dev control `REFV_FROZEN` (never an acceptance: `verify-front` then prints `FRONT-FROZEN`): the `i`-th answer
        // is taken whatever the query, so a walk of a tampered proof keeps the honest challenges and its arithmetic
        // alone shows which derived values read the tampered scalar.
        let frozen = frozen();
        require(frozen || tq.as_slice() == q, Reject::TraceMismatch(i, part))?;
        if let Some(k) = self.key.as_ref().filter(|_| !frozen) {
            require(fs6::Oracle::ask(k, q) == *ta, Reject::NotOracle(i))?;
        }
        self.next += 1;
        Ok(*ta)
    }

    fn asked(&self) -> usize {
        self.next
    }
}

/// The real oracle, recording `V_S`'s queries: re-derives the trace of any `π` (used to re-sign tampered proofs).
pub struct RecordAsk<'o> {
    pub o: &'o dyn fs6::Oracle,
    pub tr: fs6::Trace,
}

impl Ask for RecordAsk<'_> {
    fn ask(&mut self, q: &[u8], _part: Part) -> Res<Digest> {
        let a = self.o.ask(q);
        self.tr.push((q.to_vec(), a));
        Ok(a)
    }

    fn asked(&self) -> usize {
        self.tr.len()
    }
}

/// Per-part counters: `BODY` bytes, queries, nonces, chain draws, and every chain query's length (§3's length rule).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub body: usize,
    pub queries: usize,
    pub nonces: usize,
    pub draws: usize,
    /// Bind draws `B` (v2.2), not in `draws`.
    pub binds: usize,
    /// `(g, |buf|)` at every ground query, the nonce included (v2.2's bind rule: `g ≥ 15 ⟹ |buf| ≤ 56`).
    pub ground_bufs: Vec<(u32, usize)>,
    pub chain_lengths: Vec<usize>,
}

/// Where each part ended: chain state, `BODY` offset, trace index (the per-phase KAT checkpoints).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub part: Part,
    pub st: Digest,
    pub body_end: usize,
    pub queries_end: usize,
}

/// L11a (study): every ground group `(part, BODY offset of its nonce, the query before the nonce, threshold T)` with
/// `REFV_POW_LOG` set (the threshold-edge nonce tampers of `refv kat-slack`); `T = 2^(64−g)`, `u64::MAX` for `g = 0`.
pub static POW_LOG: std::sync::Mutex<Vec<(Part, usize, Vec<u8>, u64)>> = std::sync::Mutex::new(Vec::new());

fn pow_log(part: Part, off: usize, q: &[u8], t: u64) {
    if std::env::var_os("REFV_POW_LOG").is_some() {
        POW_LOG.lock().unwrap().push((part, off, q[..q.len() - 8].to_vec(), t));
    }
}

/// RF8 dev (`refv schedule-check`): every item the walk read or drew, in order, in `fs6::schedule`'s item language
/// (`E(k)`, `K(k)`, `Cap`, `B`, `G(g)`, `D(1)`; a cap's level index is not known here: `Cap(usize::MAX)`). Cleared when a
/// chain starts.
pub static ITEMS: std::sync::Mutex<Vec<fs6::schedule::Item>> = std::sync::Mutex::new(Vec::new());

fn log_item(it: fs6::schedule::Item) {
    ITEMS.lock().unwrap().push(it);
}

/// RF8 dev (`refv acc-selftest`): every challenge drawn (`G` and `D`), in order. Cleared when a chain starts.
pub static DRAWS: std::sync::Mutex<Vec<E>> = std::sync::Mutex::new(Vec::new());

/// RF8 dev: a mock oracle for walks without a proof (`refv schedule-check`, `refv acc-selftest`). Its `i`-th answer
/// depends on `i` and a seed only (not on the query): the challenge lanes are Keccak of `(seed, i)`, the PoW lane is 0
/// (every ground group passes with any nonce). NOT an oracle of the contract: nothing walked under it is a proof.
pub struct MockAsk {
    seed: u64,
    n: usize,
}

impl MockAsk {
    pub fn new(seed: u64) -> Self {
        Self { seed, n: 0 }
    }
}

impl Ask for MockAsk {
    fn ask(&mut self, _q: &[u8], _part: Part) -> Res<Digest> {
        let mut s = self.seed.to_le_bytes().to_vec();
        s.extend((self.n as u64).to_le_bytes());
        let d = crate::keccak::keccak256(&s);
        let mut a = [0u8; 32];
        a[..16].copy_from_slice(&d[..16]);
        self.n += 1;
        Ok(a)
    }

    fn asked(&self) -> usize {
        self.n
    }
}

pub struct VChain<'a> {
    ask: &'a mut dyn Ask,
    body: &'a [u8],
    off: usize,
    /// CompactB (`CompactBVerify.lean`): the pruned multiproofs after the front, zero-padded; `None` for a raw proof.
    payload: Option<&'a [u8]>,
    poff: usize,
    /// L8 (a): bits of `payload[poff]` already read by 228-bit labels (0 when byte-aligned).
    pbit: usize,
    st: Digest,
    buf: Vec<u8>,
    in_group: bool,
    part: Part,
    pub stats: BTreeMap<Part, Stats>,
    pub checkpoints: Vec<Checkpoint>,
    /// L9 DIET: `BODY` offsets of the derived scalars (`fs6::diet`), when the proof came in on the diet wire; empty
    /// otherwise (a logical proof: every scalar is read and checked).
    derived: Vec<usize>,
    /// Derived scalars read (as placeholders) and not yet settled: `(buf offset, BODY offset)`, in read order.
    pending: std::collections::VecDeque<(usize, usize)>,
    /// Every settled scalar: `(BODY offset, value)` (the logical proof's bytes there, for [`crate::full`]).
    pub settled: Vec<(usize, E)>,
}

impl<'a> VChain<'a> {
    /// `a₀ = O(q₀)`, `st = O(a₀ ‖ HDR)` (v2.5: `c` is not in the seed; `V_S` checks `c = stmtOf(HDR)` first), `buf = []`.
    pub fn start(ask: &'a mut dyn Ask, hdr: &[u8], body: &'a [u8]) -> Res<Self> {
        let mut ch = Self {
            ask,
            body,
            off: 0,
            payload: None,
            poff: 0,
            pbit: 0,
            st: [0; 32],
            buf: Vec::new(),
            in_group: false,
            part: Part::Seed,
            stats: BTreeMap::new(),
            checkpoints: Vec::new(),
            derived: Vec::new(),
            pending: Default::default(),
            settled: Vec::new(),
        };
        ITEMS.lock().unwrap().clear();
        DRAWS.lock().unwrap().clear();
        let a0 = ch.ask_counted(&fs6::transcript::Q0)?;
        let seed = [&a0[..], hdr].concat();
        ch.st = ch.ask_counted(&seed)?;
        Ok(ch)
    }

    /// CompactB: `BODY` is the front only; the openings are read from `payload`.
    pub fn set_payload(&mut self, payload: &'a [u8]) {
        self.payload = Some(payload);
    }

    /// L9 DIET: the derived scalars' `BODY` offsets (`fs6::diet::derived_body_offsets`): each is a placeholder that the
    /// walk must [`Self::settle`] before the next query.
    pub fn set_derived(&mut self, offsets: Vec<usize>) {
        self.derived = offsets;
    }

    /// L9 DIET: the value of a scalar the check after it pins. On the diet wire (the scalar was not sent: its slot
    /// is the oldest pending placeholder) the value is `solve()` (the check solved for it; `None`, a zero coefficient,
    /// rejects), written into the absorb buffer before the next query, so the transcript is the logical proof's; on a
    /// logical proof it is `read`, and the caller's check then decides. Either way the caller runs its check.
    pub fn settle(&mut self, read: E, solve: impl FnOnce() -> Option<E>) -> Res<E> {
        if self.derived.is_empty() {
            return Ok(read);
        }
        let (at, off) = self.pending.pop_front().expect("a settled scalar is a derived slot (fs6::diet)");
        let v = solve().ok_or(Reject::Derived(self.part))?;
        let mut b = Vec::with_capacity(16);
        codec::put_e(&mut b, crate::fs_e(v));
        self.buf[at..at + 16].copy_from_slice(&b);
        self.settled.push((off, v));
        Ok(v)
    }

    pub fn compact(&self) -> bool {
        self.payload.is_some()
    }

    /// CompactB: `n` payload bytes (counted in the part's `BODY` bytes).
    pub fn read_payload(&mut self, n: usize) -> Res<&'a [u8]> {
        let p = self.payload.expect("a compact proof");
        self.align_payload();
        require(p.len() - self.poff >= n, Reject::BodyShort(self.part))?;
        let b = &p[self.poff..self.poff + n];
        self.poff += n;
        self.cur().body += n;
        Ok(b)
    }

    /// L8 (a): `CompactBCodec.Reader.take` rounds the bit cursor up to a byte (a new opening batch's rows).
    fn align_payload(&mut self) {
        if self.pbit != 0 {
            self.poff += 1;
            self.pbit = 0;
        }
    }

    /// Bipartite 224-bit aligned sibling label (`CompactBCodec.Reader.digest`): 28 aligned bytes ->
    /// `[w[0..24], 0, 0, 0, 0, w[24..28]]`.
    pub fn read_label224(&mut self) -> Res<Digest> {
        let w = self.read_payload(28)?;
        Ok(fs6::merkle::unpack28(w))
    }

    /// L8 (a): a 228-bit sibling label (`CompactBCodec.Reader.digest` of 62d0a5bc) at the bit cursor: bytes `0..24`,
    /// the high nibble of byte 27, bytes `28..32`, little-endian bit fields; bytes `24..27` and byte 27's low nibble
    /// are zero (the trimmed node query never reads them). The part's `BODY` counts each byte the label touches once.
    pub fn read_label228(&mut self) -> Res<Digest> {
        let p = self.payload.expect("a compact proof");
        let start = 8 * self.poff + self.pbit;
        let end = start + 228;
        require(end <= 8 * p.len(), Reject::BodyShort(self.part))?;
        let bits = |at: usize, n: usize| -> u8 {
            let mut v = 0u8;
            for k in 0..n {
                let b = at + k;
                v |= ((p[b / 8] >> (b % 8)) & 1) << k;
            }
            v
        };
        let mut d: Digest = [0; 32];
        for (i, x) in d[..24].iter_mut().enumerate() {
            *x = bits(start + 8 * i, 8);
        }
        d[27] = bits(start + 192, 4) << 4;
        for (i, x) in d[28..].iter_mut().enumerate() {
            *x = bits(start + 196 + 8 * i, 8);
        }
        self.cur().body += end.div_ceil(8) - start.div_ceil(8);
        self.poff = end / 8;
        self.pbit = end % 8;
        Ok(d)
    }

    pub fn part(&self) -> Part {
        self.part
    }

    /// Dev (front walk): `BODY` bytes read so far.
    pub fn body_off(&self) -> usize {
        self.off
    }

    /// Dev (front walk): queries asked so far.
    pub fn asked(&self) -> usize {
        self.ask.asked()
    }

    pub fn state(&self) -> Digest {
        self.st
    }

    /// Close the current part (checkpoint) and open `p`.
    pub fn phase(&mut self, p: Part) {
        self.checkpoint();
        self.part = p;
    }

    fn checkpoint(&mut self) {
        self.checkpoints.push(Checkpoint {
            part: self.part,
            st: self.st,
            body_end: self.off,
            queries_end: self.ask.asked(),
        });
    }

    fn cur(&mut self) -> &mut Stats {
        self.stats.entry(self.part).or_default()
    }

    fn ask_counted(&mut self, q: &[u8]) -> Res<Digest> {
        let part = self.part;
        let a = self.ask.ask(q, part)?;
        self.cur().queries += 1;
        Ok(a)
    }

    /// `n` bytes of `BODY`.
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        require(self.body.len() - self.off >= n, Reject::BodyShort(self.part))?;
        let b = &self.body[self.off..self.off + n];
        self.off += n;
        self.cur().body += n;
        Ok(b)
    }

    /// A prover message: read and absorbed.
    fn absorb(&mut self, n: usize) -> Res<&'a [u8]> {
        let start = self.off;
        let b = self.take(n)?;
        // L9 DIET: derived placeholders in this read wait for `settle`
        for &d in self.derived.iter().filter(|&&d| d >= start && d < start + n) {
            assert!(d + 16 <= start + n, "a derived scalar is read whole");
            self.pending.push_back((self.buf.len() + d - start, d));
        }
        self.buf.extend_from_slice(b);
        Ok(b)
    }

    /// `E(k)`.
    pub fn read_e(&mut self, k: usize) -> Res<Vec<E>> {
        log_item(fs6::schedule::Item::E(k));
        let b = self.absorb(16 * k)?;
        Ok(b.chunks_exact(16).map(|x| e_of(codec::get_e(x))).collect())
    }

    /// `K(k)`.
    pub fn read_k(&mut self, k: usize) -> Res<Vec<u64>> {
        log_item(fs6::schedule::Item::K(k));
        let b = self.absorb(8 * k)?;
        Ok(b.chunks_exact(8).map(codec::le64).collect())
    }

    /// `CAP(i)` of `2^lv` digests: read and absorbed.
    pub fn read_cap(&mut self, lv: u32) -> Res<Vec<Digest>> {
        log_item(fs6::schedule::Item::Cap(usize::MAX));
        let b = self.absorb(32 << lv)?;
        Ok(b.chunks_exact(32).map(|x| x.try_into().unwrap()).collect())
    }

    /// Opening bytes: read, not absorbed.
    pub fn read_plain(&mut self, n: usize) -> Res<&'a [u8]> {
        self.take(n)
    }

    /// An opening's leaf or node query (§5): counted, not a chain step.
    pub fn ask_plain(&mut self, q: &[u8]) -> Res<Digest> {
        self.ask_counted(q)
    }

    fn chain_step(&mut self, q: &[u8]) -> Res<Digest> {
        assert!(self.pending.is_empty(), "every derived scalar is settled before the next query (fs6::diet)");
        let a = self.ask_counted(q)?;
        let s = self.cur();
        s.chain_lengths.push(q.len());
        self.st = a;
        self.buf.clear();
        Ok(a)
    }

    /// `B` (v2.2): one draw of `st ‖ buf` whose value and PoW lane are ignored; only the state moves. It does not
    /// open a group (no challenge follows it without a `G`).
    pub fn bind(&mut self) -> Res<()> {
        log_item(fs6::schedule::Item::B);
        let q = [&self.st[..], &self.buf].concat();
        self.chain_step(&q)?;
        self.cur().binds += 1;
        self.in_group = false;
        Ok(())
    }

    /// `G(g)`: read the 8-byte nonce, absorb it last, draw; the PoW lane must be `< 2^(64−g)`. Returns `χ`.
    pub fn ground(&mut self, g: u32) -> Res<E> {
        self.ground_t(g, None)
    }

    /// [`VChain::ground`]; L11a B_FRAC: with `Some(T)` the PoW lane must be `< T` (`g` is then `⌈64 − log₂ T⌉`,
    /// recorded for the ShortFront's width rule only).
    pub fn ground_t(&mut self, g: u32, t: Option<u64>) -> Res<E> {
        log_item(fs6::schedule::Item::G(g));
        let at = self.off;
        self.absorb(8)?;
        let n = self.buf.len();
        let s = self.cur();
        s.nonces += 1;
        s.ground_bufs.push((g, n));
        let q = [&self.st[..], &self.buf].concat();
        let thr = t.unwrap_or(if g == 0 { u64::MAX } else { 1u64 << (64 - g) });
        pow_log(self.part, at, &q, thr);
        let a = self.chain_step(&q)?;
        self.cur().draws += 1;
        let ok = match t {
            Some(t) => codec::pow_ok_t(&a, t),
            None => codec::pow_ok(&a, g),
        };
        require(ok, Reject::Pow(self.part))?;
        self.in_group = true;
        DRAWS.lock().unwrap().push(e_of(codec::chi(&a)));
        Ok(e_of(codec::chi(&a)))
    }

    /// One further draw `D(1)`: the query is `st` (32 bytes). Only inside a group, with nothing absorbed since the
    /// last draw: the schedule guarantees both, so a violation is a `refv` bug.
    pub fn draw(&mut self) -> Res<E> {
        assert!(self.in_group && self.buf.is_empty(), "a further draw follows a draw, with an empty buffer");
        log_item(fs6::schedule::Item::D(1));
        let q = self.st;
        let a = self.chain_step(&q)?;
        self.cur().draws += 1;
        DRAWS.lock().unwrap().push(e_of(codec::chi(&a)));
        Ok(e_of(codec::chi(&a)))
    }

    pub fn draws(&mut self, k: usize) -> Res<Vec<E>> {
        (0..k).map(|_| self.draw()).collect()
    }

    /// `G(g)`, `D(k − 1)`: `k` values, the ground draw first (a point, the positions' draws, a group's maps).
    pub fn group(&mut self, g: u32, k: usize) -> Res<Vec<E>> {
        self.group_t(g, None, k)
    }

    /// [`VChain::group`] with [`VChain::ground_t`]'s threshold.
    pub fn group_t(&mut self, g: u32, t: Option<u64>, k: usize) -> Res<Vec<E>> {
        let mut v = vec![self.ground_t(g, t)?];
        v.extend(self.draws(k - 1)?);
        Ok(v)
    }
}

/// L11a B_FRAC: the fractional threshold of a shape-B WHIR group (`fs6::params::pb_t`), `None` at any other shape.
pub fn pb_t(sh: &crate::shape::Shape, k: fs6::params::PbGroup) -> Option<u64> {
    if sh.magic == fs6::schedule::MAGIC_B { fs6::params::pb_t(k) } else { None }
}

impl<'a> VChain<'a> {

    /// After the last item: `BODY` used up exactly (§2). Nothing absorbed is left unbound: the last item of the
    /// schedule is a draw.
    pub fn finish(mut self) -> Res<(BTreeMap<Part, Stats>, Vec<Checkpoint>)> {
        self.checkpoint();
        require(self.off == self.body.len(), Reject::BodyLeft(self.body.len() - self.off))?;
        self.align_payload();
        if let Some(p) = self.payload {
            // CompactB: the payload's capacity after the last multiproof is zero padding
            require(p[self.poff..].iter().all(|&b| b == 0), Reject::BodyLeft(p.len() - self.poff))?;
            // l49: and the payload has the least admissible size holding its content (`CompactBVerify.tightBC`)
            require(fs6::params::compact_payload_len(self.poff) == Some(p.len()), Reject::BodyLeft(p.len() - self.poff))?;
        }
        assert!(self.buf.is_empty(), "the schedule ends on a draw");
        Ok((self.stats, self.checkpoints))
    }
}
