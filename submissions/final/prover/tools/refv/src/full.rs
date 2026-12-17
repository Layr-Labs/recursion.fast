//! The full `V_S`: every part of FORMAT6 §6 walked by refv (one verifier; R3's `r3v` `refv-full` is a wrapper of this).
//!
//! [`FullStubs`] fills [`crate::vs::Stubs`]: §6.2 is R2's [`crate::tree::verify`], §6.3 [`crate::sponge::verify`],
//! §6.4a [`crate::typed::verify_typed`] then the native `Φ_Q(accOut.pt) = accOut.y` (FORMAT6 §T, `V_S`'s last check,
//! order-independent), §6.4b [`crate::minibus::verify`]. `h` and `accIn` are read from `HDR`, never from a prover's
//! side file. [`verify_full_file`] is `acc` on the signed file and also requires FORMAT6's 53 claims and `qS = 4,349`.
//!
//! STUBs (until CD's generator, R3-node.md §3): the typed circuit `Q` (`r3typed::circuit`, or `$LVM6_Q_BLOB`), the
//! mini-bus tables (`r3mb::stub`, seed [`MB_SEED`]); a proof is valid "for STUB Q/MB" only.

use crate::chain::{TraceAsk, VChain};
use crate::format::{QUERY_CAP, from_file, sig_ok, trace_digest};
use crate::shape::Shape;
use crate::stack::Commit;
use crate::vs::{Deferred, Report, Stubs, verify_pi_derived};
use crate::{Digest, E, Reject, Res, require};

/// The mini-bus STUB tables' seed (`lvm6-prover full6`'s `MB_SEED`).
pub const MB_SEED: u64 = 1;
/// FORMAT6 v2.4 §6.5 / §7 (R9: `qS` is the build's shape's: 4,349 at `P18`, 4,106 at `P17`).
pub const FULL_CLAIMS: usize = 53;
/// Shape B combines the typed regions and Y lanes and can defer the entire link (`fs6::params::PB_CLAIMS`).
pub const FULL_CLAIMS_B: usize = fs6::params::PB_CLAIMS;

/// Which parts a proof carries: `all`, or a comma list of `tree`, `sponge`, `typed`, `mb` (dev proofs of a prefix).
#[derive(Clone, Debug)]
pub struct FullStubs {
    pub h: Digest,
    pub tree: bool,
    pub sponge: bool,
    pub typed: bool,
    pub mb: bool,
    /// `HDR`'s lanes (the typed `PUB` region) and `accIn`.
    pub hdr_lanes: Vec<u64>,
    pub acc_in: Vec<E>,
    /// H6: a shape-B proof (magic version 3): `p_B` (read by [`Stubs::pre`]) and copy B's `PUB` base lanes.
    pub b: bool,
    pub p_b: Vec<E>,
    pub hdr: Vec<u8>,
    /// C12: §6.4a's part of the Hotwire lookup, for the row side.
    pub hot: Option<crate::typed::HotV>,
}

impl FullStubs {
    pub fn new(hdr: &[u8], parts: &str) -> Self {
        let all = parts == "all";
        let has = |p: &str| all || parts.split(',').any(|x| x == p);
        Self {
            h: hdr[24..56].try_into().unwrap(),
            tree: has("tree") || has("sponge") || has("typed") || has("mb"),
            sponge: has("sponge"),
            typed: has("typed"),
            mb: has("mb"),
            // P17F: `Q` reads `HDR` with version 1's magic (`fs6::schedule::hdr_pub`; `V`'s `hdrBytes`)
            hdr_lanes: fs6::schedule::hdr_pub(hdr).chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect(),
            acc_in: hdr[120..].chunks_exact(16).map(|b| crate::e_of(fs6::codec::get_e(b))).collect(),
            b: hdr[..8] == fs6::schedule::MAGIC_B,
            p_b: Vec::new(),
            hdr: hdr.to_vec(),
            hot: None,
        }
    }

    pub fn is_full(&self) -> bool {
        self.tree && self.sponge && self.typed && self.mb
    }
}

impl Stubs for FullStubs {
    fn pre<'a>(&mut self, ch: &mut VChain<'a>, sh: &Shape) -> Res<()> {
        if self.b {
            self.p_b = ch.read_e(sh.phi_vars)?;
        }
        Ok(())
    }

    fn tree<'a>(&mut self, ch: &mut VChain<'a>, sh: &Shape, _c: &Commit) -> Res<Vec<Deferred>> {
        if !self.tree || self.b {
            return Ok(Vec::new());
        }
        Ok(crate::tree::verify(ch, sh.log_blocks as usize, &self.h)?.deferred())
    }

    fn rest<'a>(&mut self, ch: &mut VChain<'a>, _sh: &Shape, _c: &Commit) -> Res<Vec<Deferred>> {
        if self.b {
            return self.rest_b(ch);
        }
        let mut d: Vec<Deferred> = Vec::new();
        if self.sponge {
            d.extend(crate::sponge::verify(ch, &r3sponge::cont_rows())?.deferred());
        }
        if self.typed {
            let circ = r3typed::circuit();
            let (pt, y) = self.acc_in.split_at(self.acc_in.len() - 1);
            let out = crate::typed::verify_typed(ch, circ, &self.hdr_lanes, pt, y[0])?;
            require(out.acc_ok(circ), Reject::AccOut)?;
            d.extend(out.deferred());
        }
        if self.mb {
            let tabs = r3mb::export::tables_in_use(MB_SEED);
            d.extend(crate::minibus::verify(ch, &tabs)?);
        }
        Ok(d)
    }
}

impl FullStubs {
    /// H6 shape B's §6.3–§6.4 (SPEC-B §2 rows 3–7): the sponge at `κ_s = 14` over two halves, §6.4a over `Q2`, the
    /// mini-bus over the doubled tables.
    fn rest_b<'a>(&mut self, ch: &mut VChain<'a>) -> Res<Vec<Deferred>> {
        use r3core::layout::b;
        let mut d: Vec<Deferred> = Vec::new();
        // RF6: the sponge's input end (its point, bit weights and value) and test points, kept for the bus
        let mut sp_end: Option<crate::sponge::SpongeV> = None;
        if self.sponge {
            let sv = crate::sponge::verify_on(ch, &b::SP, &r3sponge::cont_rows_b())?;
            if std::env::var_os("REFV_DUMP").is_some() {
                sv.dump_weights();
                // D2 (dev): `Q2`'s region weight at two test points made of the sponge's challenges (a typed point
                // and a stack point), word by word through Lean's `vB`, and through the Lean move tables if
                // `REFV_MOVES` names their text; the prover prints its relocated regions' weight there (`B-WEIGHT`)
                let z = crate::sponge::weight_test_point(b::STACK_LOG, &sv.r, &sv.rho, &sv.lambda);
                let ry = crate::sponge::region_test_point(&sv.r, &sv.rho, &sv.lambda);
                let moves = std::env::var("REFV_MOVES").ok().map(|p| {
                    crate::typed::lean_moves(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("REFV_MOVES {p}: {e}")))
                });
                let (w, com, virt) = crate::typed::d2_region_weight(r3typed::circuit(), &ry, &z, moves.as_ref());
                eprintln!("B-WEIGHT region ks+sflat+sigma | w {:016x}:{:016x}", w.c0, w.c1);
                if let Some(c) = com {
                    let all = w + c;
                    eprintln!("B-WEIGHT region all | w {:016x}:{:016x}", all.c0, all.c1);
                }
                eprintln!("{}", if virt == 0 { "KSW-NV ok (no ks, sflat or sigma word on a virtual Y cell)".to_string() } else { format!("KSW-NV FAIL: {virt} region words on virtual Y cells") });
            }
            d.extend(sv.deferred());
            sp_end = Some(sv);
        }
        if self.typed && fs6::params::B_FROB6 {
            // RF6: §6.4a in its 21-round form with one plane scalar `v_W`, then (part `mb`) the Frobenius bus
            let circ = r3typed::circuit();
            let u = |o: usize| u64::from_le_bytes(self.hdr[o..o + 8].try_into().unwrap());
            let (n, h, vk): (u64, Digest, Digest) = (u(16), self.hdr[24..56].try_into().unwrap(), self.hdr[88..120].try_into().unwrap());
            let c_b = crate::keccak::leaf_stmt(&h, n);
            let mut acc_b: Vec<fs6::E> = self.p_b.iter().map(|e| [e.c0, e.c1]).collect();
            acc_b.push([0, 0]);
            let hb = fs6::schedule::header(&fs6::params::SHAPE, 1, n, &h, &c_b, &vk, Some(&acc_b));
            let pub_b: Vec<u64> = hb.chunks_exact(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect();
            let (pt, y) = self.acc_in.split_at(self.acc_in.len() - 1);
            let out = if crate::sponge::ride_on() {
                // RF7: the zerocheck and the wiring rode the sponge core's rounds; §6.4a is `E(1)` (`v_W`) and the
                // deterministic typed end on what the riders left (Lean `typedEndB`)
                let rv = sp_end.as_ref().and_then(|sv| sv.ride.as_ref()).ok_or(Reject::FullShape)?;
                crate::typed::verify_typed_end_b(ch, circ, &self.hdr_lanes, &pub_b, pt, y[0], &self.p_b, &rv.xpt, rv.gamma, &rv.r_y, rv.w_fin)?
            } else {
                crate::typed::verify_typed_b21(ch, circ, &self.hdr_lanes, &pub_b, pt, y[0], &self.p_b)?
            };
            let v_w = out.planes[0];
            let dump = std::env::var_os("REFV_DUMP").is_some();
            let hx = |e: E| format!("{:016x}:{:016x}", e.c0, e.c1);
            if self.mb {
                let sv = sp_end.as_ref().ok_or(Reject::FullShape)?;
                let bus = crate::frob::verify_bus(ch, sv.v_sp, v_w)?;
                let (r_sp, omega, ry) = (sv.slice_point.clone(), sv.omega.clone(), out.r_y.clone());
                if dump {
                    let z = crate::sponge::weight_test_point(b::STACK_LOG, &sv.r, &sv.rho, &sv.lambda);
                    eprintln!("B-CLAIM 2 frob bundle | v {}", hx(bus.c_fin));
                    eprintln!("B-FROB mu {} c0 {} cfin {}", hx(bus.mu), hx(bus.c0), hx(bus.c_fin));
                    eprintln!("B-WEIGHT 2 frob bundle | w {}", hx(crate::frob::bundle_weight(&bus, &r_sp, &omega, &ry, &z)));
                }
                // the bundle is stack claim 2, before the sponge's `c_tot` and link
                let c_fin = bus.c_fin;
                d.insert(
                    0,
                    Box::new(move |_: &crate::stack::Maps| {
                        (Box::new(move |x: &[E]| crate::frob::bundle_weight(&bus, &r_sp, &omega, &ry, x)) as Box<dyn Fn(&[E]) -> E>, c_fin)
                    }),
                );
            }
            // the region claim: the relocated regions' weight (word by word through Lean's `vB`; `com` through the
            // Lean move tables if `REFV_MOVES` names their text), value `region_total + v_W`
            let val = out.region_total + v_w;
            if dump {
                eprintln!("B-CLAIM relocated typed region | v {}", hx(val));
            }
            let moves = std::env::var("REFV_MOVES").ok().map(|p| {
                crate::typed::lean_moves(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("REFV_MOVES {p}: {e}")))
            });
            let ry = out.r_y.clone();
            d.push(Box::new(move |_: &crate::stack::Maps| {
                (
                    Box::new(move |x: &[E]| {
                        let (w, com, _) = crate::typed::d2_region_weight(r3typed::circuit(), &ry, x, moves.as_ref());
                        w + com.unwrap_or(E::new(0, 0))
                    }) as Box<dyn Fn(&[E]) -> E>,
                    val,
                )
            }));
            return Ok(d);
        }
        if self.typed {
            let circ = r3typed::circuit();
            let u = |o: usize| u64::from_le_bytes(self.hdr[o..o + 8].try_into().unwrap());
            let (n, h, vk): (u64, Digest, Digest) = (u(16), self.hdr[24..56].try_into().unwrap(), self.hdr[88..120].try_into().unwrap());
            let c_b = crate::keccak::leaf_stmt(&h, n);
            // copy B's PUB: HDR's lanes with c′ = c_B, accIn = (p_B, ·) (version 1's magic; y set to h₁(1) later)
            let mut acc_b: Vec<fs6::E> = self.p_b.iter().map(|e| [e.c0, e.c1]).collect();
            acc_b.push([0, 0]);
            let hb = fs6::schedule::header(&fs6::params::SHAPE, 1, n, &h, &c_b, &vk, Some(&acc_b));
            let pub_b: Vec<u64> = hb.chunks_exact(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect();
            let (pt, y) = self.acc_in.split_at(self.acc_in.len() - 1);
            // C12: the Hotwire lookup's layout (shape B's mini-bus tables as its description)
            let lay = if fs6::params::B_HOTWIRE {
                Some(r3mb::hot::HotLayout::of(&r3mb::export::tables_b(r3typed::circuit::minibus().ok_or(Reject::FullShape)?)))
            } else {
                None
            };
            let out = crate::typed::verify_typed_b(ch, circ, &self.hdr_lanes, &pub_b, pt, y[0], &self.p_b, lay.as_ref())?;
            d.extend(out.deferred());
            self.hot = out.hot.clone();
        }
        if self.mb && fs6::params::B_HOTWIRE {
            // C12: the row side in the mini-bus's place
            let h = self.hot.take().ok_or(Reject::FullShape)?;
            d.push(crate::hot::verify_rows(ch, &h)?);
        } else if self.mb {
            let tabs = r3mb::export::tables_b(r3typed::circuit::minibus().ok_or(Reject::FullShape)?);
            d.extend(crate::minibus::verify(ch, &tabs)?);
        }
        Ok(d)
    }
}

/// `acc vk c p` with every part walked; for `parts = all`, also FORMAT6's 53 claims and `qS = 4,349` queries.
pub fn verify_full_file(sh: &Shape, vk: &Digest, c: &Digest, file: &[u8], key: Option<&[u8; 32]>, parts: &str) -> Res<Report> {
    let mut s = from_file(file).ok_or(Reject::File)?;
    // L6: a shape-B CompactB proof (6fb4cd8e's short front) is expanded to its logical front first
    let derived;
    (s.pi, derived) = expand(&s.pi, vk)?;
    // P17F: `V` dispatches on `HDR`'s magic (version 2: the final step's shape)
    let sh = &crate::shape::for_pi(sh, &s.pi);
    for (i, (q, _)) in s.tr.iter().enumerate() {
        require(q.len() <= QUERY_CAP, Reject::QueryCap(i))?;
    }
    require(s.tr.len() <= sh.qv, Reject::TraceLen(s.tr.len()))?;
    require(sig_ok(vk, &trace_digest(&s.tr), &s.sig), Reject::Sig)?;
    require(s.pi.len() >= sh.hdr_len(), Reject::HdrLen)?;
    let mut stubs = FullStubs::new(&s.pi[..sh.hdr_len()], parts);
    let mut ask = TraceAsk::new(&s.tr, key);
    let rep = verify_pi_derived(sh, vk, c, &s.pi, &mut ask, &mut stubs, derived)?;
    ask.finish()?;
    if stubs.is_full() {
        let want = if stubs.b { FULL_CLAIMS_B } else { FULL_CLAIMS };
        require(rep.claims == want && rep.queries == sh.qs, Reject::FullShape)?;
    }
    Ok(rep)
}

/// Dev (front walk): the signature, the header and the transcript of a shape-B file up to the end of the stub parts
/// in `parts` (`sponge`, or `sponge,typed`), every query against the trace (and the keyed oracle with `key`); the
/// openings are not walked. Returns `(BODY offset, queries, deferred claims)`.
pub fn verify_front_file(sh: &Shape, vk: &Digest, c: &Digest, file: &[u8], key: Option<&[u8; 32]>, parts: &str) -> Res<(usize, usize, usize)> {
    let mut s = from_file(file).ok_or(Reject::File)?;
    let derived;
    (s.pi, derived) = expand(&s.pi, vk)?;
    let sh = &crate::shape::for_pi(sh, &s.pi);
    require(sig_ok(vk, &trace_digest(&s.tr), &s.sig), Reject::Sig)?;
    require(s.pi.len() >= sh.hdr_len(), Reject::HdrLen)?;
    let mut stubs = FullStubs::new(&s.pi[..sh.hdr_len()], parts);
    let mut ask = TraceAsk::new(&s.tr, key);
    // `batch` among the parts: §6.5's ground group too (after `sponge,typed,mb`)
    let batch = parts.split(',').any(|x| x == "batch");
    crate::vs::walk_front(sh, vk, c, &s.pi, &mut ask, &mut stubs, derived, batch)
}

/// L6/L9: a CompactB wire proof (its length; L9 DIET: the magic is not on the wire) to its logical form, with the
/// derived scalars' `BODY` offsets (L9 DIET; empty otherwise); any other proof as is (a logical proof).
pub fn expand(pi: &[u8], vk: &Digest) -> Res<(Vec<u8>, Vec<usize>)> {
    let is_b_wire = fs6::params::B_DIET
        || (fs6::params::B_WIRE_DIET && pi.len() >= 8 && pi[0] == 0x53 && pi[7] == 0x03)
        || (pi.len() >= 8 && pi[..8] == fs6::schedule::MAGIC_B);
    if fs6::params::compact_len_ok(pi.len()) && is_b_wire {
        let derived = if fs6::params::B_DIET { fs6::diet::derived_body_offsets() } else { Vec::new() };
        Ok((fs6::params::unpack_compact(pi, vk).ok_or(Reject::File)?, derived))
    } else {
        Ok((pi.to_vec(), Vec::new()))
    }
}

/// L9 DIET: the logical proof of an accepted CompactB wire proof: [`expand`]'s, with the solved derived scalars in
/// their slots (the bytes the logical verifier reads; for the logical-form tampers of `refv kat-full`).
pub fn logical_of(sh: &Shape, vk: &Digest, c: &Digest, file: &[u8], key: Option<&[u8; 32]>) -> Res<Vec<u8>> {
    let rep = verify_full_file(sh, vk, c, file, key, "all")?;
    let (mut pi, _) = expand(&from_file(file).ok_or(Reject::File)?.pi, vk)?;
    let h = sh.hdr_len();
    for (off, v) in rep.settled {
        let mut b = Vec::with_capacity(16);
        fs6::codec::put_e(&mut b, crate::fs_e(v));
        pi[h + off..h + off + 16].copy_from_slice(&b);
    }
    Ok(pi)
}

/// Kind R on a full proof: `π'`'s trace re-derived from the keyed oracle by walking the full `V_S` on it (up to the
/// check that rejects), signed with the toy key `sign_seed`.
pub fn resign_full(sh: &Shape, vk: &Digest, c: &Digest, pi: &[u8], key: &[u8; 32], sign_seed: u8) -> Vec<u8> {
    let o = fs6::oracle::Local::keyed(key);
    let mut ask = crate::chain::RecordAsk { o: &o, tr: Vec::new() };
    // L9 DIET: a wire proof is walked as `verify_full_file` walks it (its logical form, the derived scalars solved)
    if let Ok((lp, derived)) = expand(pi, vk) {
        let sh = &crate::shape::for_pi(sh, &lp);
        if lp.len() >= sh.hdr_len() {
            let mut stubs = FullStubs::new(&lp[..sh.hdr_len()], "all");
            let _ = verify_pi_derived(sh, vk, c, &lp, &mut ask, &mut stubs, derived);
        }
    }
    let (_, sig) = crate::format::toy_sign(sign_seed, &trace_digest(&ask.tr));
    crate::format::to_file(&crate::format::Signed { pi: pi.to_vec(), tr: ask.tr, sig })
}

/// One item of the full schedule (`fs6::schedule::fixed_parts(SHAPE, true)`) and where its bytes sit in `π`.
#[derive(Clone, Debug)]
pub struct ItemAt {
    pub part: String,
    pub index: usize,
    pub item: fs6::schedule::Item,
    /// Offset in `π` (after `HDR`) and length in bytes (0 for `D`, `B`).
    pub off: usize,
    pub len: usize,
}

/// Every item of the full schedule with its offset in `π`.
pub fn item_map(sh: &Shape) -> Vec<ItemAt> {
    use fs6::schedule::Item::*;
    // P17F: the item list of the shape `sh` is (the final step's when its magic is `MAGIC_F`)
    let f = if sh.magic == fs6::schedule::MAGIC_B {
        fs6::params::PB
    } else if sh.magic == fs6::schedule::MAGIC_F {
        fs6::params::final_shape().expect("final shape")
    } else {
        fs6::params::SHAPE
    };
    let mut off = sh.hdr_len();
    let mut v = Vec::new();
    for (part, items) in fs6::schedule::parts_of(&f) {
        for (index, &item) in items.iter().enumerate() {
            let len = match item {
                E(k) => 16 * k,
                K(k) => 8 * k,
                Cap(i) => f.levels[i].cap_bytes(),
                G(_) => 8,
                D(_) | B => 0,
                Open(i) => f.levels[i].queries * f.levels[i].opening_bytes(),
            };
            v.push(ItemAt { part: part.clone(), index, item, off, len });
            off += len;
        }
    }
    v
}
