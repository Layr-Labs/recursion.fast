//! EV544-C5-232221 Shape B, the pure-node final proof (`M = 22`, `sp_log = 13`, `60` half-slots, `zpB = 4`,
//! `fold = [6, 4, 4]`, `ht = [23, 22, 21]`, `R = [7, 10, 13]`, 224-bit bipartite-parity `BipartiteMerkle`,
//! `Subfield32` L0/L1/L2 domain, zero Hotwire, zero mini-bus, zero `SpongeTranspose`, `no-fold`):
//! step 16 proves `c_16 = nodeStmt(c_15, L_16)` from two `EV-KING-544` (`d1341e7`) `P17` SNARK children:
//! - child A = step 15's `P17` node proof (`prev.bin`, `VSc6` 281,976 B fallback format),
//! - child B = a `P17` leaf-mode proof of `L_16` produced in this step.
//!
//! Each copy's blocks (`com[0..14]`, `STREAM`, `Y`, `X`) are built on a `P17_EVERY` (`2^22`-word)
//! scratch stack and copied contiguously into Shape B's `placeB` (`2^22`-word) stack, then the
//! two-half `D = 3, S = 8` sponge witness (`SP` at half-slots `0..24`) is finished in place.

use std::time::Instant;

use primitives::field::F64;
use primitives::transcript::ProverState;
use r3core::claim::{PClaim, check_all};
use r3core::layout::{self, b};
use r3core::open6;

use crate::format::Signed;
use crate::keccak::{leaf_stmt, node_stmt};
use crate::prove6::{Child, Proved, write_stream};
use fs6::Digest;

/// Dev (`LVM6_B_CHECK`): part `name` of shape B's schedule as its verifier reads it from a proof's `BODY` and trace:
/// the scalars of its `E` items and the draws of its groups (`G`, `D`), each in order.
fn part_values(sh: &fs6::params::Shape, body: &[u8], trace: &fs6::Trace, name: &str) -> (Vec<primitives::field::F128>, Vec<primitives::field::F128>) {
    use fs6::schedule::Item;
    use primitives::field::F128;
    let (off, len, q0, qn) = fs6::schedule::part_position_b(sh, name);
    let items = fs6::schedule::fixed_parts_b(sh).into_iter().find(|(n, _)| n == name).expect("a part of shape B's schedule").1;
    let (mut at, mut q) = (off, q0);
    let (mut scalars, mut draws) = (Vec::new(), Vec::new());
    for it in items {
        match it {
            Item::E(n) => {
                for _ in 0..n {
                    scalars.push(F128::from_limbs(fs6::codec::get_e(&body[at..])));
                    at += 16;
                }
            }
            Item::G(_) => {
                // the group's nonce (8 bytes), its draw
                at += 8;
                draws.push(F128::from_limbs(fs6::codec::chi(&trace[q].1)));
                q += 1;
            }
            Item::D(n) => {
                for _ in 0..n {
                    draws.push(F128::from_limbs(fs6::codec::chi(&trace[q].1)));
                    q += 1;
                }
            }
            _ => panic!("part {name}: scalars and groups only"),
        }
    }
    assert_eq!((at, q), (off + len, q0 + qn), "part {name}: its bytes and queries");
    (scalars, draws)
}

/// One copy's `P17` node-step blocks: the `2^22`-word scratch stack, typed witness `z`, and sponge chain.
struct CopyBlocks {
    stack: Vec<F64>,
    z: Vec<F64>,
    /// The copy's `2^12` sponge rows (`Y` is in `stack`).
    chain: r3sponge::SpongeChain,
}

/// Hoisted toggle (`LVM6_R23_STEP16`, default `1`): single-stack Step-16 leaf proof, exact `ensure_zeroed_z(2)`
/// pre-zeroing (eliminating the `32 MiB` wasted `jz` race/leak), and 2-stage uncontested `copy_blocks` coordination.
#[inline]
pub fn r23_step16_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_R23_STEP16").is_none_or(|v| v != "0"))
}

/// Stage 1 of [`copy_blocks`]: purely serial `write_stream` + `ACC_STREAM0` + `SpongeChain::run` + `pub_lanes`
/// (zero thread-pool dispatches, safe to overlap 2-way across Copy A and Copy B without pool contention).
fn copy_stage1_sponge(
    child: &Child,
    hdr_q: &[u8],
    mut stack: Vec<F64>,
    tamper_cell: bool,
) -> (Vec<F64>, r3sponge::SpongeChain, Vec<u64>) {
    assert_eq!(stack.len(), 1 << layout::STACK_LOG);
    let blocks = write_stream(&mut stack, child) / 136;
    assert_eq!(blocks, r3sponge::witness::TRACE_ROWS, "the child's trace stream has B = TRACE_ROWS blocks");
    if fs6::params::B_ACC8 {
        use fs6::params::{ACC_LANE0, ACC_LANES, ACC_STREAM0};
        const _: () = assert!(
            ACC_STREAM0 + ACC_LANE0 >= layout::MSG_LANES * r3sponge::witness::TRACE_ROWS
                && ACC_STREAM0 + ACC_LANE0 + ACC_LANES <= layout::b::STREAM_TAIL0
                && ACC_LANES == 2 * fs6::params::PB.phi_vars
        );
        let limbs: Vec<u64> = child.acc_out.pt.iter().flat_map(|e| e.to_limbs()).collect();
        assert_eq!(limbs.len(), ACC_LANES);
        for (j, &l) in limbs.iter().enumerate() {
            let at = layout::stream_idx(ACC_STREAM0 + ACC_LANE0 + j);
            assert_eq!(stack[at], F64::ZERO, "RF8: the accumulator cells are free stream words");
            stack[at] = F64(l);
        }
        if tamper_cell {
            eprintln!("prove_b: TAMPERED committed cell (acell)");
            stack[layout::stream_idx(ACC_STREAM0 + ACC_LANE0)].0 ^= 1;
        }
    }
    let rows = r3sponge::cont_rows();
    let chain = r3sponge::SpongeChain::run(&layout::SP17, &mut stack, &rows);
    let pubw = r3typed::pub_lanes(hdr_q);
    (stack, chain, pubw)
}

/// Stage 2 of [`copy_blocks`]: 8-core `par_solve` typed witness + `x_writes` sponge rerun (run sequentially per copy
/// so each copy gets the full uncontested 8-thread pool without `pool.dispatch` lock ping-pong or 10-thread stalls).
fn copy_stage2_typed(mut stack: Vec<F64>, mut chain: r3sponge::SpongeChain, pubw: &[u64]) -> CopyBlocks {
    let circ = r3typed::circuit();
    let rows = r3sponge::cont_rows();
    let link = r3typed::witness::sponge_link_kept(circ, &rows);
    let w = r3typed::witness::witness_linked(circ, &mut stack, pubw, link.as_deref())
        .unwrap_or_else(|e| panic!("shape B copy: typed witness: {e:?}"));
    if !w.x_writes.is_empty() {
        w.x_writes.iter().for_each(|&(i, v)| stack[i] = v);
        chain.rerun(&mut stack);
        #[cfg(debug_assertions)]
        for r in circ.regs_of(r3typed::circuit::Src::Ks) {
            for k in 0..r.len() {
                debug_assert_eq!(
                    stack[r.stack_idx(k)],
                    w.z[r.base + k],
                    "ks word {} after the sponge rows",
                    r.base + k
                );
            }
        }
    }
    CopyBlocks { stack, z: w.z, chain }
}

/// Build one copy's `P17` node-step witness of `child` with `Q`'s public words `hdr_q` (version-1 magic)
/// on a zeroed `2^22`-word scratch stack.
///
/// RF8 (Lean `accCell`, `accPtOf`): the child's accumulator point `acc_out.pt` is committed with the copy: its 86
/// limbs, in `Acc::to_hdr`'s order (`PUB` lanes 15 … 100 of the copy's header words), at stream words
/// `51,840 + 15 + j`. Those words are messages of the dummy sponge rows 3,050 … 3,055 (one-row chains: hashed
/// whatever they hold) and no entry of `Q` reads them. Only here, never in an ordinary node step. `tamper_cell`
/// (dev, `LVM6_B_TAMPER=acell`): the first limb is committed with one bit flipped.
fn copy_blocks(child: &Child, hdr_q: &[u8], stack: Vec<F64>, tamper_cell: bool) -> CopyBlocks {
    let (stack, chain, pubw) = copy_stage1_sponge(child, hdr_q, stack, tamper_cell);
    copy_stage2_typed(stack, chain, &pubw)
}

/// `zero-early`: a zeroed `P17` stack made while the leaf proof of `L_16` is signed (the pool is idle then).
static SPARE: std::sync::Mutex<Option<Vec<F64>>> = std::sync::Mutex::new(None);
static SPARE_A: std::sync::Mutex<Option<Vec<F64>>> = std::sync::Mutex::new(None);

/// `zero-early`: zero copy stacks (and pre-seed `ZEROED_Z` on the idle 8-core pool during Step-16 leaf `SIGN`).
pub fn prezero() {
    let s = open6::zeroed_f64_par(1 << layout::STACK_LOG);
    *SPARE.lock().unwrap() = Some(s);
    if r23_step16_enabled() {
        if !crate::prove6::has_kept_scratch() {
            let sa = open6::zeroed_f64_par(1 << layout::STACK_LOG);
            *SPARE_A.lock().unwrap() = Some(sa);
        }
        r3typed::witness::ensure_zeroed_z(2);
    }
}

/// A zeroed `P17` stack for a copy: the leaf proof's scratch, the spare, or a new one.
fn copy_stack(first: bool) -> Vec<F64> {
    let got = if first {
        crate::prove6::kept_scratch().or_else(|| SPARE_A.lock().unwrap().take())
    } else {
        SPARE.lock().unwrap().take()
    };
    got.unwrap_or_else(|| open6::zeroed_f64_par(1 << layout::STACK_LOG))
}

/// CONV-CROWN-24 Shape B's proof of step 16: child A (`prev`), child B (the `P17` leaf proof of `L_16`, signed),
/// and the shared `σ_leaf` for both copies.
pub fn prove_b(
    n: u64,
    h: &Digest,
    vk: &Digest,
    a: &Child,
    leaf: &Signed,
    c_leaf: &Digest,
    acc_b: &r3typed::Acc,
    sigma_leaf: &crate::prove6::SigmaLeaf,
) -> Proved {
    let sh = fs6::params::PB;
    assert_eq!(n, 1 << fs6::params::SHAPE.log_blocks);
    assert!(!fs6::params::B_HOTWIRE && !fs6::params::B_SWAP, "CONV-CROWN-24 Shape B has no Hotwire or SpongeTranspose");
    fs6::set_v6(true);
    let o = crate::oracle::get();
    let circ = r3typed::circuit();
    let mut times: Vec<(&'static str, f64)> = Vec::new();
    let t = Instant::now();
    // dev negative tests (`LVM6_B_TAMPER`): one message or committed cell changed, the transcript continued
    let tamper_is = |what: &str| std::env::var("LVM6_B_TAMPER").is_ok_and(|v| v == what);

    // HDR (version-3 `MAGIC_B`, 824 B) and each copy's version-1 public header words (`Lvm6PhBProg`).
    // RF8: the transcript's header has `accIn.pt` zero (86 zero words, not on the wire) and `accIn.y = y_A`; copy A's
    // public words in the prover's witness keep the point `a` (`hdr_qa`: its lanes 15 … 100 are committed cells)
    const _: () = assert!(fs6::params::B_ACC8, "shape B's prover is RF8's");
    let hdr_full = fs6::schedule::header_magic(&fs6::schedule::MAGIC_B, &fs6::params::SHAPE, 1, n, h, &a.c_prev, vk, Some(&a.acc_out.to_hdr()));
    let acc_zero: Vec<fs6::E> = std::iter::repeat_n([0u64; 2], a.acc_out.pt.len()).chain([a.acc_out.y.to_limbs()]).collect();
    let hdr = fs6::schedule::header_magic(&fs6::schedule::MAGIC_B, &fs6::params::SHAPE, 1, n, h, &a.c_prev, vk, Some(&acc_zero));
    let c = node_stmt(&a.c_prev, &leaf_stmt(h, n));
    let hdr_qa = fs6::schedule::hdr_pub(&hdr_full);
    let hdr_qb = fs6::schedule::header(&fs6::params::SHAPE, 1, n, h, c_leaf, vk, Some(&acc_b.to_hdr()));
    let child_b = Child { c_prev: *c_leaf, signed: leaf, sigma_leaf, acc_out: acc_b.clone() };

    let (sa, sb) = (copy_stack(true), copy_stack(false));
    let prev_par_solve = r3typed::witness::par_solve_enabled();
    r3typed::witness::set_par_solve(true);
    let (ca, cb, mut stack) = if r23_step16_enabled() {
        r3typed::witness::ensure_zeroed_z(2);
        let stack = open6::zeroed_f64_par(1 << b::STACK_LOG);
        let tamper_a = tamper_is("acell");
        if std::env::var_os("LVM6_B_SERIAL_COPIES").is_some_and(|v| v == "1") {
            let ((sa1, ca1, pa1), (sb1, cb1, pb1)) = std::thread::scope(|sc| {
                let ja = sc.spawn(|| copy_stage1_sponge(a, &hdr_qa, sa, tamper_a));
                let b1 = copy_stage1_sponge(&child_b, &hdr_qb, sb, false);
                let a1 = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                (a1, b1)
            });
            let ca = copy_stage2_typed(sa1, ca1, &pa1);
            let cb = copy_stage2_typed(sb1, cb1, &pb1);
            (ca, cb, stack)
        } else {
            // Overlap Copy A and Copy B end-to-end (`12.3 ms` vs `17.5 ms` serialized `copy_stage2_typed` on Zen 4),
            // while avoiding `#764`'s 3rd `jz` thread racy `ZEROED_Z` overwrite and single-core 32 MiB zeroing.
            let (ca, cb) = std::thread::scope(|sc| {
                let ja = sc.spawn(|| copy_blocks(a, &hdr_qa, sa, tamper_a));
                let cb = copy_blocks(&child_b, &hdr_qb, sb, false);
                let ca = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                (ca, cb)
            });
            (ca, cb, stack)
        }
    } else {
        std::thread::scope(|sc| {
            let jz = sc.spawn(|| {
                (0..2).for_each(|_| r3typed::witness::give_zeroed_z(r3typed::witness::zeroed_z()));
                vec![F64(0); 1 << b::STACK_LOG]
            });
            let ja = sc.spawn(|| copy_blocks(a, &hdr_qa, sa, tamper_is("acell")));
            let cb = copy_blocks(&child_b, &hdr_qb, sb, false);
            let ca = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            (ca, cb, jz.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
        })
    };
    r3typed::witness::set_par_solve(prev_par_solve);
    times.push(("witness.copies", t.elapsed().as_secs_f64()));

    let t = Instant::now();
    // E2 `place-direct`: the copies' `com` half-slots stay in their `P17` stacks, and `relocated_b::place_direct`
    // places their pages from there into this stack, which becomes the committed one (`LVM6_E_PLACE=0`, dev: the
    // `com` half-slots copied here and `relocated_b::place`, as before)
    let place_direct = std::env::var_os("LVM6_E_PLACE").is_none_or(|v| v != "0");
    // Contiguous parallel copies from both `P17_EVERY` stacks into Shape B's `placeB` (`Lvm6NodeBView.viewB`).
    {
        struct Dst(*mut F64);
        unsafe impl Sync for Dst {}
        impl Dst {
            #[inline(always)]
            fn ptr(&self) -> *mut F64 {
                self.0
            }
        }
        let p = layout::P17_EVERY_PLACE;
        let dst = Dst(stack.as_mut_ptr());
        let srcs = [&ca.stack, &cb.stack];
        let mut ops: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(2 * (b::COM_HALF_SLOTS + 1 + 25 + layout::MSG_LANES));
        for c in 0..2 {
            // `com`: interleaved half-slots `0..COM_HALF_SLOTS` (`comB c u = 2^21 + 2^16 * (2*(u/2^16) + c) + u%2^16`).
            for k in (0..b::COM_HALF_SLOTS).filter(|_| !place_direct) {
                let off = k << b::ROW_LOG;
                let dest = b::com_pos(c, off).expect("half-slot < COM_HALF_SLOTS is live in placeB");
                ops.push((c, p.stub_com + off, dest, 1 << b::ROW_LOG));
            }
            debug_assert!(
                srcs[c][p.stub_com + (b::COM_HALF_SLOTS << b::ROW_LOG)..p.stub_com + (1 << 20)]
                    .iter()
                    .all(|&v| v == F64::ZERO),
                "copy {c}: P17 com half-slots {}..16 must be zero",
                b::COM_HALF_SLOTS
            );
            // `STREAM` (`2^16` words: trace stream + `σ'` + `σ_leaf`) -> half-slot `30 + c`.
            ops.push((c, p.stream_base, b::stream_base(c), 1 << p.stream_log));
            // `Y`: 25 lanes × `2^12` words -> half `c` of `2^13`-row `Y` at sub-slots `200..224`.
            for l in 0..25 {
                let s0 = layout::y_idx(0, l);
                let d0 = b::SP.y_idx(c << layout::HALF_LOG, l);
                ops.push((c, s0, d0, layout::SP_ROWS));
            }
            // `X`: 17 lanes × `2^10` words -> half `c` of `2^11`-word `X` blocks `928..944`.
            for l in 0..layout::MSG_LANES {
                let s0 = layout::x_idx(0, l);
                let d0 = b::SP.x_idx(c << layout::XL, l);
                ops.push((c, s0, d0, 1 << layout::XL));
            }
        }
        parallel::for_each(ops.len(), |idx| {
            let (c, s0, d0, len) = ops[idx];
            // SAFETY: all target ranges in `stack` are disjoint (`reloc_opt` is injective) and in bounds.
            unsafe {
                std::ptr::copy_nonoverlapping(srcs[c].as_ptr().add(s0), dst.ptr().add(d0), len);
            }
        });
    }
    #[cfg(debug_assertions)]
    let y_before: Vec<F64> = (0..25)
        .flat_map(|l| (0..b::SP.rows()).map(move |x| (x, l)))
        .map(|(x, l)| stack[b::SP.y_idx(x, l)])
        .collect();
    // Combine the two `2^12`-row sponge chains into the `2^13`-row `D = 3, S = 8` batch and write `SP` (`0..200*2^13`).
    let mut chain = r3sponge::SpongeChain::joined(&b::SP, vec![ca.chain, cb.chain], &r3sponge::cont_rows_b());
    chain.rerun(&mut stack);
    let sp_w = chain.finish(&mut stack);
    #[cfg(debug_assertions)]
    {
        let y_after: Vec<F64> = (0..25)
            .flat_map(|l| (0..b::SP.rows()).map(move |x| (x, l)))
            .map(|(x, l)| stack[b::SP.y_idx(x, l)])
            .collect();
        debug_assert_eq!(y_before, y_after, "two-half κ_s = 13 sponge rows must match both copies' P17 Y outputs");
        debug_assert!(
            stack[b::LANES << b::ROW_LOG..1 << b::STACK_LOG].iter().all(|&w| w == F64::ZERO),
            "half-slots {}..64 of placeB must stay zero",
            b::LANES
        );
    }
    // Each omitted X prefix is the input state of a fresh sponge. Release
    // both copies' cells for placement only after checking that equality.
    for child in 0..2 {
        let i = child << layout::XL;
        for lane in 0..layout::MSG_LANES {
            let at = b::SP.x_idx(i, lane);
            let source = b::x_source(i, lane);
            assert_eq!(stack[at..at+b::X_FRESH], stack[source..source+b::X_FRESH]);
            stack[at..at+b::X_FRESH].fill(F64::ZERO);
        }
    }
    let (mut za, mut zb) = (ca.z, cb.z);
    let (sa, sb) = (ca.stack, cb.stack);
    times.push(("witness.b", t.elapsed().as_secs_f64()));

    // D2: `sp_block` is the logical sponge block (the committed stack read through `layout::b::dup_addr`)
    let t = Instant::now();
    let (stack, planes, sp_block) = if place_direct {
        crate::relocated_b::place_direct(stack, [sa, sb], layout::P17_EVERY_PLACE.stub_com)
    } else {
        primitives::release::give(sa);
        primitives::release::give(sb);
        crate::relocated_b::place(stack)
    };
    times.push(("place", t.elapsed().as_secs_f64()));
    // stage 3: the pages placed in the stream tails are stream words of the copies' views (dev control
    // `LVM6_B_CHECK` with `LVM6_B_TAMPER=nomirror`: without it the region claim must fail natively)
    if !(std::env::var_os("LVM6_B_CHECK").is_some() && std::env::var("LVM6_B_TAMPER").is_ok_and(|v| v == "nomirror")) {
        crate::relocated_b::mirror_stream_tails(circ, &stack, [&mut za, &mut zb]);
    }
    let _domain = verifier::subdomain::enter(true);
    // §6.1: 224-bit bipartite-parity Merkle tree on 60 occupied `2^16`-word lanes (`480 B` L0 row + `[0x00]` tag).
    let t = Instant::now();
    let c0 = open6::commit0_bipartite(o, &sh, &stack);
    times.push(("commit", t.elapsed().as_secs_f64()));
    let mut ps = ProverState::v6(fs6::Transcript::start(o, &hdr).forbid(sh.forbidden_lengths()));
    // RF8: `y_B` where `p_B` was (dev `LVM6_B_TAMPER=yB`: `y_B + 1`)
    let y_b_sent = if tamper_is("yB") {
        eprintln!("prove_b: TAMPERED message (yB)");
        acc_b.y + primitives::field::F128::ONE
    } else {
        acc_b.y
    };
    ps.add_scalar(y_b_sent);
    let mut claims: Vec<PClaim> = open6::commitment_b(ps.chain().unwrap(), &sh, &c0, &stack);

    // §6.3: unpacked `D = 3, S = 8` sponge (`κ_s = 13`, `b1-mid`, `b1-link`, `xy9`: ring, `c_tot`, link = 3 claims).
    let t = Instant::now();
    // dev negative test (as `LVM6_B_TAMPER_OOD`): `LVM6_B_TAMPER=vW` sends `v_W + 1` (the transcript stays
    // consistent, the bundle and region claims are false: `V`'s terminal check must reject; with `LVM6_B_CHECK` the
    // native claim check aborts here). RF7: `A`, `b0` and `wfin` likewise (`keccak_gkr::unpacked::Ride`)
    let tamper_vw = tamper_is("vW");
    let plane_values = |r: &[primitives::field::F128]| {
        let s = crate::relocated_b::plane_values(r, &planes);
        let v = crate::relocated_b::plane_correction(r, &s);
        (s, if tamper_vw { v + primitives::field::F128::ONE } else { v })
    };
    let check = std::env::var_os("LVM6_B_CHECK").is_some();
    let rows = b::SP.rows();
    let row_point = (0..b::SP.sp_log).map(|_| {
        ps.grind(1);
        ps.sample()
    }).collect::<Vec<_>>();
    let (point, weights, value, ride, ty) = std::thread::scope(|sc| {
        let (mut rider, typed) = r3typed::prove::ride_typed_b(sc, circ, &za, &zb, &a.acc_out, acc_b, &plane_values);
        let (point, weights, value, ride) = keccak_gkr::unpacked::prove_four_core(
            &mut ps, &sp_w.keccak, &row_point, &mut rider,
        );
        drop(rider);
        (point, weights, value, ride, typed.join().expect("typed four-checkpoint rider"))
    });
    let link = r3sponge::prove::four_link(&mut ps, &sp_w);
    let shape = sp_w.keccak.shape;
    drop(sp_w);
    let mut sp_block = sp_block;
    let y = r3sponge::prove::virtual_y(&b::SP, &sp_block);
    sp_block[100*rows..125*rows].copy_from_slice(&y);
    let slices = keccak_gkr::unpacked::all_slices(shape, &sp_block, &point[..13]);
    if check {
        assert_eq!(value, keccak_gkr::unpacked::four_endpoint_value(
            shape, &sp_block[..1 << shape.stack_log()], &point, &weights,
        ), "four-checkpoint physical endpoint");
    }
    primitives::release::give(sp_block);
    times.push(("6.3 sponge", t.elapsed().as_secs_f64()));

    let t = Instant::now();
    assert_eq!((&ride.x_star, ride.gamma, &ride.r_y[..], ride.w_fin),
        (&ty.r_x, ty.gamma, &ty.r_y[..ride.r_y.len()], ty.wire_fin));
    assert_eq!(ty.r_y.last(), ride.x_star.last());
    ps.add_scalar(ty.v_w);
    let region = crate::relocated_b::region_claim(circ, &ty.r_y, ty.claims[0].value, ty.v_w);
    primitives::release::give(za);
    primitives::release::give(zb);
    times.push(("6.4a typed", t.elapsed().as_secs_f64()));

    let t = Instant::now();
    let mut plane = crate::relocated_b::plane_bits(&ty.r_y, &ty.w_slices);
    if tamper_vw { plane.value = ty.v_w; }
    assert_eq!(plane.value, ty.v_w);
    let ends = r3core::frob::FourEndpoints {
        point: &point, forward: &weights.forward, backward: &weights.backward,
        slices: &slices, value,
    };
    let (bus, out_claim) = r3core::frob::four_bus(&mut ps, &ends, &plane);
    let [starts, planes] = bus.claims;
    claims.extend([starts, out_claim, planes, link]);
    let acc = &ride.acc;
    let (terms, leaf) = r3typed::prove::accref::leaf_claim(&acc.zs, acc.leaf, &acc.hosts, &acc.pt);
    let terms = terms.into_iter().map(|(c, w, coef)| (r3typed::prove::acc_cell(c, w), Vec::new(), coef)).collect();
    claims.push(PClaim::points("acc leaf", 0, b::STACK_LOG, leaf, terms));
    claims.push(region);
    assert_eq!(r3core::claim::claim_count(&claims), fs6::params::PB_CLAIMS);
    times.push(("6.4mb frob", t.elapsed().as_secs_f64()));

    if check {
        let bad = check_all(&claims, &stack);
        assert!(bad.is_empty(), "four-checkpoint stack claims failed: {bad:?}");
        assert_eq!(r3core::frob::psi_sum(&bus.t0), bus.c0);
        assert_eq!(r3core::frob::fold_value(bus.c0, &bus.rs, &bus.lams), bus.c_fin);
    } else {
        crate::mem::release_q();
    }

    // §6.5 & §6.6: 1-map ring switch (`17` draws) + CompactB 224-bit bipartite pruned multiproofs + L2 16-byte recovery.
    let t = Instant::now();
    let n_claims = r3core::claim::claim_count(&claims);
    let (ot, payload) = open6::open_compact(
        ps.chain().unwrap(),
        &sh,
        stack,
        c0,
        &claims,
        check,
        fs6::params::PB_COMPACT_PAYLOAD,
    );
    drop(_domain);
    times.push(("6.5 batch", ot.batch));
    for (i, s) in ot.levels.iter().enumerate() {
        times.push((["6.6 L0", "6.6 L1", "6.6 L2+tail"][i.min(2)], *s));
    }
    times.push(("open", t.elapsed().as_secs_f64()));

    let (body, trace) = ps.into_v6();
    if check {
        let (scalars, draws) = part_values(&sh, &body, &trace, "6.4mb");
        assert_eq!(scalars, bus.rs);
        assert_eq!(draws[0], bus.mu);
        assert_eq!(draws[1..], bus.lams);
        let (v, _) = part_values(&sh, &body, &trace, "6.4ty");
        assert_eq!(v, [ty.v_w]);
        let verified = r3typed::prove::check_typed_end_b(
            circ, &ride.x_star, ride.gamma, &ride.r_y, ride.w_fin, v[0],
            &r3typed::pub_lanes(&fs6::schedule::hdr_pub(&hdr)), &r3typed::pub_lanes(&hdr_qb), acc_b.y,
        ).expect("typed end from transcript");
        assert_eq!(verified.region_total + v[0], claims.last().unwrap().value);
    }
    let logical_front = [hdr, body].concat();
    assert_eq!(logical_front.len(), fs6::params::PB_COMPACT_FRONT, "shape B compact logical front");
    let short_front = fs6::params::pack_compact_front(&logical_front);
    let pi = [short_front, payload].concat();
    assert!(fs6::params::compact_len_ok(pi.len()), "shape B compact proof size {}", pi.len());
    assert_eq!(trace.len(), sh.qs, "shape B query count");
    Proved { pi, trace, c, h: *h, acc_out: Some(ty.acc_out), claims: n_claims, times }
}
