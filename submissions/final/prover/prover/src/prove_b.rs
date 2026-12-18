//! EV544-C5-232221 Shape B, the pure-node final proof (`M = 22`, `sp_log = 13`, `60` half-slots, `zpB = 4`,
//! `fold = [6, 4, 4]`, `ht = [23, 22, 21]`, `R = [7, 10, 13]`, 224-bit bipartite-parity `BipartiteMerkle`,
//! `Subfield32` L0/L1/L2 domain, zero Hotwire, zero mini-bus, zero `SpongeTranspose`, `no-fold`):
//! step 16 proves `c_16 = nodeStmt(c_15, L_16)` from two `EV-KING-544` (`d1341e7`) `P17` SNARK children:
//! - child A = step 15's `P17` node proof (`prev.bin`, `VSc6` 284,936 B fallback format),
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
use crate::prove6::{Child, Proved, trace_stream, write_stream};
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

/// Build one copy's `P17` node-step witness of `child` with `Q`'s public words `hdr_q` (version-1 magic)
/// on a zeroed `2^22`-word scratch stack.
///
/// RF8 (Lean `accCell`, `accPtOf`): the child's accumulator point `acc_out.pt` is committed with the copy: its 86
/// limbs, in `Acc::to_hdr`'s order (`PUB` lanes 15 … 100 of the copy's header words), at stream words
/// `51,840 + 15 + j`. Those words are messages of the dummy sponge rows 3,050 … 3,055 (one-row chains: hashed
/// whatever they hold) and no entry of `Q` reads them. Only here, never in an ordinary node step. `tamper_cell`
/// (dev, `LVM6_B_TAMPER=acell`): the first limb is committed with one bit flipped.
fn copy_blocks(child: &Child, hdr_q: &[u8], mut stack: Vec<F64>, tamper_cell: bool) -> CopyBlocks {
    // v4c: the witness runs on the base `Q`; the inlined words are zeroed below
    let circ = r3typed::circuit::wcircuit();
    assert_eq!(stack.len(), 1 << layout::STACK_LOG);
    let blocks = trace_stream(&child.signed.tr).len() / 136;
    assert_eq!(blocks, r3sponge::witness::TRACE_ROWS, "the child's trace stream has B = TRACE_ROWS blocks");
    write_stream(&mut stack, child);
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
    // Only `Y` of each copy is kept here; `SP` is generated once over the combined two-half batch.
    let mut chain = r3sponge::SpongeChain::run(&layout::SP17, &mut stack, &rows);
    let pubw = r3typed::pub_lanes(hdr_q);
    let link = r3typed::witness::sponge_link_kept(circ, &rows);
    let mut w = r3typed::witness::witness_linked(circ, &mut stack, &pubw, link.as_deref())
        .unwrap_or_else(|e| panic!("shape B copy: typed witness: {e:?}"));
    r3typed::circuit::zero_inlined(&mut w.z, &mut stack, 0);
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

/// `zero-early`: a zeroed `P17` stack made while the leaf proof of `L_16` is signed (the pool is idle then).
static SPARE: std::sync::Mutex<Option<Vec<F64>>> = std::sync::Mutex::new(None);

/// `zero-early`: zero a second copy stack now (the first is the leaf proof's `overlap` scratch, zero after its swap).
pub fn prezero() {
    let s = open6::zeroed_f64_par(1 << layout::STACK_LOG);
    *SPARE.lock().unwrap() = Some(s);
}

/// A zeroed `P17` stack for a copy: the leaf proof's scratch, the spare, or a new one.
fn copy_stack(first: bool) -> Vec<F64> {
    let got = if first { crate::prove6::kept_scratch() } else { SPARE.lock().unwrap().take() };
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

    // Build both copies in parallel while zeroing Shape B's `2^22`-word stack on a third thread.
    let (sa, sb) = (copy_stack(true), copy_stack(false));
    let prev_par_solve = r3typed::witness::par_solve_enabled();
    r3typed::witness::set_par_solve(true);
    let (ca, cb, mut stack) = std::thread::scope(|sc| {
        let jz = sc.spawn(|| {
            (0..2).for_each(|_| r3typed::witness::give_zeroed_z(r3typed::witness::zeroed_z()));
            vec![F64(0); 1 << b::STACK_LOG]
        });
        let ja = sc.spawn(|| copy_blocks(a, &hdr_qa, sa, tamper_is("acell")));
        let cb = copy_blocks(&child_b, &hdr_qb, sb, false);
        let ca = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ca, cb, jz.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
    });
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
    let sp_shape = sp_w.keccak.shape;
    // D2: the sponge relation is of the logical stack; its three claims (ring, `c_tot`, link) are stated there
    // (`PClaim::on_dup`) and enter the opening's batch with their weights pushed onto the committed cells
    // RF7: §6.4a's zerocheck and wiring (over `Q2 = Q ⊕ Q`, `no-fold`, `t_y := t_x`) ride the sponge core's rounds:
    // the typed prover runs on its own thread and meets the core at every round it rides (`ride_typed_b`); the core
    // sends the combined round messages, `A, B, C` and `w_fin`
    let (sp_out, ty_ride) = if fs6::params::B_RIDE7 {
        std::thread::scope(|sc| {
            let (mut rider, typed) = r3typed::prove::ride_typed_b(sc, circ, &za, &zb, &a.acc_out, acc_b, &plane_values);
            let sp_out = r3sponge::prove_sponge_ride(&b::SP, &mut ps, &sp_w, &sp_block, &mut rider);
            drop(rider);
            let ty = typed.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            (sp_out, Some(ty))
        })
    } else {
        (r3sponge::prove_sponge_on(&b::SP, &mut ps, &sp_w, &sp_block), None)
    };
    if std::env::var_os("LVM6_B_CHECK").is_some() {
        // dev: the block the sponge phase proved on is the committed stack read through `dup_addr`, by definition
        assert!(sp_block == b::dup_stack(&stack, 1 << 21), "D2: the logical sponge block is q ∘ dup_addr");
    }
    primitives::release::give(sp_block);
    // dev (`check`): the point at which the sponge claims' weights are printed (`B-WEIGHT`; refv derives the same)
    let sp_z: Vec<primitives::field::F128> =
        (0..b::STACK_LOG).map(|i| sp_out.r[i % 13] * sp_out.rho[(7 * i + 3) % 13] + sp_out.lambda[i % 5]).collect();
    let sp_out_r = sp_out.r.clone();
    let sp_map = r3core::claim::RingMap::from_draws(&[&sp_out.r[..8], &sp_out.rho[..8]].concat());
    let sp_maps = [sp_map, sp_map];
    // RF6: the input end is a bit claim on the logical sponge block (no slices sent, no slice claim)
    let mut sp_bits = sp_out.input_bits.expect("RF6: the sponge core's input end");
    sp_bits.dup = true;
    claims.extend(sp_out.claims.into_iter().map(PClaim::on_dup));
    drop(sp_w);
    times.push(("6.3 sponge", t.elapsed().as_secs_f64()));

    // §6.4a: typed phases over `Q2 = Q ⊕ Q` (`no-fold`, `t_y := t_x`: 21 wiring rounds, no matrix values, no `κ`;
    // zero Hotwire, zero mini-bus, 1 region-sum claim).
    let t = Instant::now();
    let sp_ride = sp_out.ride.clone();
    let ty = match ty_ride {
        // RF7 (Lean `typedEndB`): the rounds rode the core's; §6.4a is `v_W`, after the link
        Some(ty) => {
            let ride = sp_ride.as_ref().expect("RF7: the core's ride");
            assert_eq!(
                (&ride.x_star, ride.gamma, &ride.r_y[..], ride.w_fin),
                (&ty.r_x, ty.gamma, &ty.r_y[..ride.r_y.len()], ty.wire_fin),
                "RF7: the typed prover's point and end value are the core's"
            );
            assert_eq!(ty.r_y.last(), ride.x_star.last(), "RF7: the wiring's copy coordinate is the zerocheck's");
            ps.add_scalar(ty.v_w);
            ty
        }
        None => r3typed::prove::prove_typed_b(&mut ps, circ, &za, &zb, &a.acc_out, acc_b, None, &plane_values),
    };
    let region = crate::relocated_b::region_claim(circ, &ty.r_y, ty.claims[0].value, ty.v_w);
    primitives::release::give(za);
    primitives::release::give(zb);
    times.push(("6.4a typed", t.elapsed().as_secs_f64()));

    // §6.4mb, RF6: the Frobenius bus. The sponge input claim (after its slot rounds) and the plane claim, each a
    // bundle of 64 conjugate stack functionals, merged by `μ` and halved six times: one stack claim (two parts)
    let t = Instant::now();
    let mut w_bits = crate::relocated_b::plane_bits(&ty.r_y, &ty.w_slices);
    if tamper_vw {
        w_bits.value = ty.v_w;
    }
    assert_eq!(w_bits.value, ty.v_w, "the plane claim's value is the scalar the typed phase sent");
    let fb = r3core::frob::bus(&mut ps, &sp_bits, &w_bits);
    let [fb_sp, fb_w] = fb.claims;
    claims.insert(2, fb_sp);
    claims.insert(3, fb_w);
    // RF8 (Lean `leafClaimB`): the product tree's leaf claim, a linear claim on the 172 committed accumulator cells
    // (between the sponge claims and the typed region claim, as `restB` lists them)
    {
        let acc = &sp_ride.as_ref().expect("RF8: the core's ride").acc;
        let (terms, value) = r3typed::prove::accref::leaf_claim(&acc.zs, acc.leaf, &acc.hosts, &acc.pt);
        let terms = terms.into_iter().map(|(c, w, coef)| (r3typed::prove::acc_cell(c, w), Vec::new(), coef)).collect();
        claims.push(PClaim::points("acc leaf", 0, b::STACK_LOG, value, terms));
    }
    claims.push(region);
    times.push(("6.4mb frob", t.elapsed().as_secs_f64()));
    assert_eq!(r3core::claim::claim_count(&claims), fs6::params::PB_CLAIMS, "shape B produces seven stack claims");
    let check = std::env::var_os("LVM6_B_CHECK").is_some();
    // `Q`'s tables are dead from here on in step 16 (the dev check reads `Q`'s entries once more at the end).
    if !check {
        crate::mem::release_q();
    }

    if check {
        let t = Instant::now();
        let bad = check_all(&claims, &stack);
        assert!(bad.is_empty(), "shape B's stack claims fail natively: {bad:?}");
        // dev: what each claim says, for a verifier's walk to compare with what it derives (`refv verify-front`
        // with `REFV_DUMP`): a ring claim's point ends and its slices (slice 0 is the verifier's), else the value
        {
            // D2: the relocated regions' weight at a typed test point and `sp_z` (a verifier's walk sums it word by
            // word through Lean's `vB` and the Lean move tables): `ks`, `sflat` and `sigma` from the region list, and
            // the whole region claim as `relocated_b::claims` builds it at that point
            use r3typed::circuit::Src;
            let h = |e: primitives::field::F128| format!("{:016x}:{:016x}", e.c0, e.c1);
            let ry: Vec<primitives::field::F128> =
                (0..22).map(|i| sp_out.rho[i % 13] * sp_out.lambda[i % 5] + sp_out.r[(5 * i + 1) % 13]).collect();
            let regs = r3typed::prove::regions_b(circ);
            let w = [Src::Ks, Src::Sflat, Src::Sigma]
                .into_iter()
                .fold(primitives::field::F128::ZERO, |a, s| a + r3typed::prove::region_weight_at_b(&regs, s, &ry, &sp_z));
            eprintln!("B-WEIGHT region ks+sflat+sigma | w {}", h(w));
            let [all, _] = crate::relocated_b::claims(circ, &ry, primitives::field::F128::ZERO, [primitives::field::F128::ZERO; 16]);
            eprintln!("B-WEIGHT region all | w {}", h(all.weight_at(&sp_z, &sp_maps)));
        }
        for c in claims.iter().filter(|c| !c.joined) {
            let h = |e: primitives::field::F128| format!("{:016x}:{:016x}", e.c0, e.c1);
            match &c.weight {
                r3core::claim::Weight::Ring { point, slices, .. } => {
                    let sum = slices.iter().fold(primitives::field::F128::ZERO, |a, &x| a + x);
                    eprintln!("B-CLAIM {} | s0 {} ssum {} p0 {} pl {}", c.label, h(slices[0]), h(sum), h(point[0]), h(*point.last().unwrap()));
                }
                _ => eprintln!("B-CLAIM {} | v {}", c.label, h(c.value)),
            }
            // Y1, D2: the sponge claims' weights on the committed stack at `sp_z` (a verifier's walk evaluates its
            // own text of them there)
            if c.label == "2 sponge c_tot" || c.label == "4 link zero" || c.label == "acc leaf" {
                eprintln!("B-WEIGHT {} | w {}", c.label, h(c.weight_at(&sp_z, &sp_maps)));
            }
        }
        // RF6: the Frobenius bundle. (1) Before its halvings, by definition on the committed stack: the 64 conjugate
        // functionals `⟨C_k, q⟩ = υ_k·Σ_n eq(φ^k(r_sp), n)·q(dup_addr n) + φ^k(μ)·ϑ_k·Σ_u eq(φ^k(r_W), u)·q(32·2^16 + u)`
        // are the values the prover folded, and `Σ_k ψ^k(⟨C_k, q⟩) = v_sp + μ·v_W`. (2) After them the claim
        // `⟨C_fin, q⟩ = c_fin` holds (`check_all` above, both parts). (3) Controls: a changed `R_i` moves `c_fin` and
        // not the weight; one committed word changed moves the bundle iff the bundle reads it.
        {
            use primitives::field::F128;
            use r3core::frob;
            let h = |e: F128| format!("{:016x}:{:016x}", e.c0, e.c1);
            let logical = b::dup_stack(&stack, 1 << 21);
            let plane = fs6::sub32_l0::PB_L0_PLANE_SLOT;
            let lane = &stack[plane << b::ROW_LOG..(plane + 1) << b::ROW_LOG];
            for k in 0..64 {
                // `noslot`: the slot bundle's conjugate is `Σ_o υ_k(o)·Σ_x eq(φ^k(a), x)·q*(x + 2^13·o)`
                let pk: Vec<F128> = sp_bits.a.iter().map(|&x| frob::phi_pow(x, k)).collect();
                let eq_k = primitives::multilinear::eq_table(&pk);
                let pw: Vec<F128> = w_bits.point.iter().map(|&x| frob::phi_pow(x, k)).collect();
                let by_def = fb.ups.iter().enumerate().fold(F128::ZERO, |acc, (o, u)| {
                    acc + u[k] * r3core::claim::dot_base(&eq_k, &logical[o << 13..(o + 1) << 13])
                }) + fb.the[k] * r3core::claim::dot_base(&primitives::multilinear::eq_table(&pw), lane);
                assert_eq!(by_def, fb.t0[k], "RF6: conjugate {k} of the bundle, by definition on the stack");
            }
            assert_eq!(frob::psi_sum(&fb.t0), fb.c0, "RF6: the bundle identity before the halvings");
            assert_eq!(fb.c0, sp_bits.value + fb.mu * ty.v_w, "RF6: the merged value is v_sp + μ·v_W");
            assert_eq!(frob::fold_value(fb.c0, &fb.rs, &fb.lams), fb.c_fin);
            for i in 0..frob::ROUNDS {
                let mut bad = fb.rs;
                bad[i] += F128::ONE;
                assert_ne!(frob::fold_value(fb.c0, &bad, &fb.lams), fb.c_fin, "RF6 control: a changed R_{} moves the final value", i + 1);
            }
            let w_fin = claims[2].weight_at(&sp_z, &sp_maps) + claims[3].weight_at(&sp_z, &sp_maps);
            eprintln!("B-FROB mu {} c0 {} cfin {}", h(fb.mu), h(fb.c0), h(fb.c_fin));
            eprintln!("B-WEIGHT 2 frob bundle | w {}", h(w_fin));
            let bundle = |st: &[F64]| claims[2].lhs(st) + claims[3].lhs(st) == claims[2].value;
            assert!(bundle(&stack));
            let mut st = stack.clone();
            let mut flipped = |at: usize| -> bool {
                st[at].0 ^= 1;
                let r = bundle(&st);
                st[at].0 ^= 1;
                r
            };
            let row = 3600usize;
            let got = [
                flipped(b::SP.sp_idx(100, 80)),
                flipped(b::SP.sp_idx(row, 80)),
                flipped(b::SP.sp_idx(row + 4096, 80)),
                flipped((plane << b::ROW_LOG) + 777),
                flipped((22 << b::ROW_LOG) + 777),
            ];
            assert_eq!(got, [false, false, true, false, true], "RF6 controls: the bundle per changed word");
            eprintln!("B-FROB-CONTROLS ok: 64 conjugates by definition, the identity, six R controls; a sponge cell, a twin cell and a plane word move the bundle, a duplicated cell and a result word do not");
        }
        // Y1 controls (dev): one stack word changed, the two sponge claims re-checked natively. `Y` of a virtual
        // row `k` is read as `S0(k + 1, l) + M(k + 1, l)`, so (a) `S0` of row `k + 1` and (b) its message word move
        // `c_tot` but not the link (the link of row `k + 1` holds by definition); (c) a stored `Y` cell whose
        // successor continues moves both; (d) the old `Y` cell of a virtual row carries no sponge weight at all
        {
            let (k, l) = ((1usize << 12) + 1234, 5usize);
            let holds = |st: &[F64]| -> [bool; 2] {
                ["2 sponge c_tot", "4 link zero"].map(|label| claims.iter().find(|c| c.label == label).expect("the claim").check(st))
            };
            let mut st = stack.clone();
            let mut flipped = |at: usize| -> [bool; 2] {
                st[at].0 ^= 1;
                let r = holds(&st);
                st[at].0 ^= 1;
                r
            };
            assert!(b::y_virtual(k) && !b::y_virtual((1 << 12) + 3010));
            let got = [
                flipped(b::SP.sp_idx(k + 1, l)),
                flipped(b::SP.m_idx(k >> 12, (k & 0xfff) + 1, l)),
                flipped(b::SP.y_idx((1 << 12) + 3010, l)),
                flipped(b::SP.y_idx(k, l)),
            ];
            assert_eq!(got, [[false, true], [false, true], [false, false], [true, true]], "Y1 controls (c_tot, link) per changed word");
            eprintln!("B-Y1-CONTROLS ok: S0 and M of a virtual row's successor move c_tot only; a stored Y cell moves both; a virtual row's Y cell neither");
        }
        // D2 controls (dev): one committed word changed, the three sponge claims (ring, `c_tot`, link) re-checked
        // natively on the logical stack. A twin cell (half 0, rows `3584 … 4095`) is read twice, as itself and as
        // the duplicated cell 4096 words up: (a) a middle state's twin moves the ring and `c_tot` (the link has no
        // weight on middle states); (b) an input state's twin moves the ring and the link (`in` of two tested rows;
        // `c_tot` reads `S0` only on the rows after a virtual one); (c) a stored `Y` twin moves `c_tot` only (`noslot`: the bundle reads sub-slots below 200, not `Y`)
        // (its block holds the rows of both copies' leaf signatures; the link shifts `Y` only into continuation rows,
        // of which row 3601 is none); (d) the duplicated cell itself carries no sponge weight: it holds a `com` page
        {
            let holds = |st: &[F64]| -> [bool; 3] {
                // RF6: the bundle (both parts) in the slice claim's place
                let bundle = claims[2].lhs(st) + claims[3].lhs(st) == claims[2].value;
                let [ctot, link] = ["2 sponge c_tot", "4 link zero"].map(|label| claims.iter().find(|c| c.label == label).expect("the claim").check(st));
                [bundle, ctot, link]
            };
            assert_eq!(holds(&stack), [true; 3]);
            let mut st = stack.clone();
            let mut flipped = |at: usize| -> [bool; 3] {
                st[at].0 ^= 1;
                let r = holds(&st);
                st[at].0 ^= 1;
                r
            };
            let row = 3600usize;
            assert!(b::dup_cell(b::SP.sp_idx(row + 4096, 80)) && !b::dup_cell(b::SP.sp_idx(row, 80)) && !b::y_virtual(row));
            let got = [
                flipped(b::SP.sp_idx(row, 80)),
                flipped(b::SP.sp_idx(row, 5)),
                flipped(b::SP.y_idx(row, 5)),
                flipped(b::SP.sp_idx(row + 4096, 80)),
            ];
            assert_eq!(
                got,
                [[false, false, true], [false, true, false], [true, false, true], [true, true, true]],
                "D2 controls (ring, c_tot, link) per changed word"
            );
            eprintln!("B-D2-CONTROLS ok: a twin cell moves the claims that read it (middle state: ring, c_tot; input state: ring, link; stored Y: ring, c_tot); a duplicated cell none");
        }
        // RF8 controls (dev): the committed accumulator cells are the two points' limbs; one such cell changed breaks
        // both the leaf and the region claim. A neighbouring stream word belongs to S_flat: it moves
        // only the region claim.
        {
            use primitives::field::F128;
            let limbs = |acc: &r3typed::Acc| -> Vec<u64> { acc.pt.iter().flat_map(|e| e.to_limbs()).collect() };
            for (cp, l) in [limbs(&a.acc_out), limbs(acc_b)].iter().enumerate() {
                for (w, &x) in l.iter().enumerate() {
                    assert_eq!(stack[r3typed::prove::acc_cell(cp, w)], F64(x), "RF8: copy {cp}'s committed accumulator limb {w}");
                    assert_eq!(F128::new(l[w & !1], 0) + F128::new(0, 1) * F128::new(l[w | 1], 0), F128::new(l[w & !1], l[w | 1]));
                }
            }
            let holds = |st: &[F64]| -> [bool; 2] {
                ["acc leaf", "relocated typed region"].map(|label| claims.iter().find(|c| c.label == label).expect("the claim").check(st))
            };
            assert_eq!(holds(&stack), [true; 2]);
            let mut st = stack.clone();
            let mut flipped = |at: usize| -> [bool; 2] {
                st[at].0 ^= 1;
                let r = holds(&st);
                st[at].0 ^= 1;
                r
            };
            let got = [
                flipped(r3typed::prove::acc_cell(0, 0)),
                flipped(r3typed::prove::acc_cell(0, 85)),
                flipped(r3typed::prove::acc_cell(1, 40)),
                flipped(r3typed::prove::acc_cell(0, 0) - 1),
                flipped(r3typed::prove::acc_cell(1, 85) + 3),
            ];
            assert_eq!(got, [[false; 2], [false; 2], [false; 2], [true, false], [true, false]], "RF8 controls (leaf, region) per changed cell");
            eprintln!("B-ACC-CONTROLS ok: the 172 committed cells are the points' limbs; a changed accumulator cell breaks the leaf claim and the region claim, a neighbouring stream word breaks the S_flat contribution only");
        }
        times.push(("check", t.elapsed().as_secs_f64()));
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
        // §6.4a as the verifier runs it, from the proof's bytes and the trace's answers (`Φ_Q` entry by entry): the
        // point, the slices and the region total it derives are the stack claims' (which `check_all` holds to the stack)
        let t = Instant::now();
        let (pub_a, pub_b) = (r3typed::pub_lanes(&hdr_qa), r3typed::pub_lanes(&hdr_qb));
        // RF7: §6.3's core as its verifier walks it (Lean `layer0Multi`, `layer1R`, `layer2R`, `spongeEndR`), from
        // the part's own scalars and draws: the riders' points, `A, B, C`, `w_fin`, the carries, and the value
        // `v_sp` of the input end's bit claim (the Frobenius bundle's sponge part)
        let ride_walk = fs6::params::B_RIDE7.then(|| {
            use primitives::field::F128;
            let (_, caller) = part_values(&sh, &body, &trace, "6.3caller");
            let (scalars, draws) = part_values(&sh, &body, &trace, "6.3core");
            // RF8: `y_A` is the header's last scalar, `y_B` the scalar after the header; `phi` is `Φ_Q ∘ π`, entry
            // by entry
            let y_a = F128::from_limbs(fs6::codec::get_e(&hdr[sh.hdr_len() - 16..]));
            let (yb_part, _) = part_values(&sh, &body, &trace, "pB");
            assert_eq!((yb_part.len(), yb_part[0], y_a), (1, acc_b.y, a.acc_out.y), "RF8: y_A in the header, y_B after it");
            assert!(hdr[120..sh.hdr_len() - 16].iter().all(|&x| x == 0), "RF8: the header's accIn.pt is zero");
            let phi = |r: &[F128]| circ.phi_q_direct(&r3typed::prove::accref::unperm(r));
            let walk_at = |scalars: &[F128], y_a: F128, y_b: F128| {
                keccak_gkr::unpacked::walk_core_ride(sp_shape, &caller[..13], &caller[13..], scalars, &draws, y_a, y_b, &phi)
                    .unwrap_or_else(|e| panic!("shape B's sponge core fails natively: {e}"))
            };
            let walk = |scalars: &[F128]| walk_at(scalars, y_a, yb_part[0]);
            let w = walk(&scalars);
            let ride = sp_ride.as_ref().expect("RF7: the core's ride");
            // RF8: the accumulator rider's outputs from the proof's bytes: `λ`, the 41 host weights, the point `r`,
            // the node values and point, `z*`, `ℓ` (and `K0`, `m0`); the leaf claim built from them is the stack
            // claim `check_all` held to the stack; `Φ_Q(a) = y_A` and `Φ_Q(b) = y_B` natively
            assert_eq!(w.acc, ride.acc, "§6.3 core: the accumulator rider's outputs from the proof's bytes");
            {
                let acc = &w.acc;
                let (terms, value) = r3typed::prove::accref::leaf_claim(&acc.zs, acc.leaf, &acc.hosts, &acc.pt);
                let leaf = claims.iter().find(|c| c.label == "acc leaf").expect("the leaf claim");
                assert_eq!(value, leaf.value, "RF8: the leaf claim's value from the proof's bytes");
                match &leaf.weight {
                    r3core::claim::Weight::Points { terms: have, .. } => {
                        let want: Vec<(usize, Vec<F128>, F128)> =
                            terms.into_iter().map(|(c, w, coef)| (r3typed::prove::acc_cell(c, w), Vec::new(), coef)).collect();
                        assert!(have.len() == 172 && *have == want, "RF8: the leaf claim's 172 terms from the proof's bytes");
                    }
                    _ => panic!("RF8: the leaf claim is a point-term claim"),
                }
                let phis = [circ.phi_q_direct(&a.acc_out.pt), circ.phi_q_direct(&acc_b.pt)];
                assert_eq!(phis, [y_a, yb_part[0]], "RF8: Φ_Q(a) = y_A and Φ_Q(b) = y_B natively");
            }
            assert_eq!(
                (&w.x_star, w.gamma, &w.r_y, w.abc, w.w_fin),
                (&ride.x_star, ride.gamma, &ride.r_y, ride.abc, ride.w_fin),
                "§6.3 core: the riders' points and values from the proof's bytes"
            );
            assert_eq!(caller[..13], sp_out_r[..], "§6.3 caller: the instance point");
            // `noslot-a1`: the input end is the head's claim (instance ‖ segment point, value, 1,600 weights)
            assert_eq!(
                (&w.point, w.v_sp, &w.w_sp),
                (&[&sp_bits.a[..], &sp_bits.rs[..]].concat(), sp_bits.value, &sp_bits.w),
                "§6.3 core: the input end's claim from the proof's bytes"
            );
            assert_eq!(w.c_tot, claims.iter().find(|c| c.label == "2 sponge c_tot").expect("the claim").value, "§6.3 core: c_tot");
            // controls: one changed scalar of each kind moves the bit claim's value (same draws: the trace's)
            let n = scalars.len();
            // RF8, the core's 222 scalars: `c_tot`; layer 0: 2·25 round scalars, `E(5)`; layer 1: 2·16 + 3·2 round
            // scalars, the eight nodes, 3·3 round scalars, `A, B, C`, layer A's end (2), 3·4 round scalars, `E(5)`,
            // layer B's end (2); layer 2: 2·16 + 3·5, layer C's end (2), 3·4, `E(5)`; the slot rounds: 3·2, layer
            // D's end (2), 2·6, `w_fin`
            assert_eq!(n, 234);
            let at_b0 = 1 + 2 * 25;
            let at_node = at_b0 + 5 + 2 * 16 + 2 * 2;
            let at_a = at_node + 8 + 2 * 3;
            let at_end_a = at_a + 3;
            let at_b2 = n - 2 - 2 - 1 - 2 * 6 - 2 - 2 * 2 - 32 - 3;
            let at_end_d = n - 2 - 2 - 1 - 2 * 6 - 2;
            assert_eq!(scalars[at_a], ride.abc[0], "§6.3 core: A's place among the scalars");
            assert_eq!(scalars[at_node..at_node + 8], ride.acc.nodes, "§6.3 core: the nodes' place among the scalars");
            for (what, at) in [
                ("w_fin", n - 2 - 2 - 1),
                ("a slot round", n - 2),
                ("layer 2's b₀", at_b2),
                ("A", at_a),
                ("a layer-0 round", 3),
                ("layer 0's b₀", at_b0),
                ("a node value", at_node + 5),
                ("tree layer A's end", at_end_a),
                ("tree layer D's end", at_end_d + 1),
            ] {
                let mut bad = scalars.clone();
                bad[at] += F128::ONE;
                let wb = walk(&bad);
                assert_ne!(wb.v_sp, w.v_sp, "§6.3 core control: a changed scalar ({what}) moves v_sp");
                // the leaf claim moves with layer D's end, and with nothing before the node point is drawn
                assert_eq!(wb.acc.leaf != w.acc.leaf, at == at_end_d + 1, "§6.3 core control: ℓ and a changed scalar ({what})");
            }
            // RF8 controls: a changed `y_A` or `y_B` moves `v_sp` (the accumulator rider's start claim)
            assert_ne!(walk_at(&scalars, y_a + F128::ONE, yb_part[0]).v_sp, w.v_sp, "§6.3 core control: a changed y_A moves v_sp");
            assert_ne!(walk_at(&scalars, y_a, yb_part[0] + F128::ONE).v_sp, w.v_sp, "§6.3 core control: a changed y_B moves v_sp");
            // a host weight in {0, 1} is rejected (the caller's first instance coordinate set to 1)
            {
                let mut bad = caller.clone();
                bad[0] = F128::ONE;
                assert!(
                    keccak_gkr::unpacked::walk_core_ride(sp_shape, &bad[..13], &bad[13..], &scalars, &draws, y_a, yb_part[0], &phi).is_err(),
                    "§6.3 core control: a host weight 1 is rejected"
                );
            }
            // what a verifier's walk derives of the riders, for it to compare (`refv verify-front` with `REFV_DUMP`)
            let h = |e: F128| format!("{:016x}:{:016x}", e.c0, e.c1);
            eprintln!(
                "B-RIDE out | x0 {} x20 {} gamma {} y0 {} y20 {} wfin {}",
                h(w.x_star[0]), h(w.x_star[20]), h(w.gamma), h(w.r_y[0]), h(w.r_y[20]), h(w.w_fin)
            );
            eprintln!("B-RIDE carry | k1 {} k2 {} vend {} vsp {}", h(w.carries[0]), h(w.carries[1]), h(w.v_end), h(w.v_sp));
            let n8 = &w.acc.nodes;
            eprintln!("B-ACC in | ya {} yb {} lam {} k0 {} m0 {}", h(y_a), h(yb_part[0]), h(w.acc.lam), h(w.acc.k0), h(w.acc.m0));
            eprintln!(
                "B-ACC end | r0 {} r42 {} phi {} na {} nb {} z0 {} z2 {}",
                h(w.acc.pt[0]), h(w.acc.pt[42]), h(w.phi), h(n8[0] * n8[2] * n8[4] * n8[6]), h(n8[1] * n8[3] * n8[5] * n8[7]), h(w.acc.node_z[0]), h(w.acc.node_z[2])
            );
            eprintln!("B-ACC tree | zs0 {} zs6 {} leaf {}", h(w.acc.zs[0]), h(w.acc.zs[6]), h(w.acc.leaf));
            eprintln!("B-RIDE-CONTROLS ok: the core's walk derives the riders' points, A, B, C, w_fin, the accumulator rider's λ, hosts, r, nodes, node point, z*, ℓ and v_sp from its bytes; w_fin, a slot round, b₀ of layers 0 and 2, A, a layer-0 round, a node value, two tree layer ends, y_A and y_B each move v_sp; a host weight 1 is rejected");
            w
        });
        let (v, len) = match &ride_walk {
            Some(w) => {
                let (ty_scalars, ty_draws) = part_values(&sh, &body, &trace, "6.4ty");
                assert_eq!((ty_scalars.len(), ty_draws.len()), (1, 0), "§6.4a is v_W");
                // RF8: `pub_a` is the transcript header's words (zero point; the callee zeroes the points' lanes of
                // both copies), `y_B` the sent scalar; no `Φ_Q` of a point here
                let pub_a = r3typed::pub_lanes(&fs6::schedule::hdr_pub(&hdr));
                let v = r3typed::prove::check_typed_end_b(circ, &w.x_star, w.gamma, &w.r_y, w.w_fin, ty_scalars[0], &pub_a, &pub_b, acc_b.y)
                    .unwrap_or_else(|e| panic!("shape B's typed end fails natively: {e}"));
                // controls: a changed `w_fin` and a changed `y_B` each move the derived total
                let one = primitives::field::F128::ONE;
                let vb = r3typed::prove::check_typed_end_b(circ, &w.x_star, w.gamma, &w.r_y, w.w_fin + one, ty_scalars[0], &pub_a, &pub_b, acc_b.y)
                    .expect("the control's walk");
                assert!(vb.r_y == v.r_y && vb.d == v.d && vb.region_total != v.region_total, "§6.4a control: a changed w_fin");
                let vb = r3typed::prove::check_typed_end_b(circ, &w.x_star, w.gamma, &w.r_y, w.w_fin, ty_scalars[0], &pub_a, &pub_b, acc_b.y + one)
                    .expect("the control's walk");
                assert!(vb.d == v.d && vb.region_total != v.region_total, "§6.4a control: a changed y_B");
                (v, 0)
            }
            None => {
                let (off, len, q0) = r3typed::prove::typed_position_b();
                let answers: Vec<Digest> = trace[q0..q0 + r3typed::prove::TYB_DRAWS].iter().map(|(_, a)| *a).collect();
                let v = r3typed::prove::check_typed_b(circ, &body[off..off + len], &answers, &pub_a, &pub_b, &a.acc_out, &acc_b.pt)
                    .unwrap_or_else(|e| panic!("shape B's typed phase fails natively: {e}"));
                (v, len)
            }
        };
        assert_eq!((&v.r_x, &v.r_y, v.gamma, v.wire_fin), (&ty.r_x, &ty.r_y, ty.gamma, ty.wire_fin), "§6.4a: the transcript's point");
        assert_eq!(v.w_sent, vec![ty.v_w], "§6.4a: the planes' scalar v_W");
        assert_eq!(v.y_b, acc_b.y, "§6.4a: y_B as sent");
        assert_eq!(v.region_total, ty.claims[0].value, "§6.4a: fin·d⁻¹ + virt is the regions' total");
        let rv0 = v.region_total + v.w_sent[0];
        assert_eq!(rv0, claims.last().unwrap().value, "§6.4a: the region stack claim's value");
        // RF6: the bus as the verifier reads it, from its own `BODY` bytes and its draws' answers: `G(1)` (`μ`), then
        // six `E(1), G(1)` (`R_i`, `λ_i`); the final value it folds from `v_sp + μ·v_W` is the bundle claim's
        {
            use primitives::field::F128;
            let (boff, blen, bq, bn) = fs6::schedule::part_position_b(&sh, "6.4mb");
            assert_eq!((blen, bn), (8 + 24 * r3core::frob::ROUNDS, 1 + r3core::frob::ROUNDS));
            let chal = |k: usize| F128::from_limbs(fs6::codec::chi(&trace[bq + k].1));
            let mu = chal(0);
            let rs: [F128; r3core::frob::ROUNDS] = std::array::from_fn(|i| F128::from_limbs(fs6::codec::get_e(&body[boff + 8 + 24 * i..])));
            let lams: [F128; r3core::frob::ROUNDS] = std::array::from_fn(|i| chal(1 + i));
            assert_eq!((mu, rs, lams), (fb.mu, fb.rs, fb.lams), "§6.4mb: the transcript's challenges and messages");
            let c_fin = r3core::frob::fold_value(sp_bits.value + mu * v.w_sent[0], &rs, &lams);
            assert_eq!(c_fin, claims[2].value, "§6.4mb: the bundle claim's value from the proof's bytes");
        }
        // controls: a wiring round's message with one bit flipped moves the derived total (same draws: the answers
        // are the trace's), and a wrong `accIn.y` is rejected (RF7: the controls above)
        if ride_walk.is_none() {
            let (off, _, q0) = r3typed::prove::typed_position_b();
            let answers: Vec<Digest> = trace[q0..q0 + r3typed::prove::TYB_DRAWS].iter().map(|(_, a)| *a).collect();
            let mut bad = body[off..off + len].to_vec();
            bad[len - 16 * r3typed::prove::TYB_PLANES - 8 - 32] ^= 1;
            let vb = r3typed::prove::check_typed_b(circ, &bad, &answers, &pub_a, &pub_b, &a.acc_out, &acc_b.pt).expect("the control's walk");
            assert!(vb.r_y == v.r_y && vb.d == v.d && vb.region_total != v.region_total, "§6.4a control: a changed round message");
            let wrong = r3typed::Acc { pt: a.acc_out.pt.clone(), y: a.acc_out.y + primitives::field::F128::ONE };
            assert!(
                r3typed::prove::check_typed_b(circ, &body[off..off + len], &answers, &pub_a, &pub_b, &wrong, &acc_b.pt).is_err(),
                "§6.4a control: a wrong accIn.y"
            );
        }
        times.push(("check.typed", t.elapsed().as_secs_f64()));
    }
    let logical_front = [hdr, body].concat();
    assert_eq!(logical_front.len(), fs6::params::PB_COMPACT_FRONT, "shape B compact logical front");
    let short_front = fs6::params::pack_compact_front(&logical_front);
    let pi = [short_front, payload].concat();
    assert!(fs6::params::compact_len_ok(pi.len()), "shape B compact proof size {}", pi.len());
    assert_eq!(trace.len(), sh.qs, "shape B query count");
    Proved { pi, trace, c, h: *h, acc_out: Some(ty.acc_out), claims: n_claims, times }
}
