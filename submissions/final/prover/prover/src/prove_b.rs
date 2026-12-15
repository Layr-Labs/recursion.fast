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

/// One copy's `P17` node-step blocks: the `2^22`-word scratch stack, typed witness `z`, and sponge chain.
struct CopyBlocks {
    stack: Vec<F64>,
    z: Vec<F64>,
    /// The copy's `2^12` sponge rows (`Y` is in `stack`).
    chain: r3sponge::SpongeChain,
}

/// Build one copy's `P17` node-step witness of `child` with `Q`'s public words `hdr_q` (version-1 magic)
/// on a zeroed `2^22`-word scratch stack.
fn copy_blocks(child: &Child, hdr_q: &[u8], mut stack: Vec<F64>) -> CopyBlocks {
    let circ = r3typed::circuit();
    assert_eq!(stack.len(), 1 << layout::STACK_LOG);
    let blocks = trace_stream(&child.signed.tr).len() / 136;
    assert_eq!(blocks, r3sponge::witness::TRACE_ROWS, "the child's trace stream has B = TRACE_ROWS blocks");
    write_stream(&mut stack, child);
    let rows = r3sponge::cont_rows();
    // Only `Y` of each copy is kept here; `SP` is generated once over the combined two-half batch.
    let mut chain = r3sponge::SpongeChain::run(&layout::SP17, &mut stack, &rows);
    let pubw = r3typed::pub_lanes(hdr_q);
    let link = r3typed::witness::sponge_link_kept(circ, &rows);
    let w = r3typed::witness::witness_linked(circ, &mut stack, &pubw, link.as_deref())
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

    // HDR (version-3 `MAGIC_B`, 824 B) and each copy's version-1 public header words (`Lvm6PhBProg`).
    let hdr = fs6::schedule::header_magic(&fs6::schedule::MAGIC_B, &fs6::params::SHAPE, 1, n, h, &a.c_prev, vk, Some(&a.acc_out.to_hdr()));
    let c = node_stmt(&a.c_prev, &leaf_stmt(h, n));
    let hdr_qa = fs6::schedule::hdr_pub(&hdr);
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
        let ja = sc.spawn(|| copy_blocks(a, &hdr_qa, sa));
        let cb = copy_blocks(&child_b, &hdr_qb, sb);
        let ca = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ca, cb, jz.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
    });
    r3typed::witness::set_par_solve(prev_par_solve);
    times.push(("witness.copies", t.elapsed().as_secs_f64()));

    let t = Instant::now();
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
            for k in 0..b::COM_HALF_SLOTS {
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
    let (za, zb) = (ca.z, cb.z);
    primitives::release::give(ca.stack);
    primitives::release::give(cb.stack);
    times.push(("witness.b", t.elapsed().as_secs_f64()));

    let (stack, planes) = crate::relocated_b::place(stack);
    let _domain = verifier::subdomain::enter(true);
    // §6.1: 224-bit bipartite-parity Merkle tree on 60 occupied `2^16`-word lanes (`480 B` L0 row + `[0x00]` tag).
    let t = Instant::now();
    let c0 = open6::commit0_bipartite(o, &sh, &stack);
    times.push(("commit", t.elapsed().as_secs_f64()));
    let mut ps = ProverState::v6(fs6::Transcript::start(o, &hdr).forbid(sh.forbidden_lengths()));
    ps.add_scalars(&acc_b.pt);
    let mut claims: Vec<PClaim> = open6::commitment_b(ps.chain().unwrap(), &sh, &c0, &stack);

    // §6.3: unpacked `D = 3, S = 8` sponge (`κ_s = 13`, `b1-mid`, `b1-link`, `xy9`: ring, `c_tot`, link = 3 claims).
    let t = Instant::now();
    claims.extend(r3sponge::prove_sponge_on(&b::SP, &mut ps, &sp_w, &stack).claims);
    drop(sp_w);
    times.push(("6.3 sponge", t.elapsed().as_secs_f64()));

    // §6.4a: typed phases over `Q2 = Q ⊕ Q` (`no-fold`, `t_y := t_x`: 21 wiring rounds, no matrix values, no `κ`;
    // zero Hotwire, zero mini-bus, 1 region-sum claim).
    let t = Instant::now();
    let plane_values = |r: &[primitives::field::F128]| crate::relocated_b::plane_values(r, &planes);
    let ty = r3typed::prove::prove_typed_b(&mut ps, circ, &za, &zb, &a.acc_out, acc_b, None, &plane_values);
    let [region, ring] = crate::relocated_b::claims(circ, &ty.r_y, ty.claims[0].value, ty.w_slices);
    claims.insert(3, ring);
    claims.push(region);
    primitives::release::give(za);
    primitives::release::give(zb);
    times.push(("6.4a typed", t.elapsed().as_secs_f64()));
    assert_eq!(claims.len(), fs6::params::PB_CLAIMS, "CONV-CROWN-24 Shape B produces 7 stack claims");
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
        for c in &claims {
            let h = |e: primitives::field::F128| format!("{:016x}:{:016x}", e.c0, e.c1);
            match &c.weight {
                r3core::claim::Weight::Ring { point, slices, .. } => {
                    let sum = slices.iter().fold(primitives::field::F128::ZERO, |a, &x| a + x);
                    eprintln!("B-CLAIM {} | s0 {} ssum {} p0 {} pl {}", c.label, h(slices[0]), h(sum), h(point[0]), h(*point.last().unwrap()));
                }
                _ => eprintln!("B-CLAIM {} | v {}", c.label, h(c.value)),
            }
        }
        times.push(("check", t.elapsed().as_secs_f64()));
    }

    // §6.5 & §6.6: 1-map ring switch (`17` draws) + CompactB 224-bit bipartite pruned multiproofs + L2 16-byte recovery.
    let t = Instant::now();
    let n_claims = claims.len();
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
        let (off, len, q0) = r3typed::prove::typed_position_b();
        let answers: Vec<Digest> = trace[q0..q0 + r3typed::prove::TYB_DRAWS].iter().map(|(_, a)| *a).collect();
        let (pub_a, pub_b) = (r3typed::pub_lanes(&hdr_qa), r3typed::pub_lanes(&hdr_qb));
        let v = r3typed::prove::check_typed_b(circ, &body[off..off + len], &answers, &pub_a, &pub_b, &a.acc_out, &acc_b.pt)
            .unwrap_or_else(|e| panic!("shape B's typed phase fails natively: {e}"));
        assert_eq!((&v.r_x, &v.r_y, v.gamma, v.wire_fin), (&ty.r_x, &ty.r_y, ty.gamma, ty.wire_fin), "§6.4a: the transcript's point");
        assert_eq!(v.w_slices, ty.w_slices, "§6.4a: the plane slices");
        assert_eq!(v.y_b, acc_b.y, "§6.4a: y_B = Φ_Q(p_B)");
        assert_eq!(v.region_total, ty.claims[0].value, "§6.4a: fin·d⁻¹ + virt is the regions' total");
        let rv0 = v.region_total + crate::relocated_b::plane_correction(&v.r_y, &v.w_slices);
        assert_eq!(rv0, claims.last().unwrap().value, "§6.4a: the region stack claim's value");
        // controls: a wiring round's message with one bit flipped moves the derived total (same draws: the answers
        // are the trace's), and a wrong `accIn.y` is rejected
        let mut bad = body[off..off + len].to_vec();
        bad[len - 16 * 16 - 8 - 32] ^= 1;
        let vb = r3typed::prove::check_typed_b(circ, &bad, &answers, &pub_a, &pub_b, &a.acc_out, &acc_b.pt).expect("the control's walk");
        assert!(vb.r_y == v.r_y && vb.d == v.d && vb.region_total != v.region_total, "§6.4a control: a changed round message");
        let wrong = r3typed::Acc { pt: a.acc_out.pt.clone(), y: a.acc_out.y + primitives::field::F128::ONE };
        assert!(
            r3typed::prove::check_typed_b(circ, &body[off..off + len], &answers, &pub_a, &pub_b, &wrong, &acc_b.pt).is_err(),
            "§6.4a control: a wrong accIn.y"
        );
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
