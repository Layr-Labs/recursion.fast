//! H6 shape B, the pure-node final proof (`h6-work/SPEC-B.md`): step 16 proves `c_16 = nodeStmt(c_15, L_16)` from two
//! SNARK children, child A = step 15's P17 node proof (`prev.bin`), child B = a P17 leaf-mode proof of `L_16` made in
//! this step. The proof has no data tree: its stack (`2^23` words, `r3core::layout::b`) holds both children's node
//! blocks (`com`, `STREAM`, the sponge rows of two halves, `X`, the mini-bus counts), and `Q2 = Q ⊕ Q` checks both.
//!
//! Each copy's blocks are made exactly as a P17 node step makes them, on a P17-shaped scratch stack (the same code:
//! `write_stream`, the sponge rows at `κ_s = 13`, the typed witness with its `X` writes, the mini-bus witness), then
//! moved to shape B's words (`layout::b::reloc`). The sponge rows are then generated again at `κ_s = 14` over both
//! halves (the same rows, so `Y` is unchanged).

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

/// One copy's P17 node-step blocks: the scratch stack (P17 words) and the typed words `z`, and its mini-bus witness.
struct CopyBlocks {
    stack: Vec<F64>,
    z: Vec<F64>,
    mb: r3mb::MbWitness,
    /// The copy's sponge rows (`Y` is in `stack`).
    chain: r3sponge::SpongeChain,
}

/// A P17 node step's witness of `child` with `Q`'s public words `hdr_q` (P17's `HDR` with version 1's magic), up to
/// (not including) the commitment: `prove6`'s node-mode witness code, on a zeroed scratch stack.
fn copy_blocks(child: &Child, hdr_q: &[u8], mut stack: Vec<F64>) -> CopyBlocks {
    let circ = r3typed::circuit();
    assert_eq!(stack.len(), 1 << layout::STACK_LOG);
    let blocks = trace_stream(&child.signed.tr).len() / 136;
    assert_eq!(blocks, r3sponge::witness::TRACE_ROWS, "the child's trace stream has B = TRACE_ROWS blocks");
    write_stream(&mut stack, child);
    let rows = r3sponge::cont_rows();
    // sponge-once: only `Y` of the copies is kept (`moved_words`), so leanVM's `SP` witness is never generated here
    let mut chain = r3sponge::SpongeChain::run(&layout::SP17, &mut stack, &rows);
    let pubw = r3typed::pub_lanes(hdr_q);
    let link = r3typed::witness::sponge_link_kept(circ, &rows);
    let w = r3typed::witness::witness_linked(circ, &mut stack, &pubw, link.as_deref()).unwrap_or_else(|e| panic!("shape B copy: typed witness: {e:?}"));
    if !w.x_writes.is_empty() {
        w.x_writes.iter().for_each(|&(i, v)| stack[i] = v);
        chain.rerun(&mut stack);
        for r in circ.regs_of(r3typed::circuit::Src::Ks) {
            for k in 0..r.len() {
                assert_eq!(stack[r.stack_idx(k)], w.z[r.base + k], "ks word {} after the sponge rows", r.base + k);
            }
        }
    }
    let mb = r3mb::export::witness_in_use(crate::prove6::MB_SEED, &stack);
    mb.write(&mut stack);
    CopyBlocks { stack, z: w.z, mb, chain }
}

/// `zero-early`: a zeroed P17 stack made while the leaf proof of `L_16` is signed (the pool is idle then).
static SPARE: std::sync::Mutex<Option<Vec<F64>>> = std::sync::Mutex::new(None);

/// `zero-early`: zero a second copy stack now (the first is the leaf proof's `overlap` scratch, zero after its swap).
pub fn prezero() {
    let s = open6::zeroed_f64_par(1 << layout::STACK_LOG);
    *SPARE.lock().unwrap() = Some(s);
}

/// A zeroed P17 stack for a copy: the leaf proof's scratch, the spare, or a new one.
fn copy_stack(first: bool) -> Vec<F64> {
    let got = if first { crate::prove6::kept_scratch() } else { SPARE.lock().unwrap().take() };
    got.unwrap_or_else(|| open6::zeroed_f64_par(1 << layout::STACK_LOG))
}

/// The P17 words of a node step's blocks that shape B keeps (`T`/`com`, `STREAM`, `Y`, `X`, the counts), in order.
fn moved_words() -> Vec<usize> {
    let p = layout::P17_PLACE;
    let mut v: Vec<usize> = (p.stub_com..p.stub_com + (1 << 20)).collect();
    v.extend(layout::idx(p.slot_stream, 0)..layout::idx(p.slot_stream + 1, 0));
    for l in 0..25 {
        v.extend((0..layout::SP_ROWS).map(|x| layout::y_idx(x, l)));
    }
    v.extend(p.x_base..p.x_base + layout::X_WORDS);
    v.extend(p.mb_lo..p.mb_lo + 8192);
    v
}

/// Shape B's proof of the step (`n·32` data bytes `xs`, data root `h`): child A (`prev`), child B (the leaf proof of
/// `L_16`, signed), one `σ_leaf` for both copies.
pub fn prove_b(n: u64, h: &Digest, vk: &Digest, a: &Child, leaf: &Signed, c_leaf: &Digest, acc_b: &r3typed::Acc, sigma_leaf: &crate::prove6::SigmaLeaf) -> Proved {
    let sh = fs6::params::PB;
    assert_eq!(n, 1 << fs6::params::SHAPE.log_blocks);
    fs6::set_v6(true);
    let o = crate::oracle::get();
    let circ = r3typed::circuit();
    let mut times: Vec<(&'static str, f64)> = Vec::new();
    let t = Instant::now();

    // HDR (SPEC-B §1) and the copies' public words
    let hdr = fs6::schedule::header_magic(&fs6::schedule::MAGIC_B, &fs6::params::SHAPE, 1, n, h, &a.c_prev, vk, Some(&a.acc_out.to_hdr()));
    let c = node_stmt(&a.c_prev, &leaf_stmt(h, n));
    let hdr_qa = fs6::schedule::hdr_pub(&hdr);
    let hdr_qb = fs6::schedule::header(&fs6::params::SHAPE, 1, n, h, c_leaf, vk, Some(&acc_b.to_hdr()));
    let child_b = Child { c_prev: *c_leaf, signed: leaf, sigma_leaf, acc_out: acc_b.clone() };

    // the copies' blocks, moved to shape B's stack
    // `overlap`: the two copies are independent; A's on a second thread while this one makes B's
    // `zero-early`: the copies' stacks were zeroed before (the scratch) or while the leaf proof was signed
    let (sa, sb) = (copy_stack(true), copy_stack(false));
    // `par-solve`: the copies' typed witnesses by dependency level, each level's rows on the pool (idle otherwise)
    r3typed::witness::set_par_solve(true);
    // `zero-beside`: shape B's stack zeroed on a third thread meanwhile (the copies' threads are its only other users)
    let (ca, cb, mut stack) = std::thread::scope(|sc| {
        let jz = sc.spawn(|| {
            // `zeroed-z`: the copies' typed word tables first (each consumer takes one if ready)
            (0..2).for_each(|_| r3typed::witness::give_zeroed_z(r3typed::witness::zeroed_z()));
            vec![F64(0); 1 << b::STACK_LOG]
        });
        let ja = sc.spawn(|| copy_blocks(a, &hdr_qa, sa));
        let cb = copy_blocks(&child_b, &hdr_qb, sb);
        let ca = ja.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ca, cb, jz.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
    });
    r3typed::witness::set_par_solve(false);
    times.push(("witness.copies", t.elapsed().as_secs_f64()));
    let t = Instant::now();
    // Contiguous block copies from both P17 stacks into Shape B's stack (eliminates 1.53M Vec<usize> + scalar reloc).
    {
        struct Dst(*mut F64);
        unsafe impl Sync for Dst {}
        impl Dst { #[inline(always)] fn ptr(&self) -> *mut F64 { self.0 } }
        let p = layout::P17_PLACE;
        let dst = Dst(stack.as_mut_ptr());
        let srcs = [&ca.stack, &cb.stack];
        let mut ops: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(2 * b::RESULT_RUNS.len() + 96);
        for c in 0..2 {
            if fs6::params::B_SWAP {
                let mut offset = 0;
                for &(log, first, second) in &b::RESULT_RUNS {
                    let dest = if c == 0 { first } else { second };
                    if dest < b::DEAD_PAGE {
                        ops.push((c, p.stub_com + offset, dest << b::PAGE_LOG, 1 << log));
                    } else {
                        assert!(srcs[c][p.stub_com + offset..][..1 << log].iter().all(|&v| v == F64::ZERO),
                            "copy {c}: unplaced run at {offset} contains nonzero data");
                    }
                    offset += 1 << log;
                }
                assert_eq!(offset, 1 << 20);
            } else {
                ops.push((c, p.stub_com, b::com_base(c), 1 << 20));
            }
            if fs6::params::B_SWAP {
                let s0 = layout::idx(p.slot_stream, 0);
                assert!(srcs[c][s0 + TRACE_TAIL..s0 + (1 << 17)].iter().all(|&v| v == F64::ZERO), "the P17 stream is zero from the trace tail on");
                ops.push((c, s0, b::stream_base(c), TRACE_TAIL));
            } else {
                for k in 0..4 {
                    let off = k << 16;
                    if let Some(d) = b::stream_pos(c, off) {
                        ops.push((c, layout::idx(p.slot_stream, 0) + off, d, 1 << 16));
                    }
                }
            }
            for l in 0..25 {
                let s0 = layout::y_idx(0, l);
                let d0 = b::SP.y_idx(c << layout::HALF_LOG, l);
                ops.push((c, s0, d0, layout::SP_ROWS));
            }
            for l in 0..layout::MSG_LANES {
                let s0 = layout::x_idx(0, l);
                let d0 = b::SP.x_idx(c << layout::XL, l);
                ops.push((c, s0, d0, 1 << layout::XL));
            }
            // L7/C12: the Hotwire lookup commits pointers in the counts' place, not the counts
            if !fs6::params::B_HOTWIRE {
                ops.push((c, p.mb_lo, b::counts_base(c), 8192));
            }
        }
        parallel::for_each(ops.len(), |idx| {
            let (c, s0, d0, len) = ops[idx];
            // SAFETY: all target ranges in `stack` are disjoint (`reloc` is injective) and in bounds.
            unsafe {
                std::ptr::copy_nonoverlapping(srcs[c].as_ptr().add(s0), dst.ptr().add(d0), len);
            }
        });
    }
    #[cfg(debug_assertions)]
    let y_before: Vec<F64> = (0..25).flat_map(|l| (0..b::SP.rows()).map(move |x| (x, l))).map(|(x, l)| stack[b::SP.y_idx(x, l)]).collect();
    // sponge-once: the halves' rows are the copies' P17 rows; `rerun` checks each against the stack (permuting any
    // that differs), so this is `generate_on` without its permutations.
    let mut chain = r3sponge::SpongeChain::joined(&b::SP, vec![ca.chain, cb.chain], &r3sponge::cont_rows_b());
    chain.rerun(&mut stack);
    let sp_w = chain.finish(&mut stack);
    #[cfg(debug_assertions)]
    {
        let y_after: Vec<F64> = (0..25).flat_map(|l| (0..b::SP.rows()).map(move |x| (x, l))).map(|(x, l)| stack[b::SP.y_idx(x, l)]).collect();
        let tail_rows = TRACE_TAIL / layout::MSG_LANES..layout::SPLIT;
        let kept = |i: usize| !tail_rows.contains(&((i % b::SP.rows()) % layout::SP_ROWS));
        assert!(y_before.iter().zip(&y_after).enumerate().all(|(i, (x, y))| x == y || !kept(i)), "the κ_s = 14 rows outside the trace tails are the two halves' P17 rows");
    }
    let mb_w = r3mb::export::combine_b([ca.mb, cb.mb]);
    // L7/C12: the lookup's pointer column (in the counts' place)
    let hot_w = fs6::params::B_HOTWIRE.then(|| {
        let hw = r3mb::hot::HotWitness::of(&mb_w);
        hw.write(&mut stack);
        hw
    });
    let (mut za, mut zb) = (ca.z, cb.z);
    if fs6::params::B_SWAP {
        fill_swap(&mut stack, [&mut za, &mut zb]);
        assert!(stack[42 << 17..46 << 17].iter().all(|word| *word == F64::ZERO));
    }
    // Only the odd padding cells of C0/C1 and the unused STREAM tail change.
    // Keep both typed aliases of STREAM in sync with the committed words.
    for (c, z) in [&mut za, &mut zb].into_iter().enumerate().filter(|_| !fs6::params::B_SWAP) {
        const N: usize = 1 << 17;
        let sig = (1 << 20) + N;
        let (com, rest) = z.split_at_mut(sig);
        open6::fill_signature_lane(com, &mut rest[..N]);
        let sc = b::com_base(c);
        let ss = b::stream_base(c) + N;
        for off in [0, N] {
            stack[sc + off..sc + off + 1194].copy_from_slice(&com[off..off + 1194]);
        }
        stack[ss..ss + N].copy_from_slice(&rest[..N]);
        rest.copy_within(..2048, N);
    }
    primitives::release::give(ca.stack);
    primitives::release::give(cb.stack);
    times.push(("witness.b", t.elapsed().as_secs_f64()));

    // §6.1 (after p_B): truncated-digest Merkle tree for Compact Shape B
    let t = Instant::now();
    transpose_sponge(&mut stack);
    if fs6::params::B_SWAP {
        // C34: the ten fixed lanes hold the zero input's sponge states, block by block
        for (lane, _) in fs6::fixed::FIXED {
            let words = &stack[lane << 17..(lane + 1) << 17];
            assert!(
                words.chunks_exact(1024).enumerate().all(|(block, run)| {
                    let value = F64(fs6::fixed::coefficient(lane, block << 10).unwrap());
                    run.iter().all(|word| *word == value)
                }),
                "shape B's lane {lane} is not the fixed sponge lane"
            );
        }
    }
    let _domain = verifier::subdomain::enter(true);
    let c0 = open6::commit0_truncated(o, &sh, &stack);
    transpose_sponge(&mut stack);
    times.push(("commit", t.elapsed().as_secs_f64()));
    let mut ps = ProverState::v6(fs6::Transcript::start(o, &hdr).forbid(sh.forbidden_lengths()));
    ps.add_scalars(&acc_b.pt);
    let mut claims: Vec<PClaim> = open6::commitment_b(ps.chain().unwrap(), &sh, &c0, &stack);

    // §6.3, §6.4a, §6.4b
    let t = Instant::now();
    // `narrow` (fs6::params::B_NARROW): each of §6.3, §6.4a, §6.4b is one rewindable section
    let narrow = fs6::params::B_NARROW;
    let sp = |ps: &mut ProverState| r3sponge::prove_sponge_on(&b::SP, ps, &sp_w, &stack);
    claims.extend(if narrow { ps.narrowed(sp) } else { sp(&mut ps) }.claims);
    drop(sp_w);
    times.push(("6.3 sponge", t.elapsed().as_secs_f64()));
    let t = Instant::now();
    let index = |link: &[primitives::field::F128]| hot_w.as_ref().unwrap().index(link, &stack);
    let hot_index: Option<&dyn Fn(&[primitives::field::F128]) -> r3typed::prove::HotIndex> = hot_w.as_ref().map(|_| &index as _);
    let tyf = |ps: &mut ProverState| r3typed::prove::prove_typed_b(ps, circ, &za, &zb, &a.acc_out, &acc_b, hot_index);
    let ty = if narrow { ps.narrowed(tyf) } else { tyf(&mut ps) };
    claims.extend(ty.claims);
    // L7/C12: the lookup's read-sum and seed-value claims
    if let (Some(hw), Some(h)) = (&hot_w, &ty.hot) {
        let m = r3mb::hot::HOT_M_ONLY;
        claims.push(hw.lay.read_claim(&h.link[..m], h.link[m], h.s_com));
        claims.push(hw.lay.seed_claim(&h.r_j, h.m));
    }
    primitives::release::give(za);
    primitives::release::give(zb);
    times.push(("6.4a typed", t.elapsed().as_secs_f64()));
    let t = Instant::now();
    match (&hot_w, &ty.hot) {
        // L7/C12: the lookup's row side in the mini-bus's place
        (Some(hw), Some(h)) => {
            let m = r3mb::hot::HOT_M_ONLY;
            let rows = |ps: &mut ProverState| r3mb::hot::prove_rows(ps, hw, &h.link[..m], &h.r_j, h.access).claim;
            claims.push(if narrow { ps.narrowed(rows) } else { rows(&mut ps) });
        }
        _ => claims.extend(r3mb::prove_minibus(&mut ps, &mb_w, &stack).claims),
    }
    drop(mb_w);
    times.push(("6.4b mb", t.elapsed().as_secs_f64()));
    assert_eq!(claims.len(), fs6::params::PB_CLAIMS, "combined typed regions and Y lanes");
    // `drop-q` (mem.rs): `Q`'s tables are dead in step 16 from here on
    crate::mem::release_q();

    let check = std::env::var_os("LVM6_B_CHECK").is_some();
    if check {
        let t = Instant::now();
        let bad = check_all(&claims, &stack);
        assert!(bad.is_empty(), "shape B's stack claims fail natively: {bad:?}");
        times.push(("check", t.elapsed().as_secs_f64()));
    }

    // §6.5, §6.6 (CompactB pruned 29-byte truncated multiproofs + Step-16 adaptive PoW)
    let t = Instant::now();
    let n_claims = claims.len();
    transpose_sponge(&mut stack);
    let (ot, payload) = open6::open_compact(
        ps.chain().unwrap(),
        &sh,
        stack,
        c0,
        &claims,
        check,
        fs6::params::PB_COMPACT_PAYLOAD,
    );
    times.push(("6.5 batch", ot.batch));
    for (i, s) in ot.levels.iter().enumerate() {
        times.push((["6.6 L0", "6.6 L1", "6.6 L2+tail"][i.min(2)], *s));
    }
    times.push(("open", t.elapsed().as_secs_f64()));
    let (body, trace) = ps.into_v6();
    let logical_front = [hdr, body].concat();
    assert_eq!(logical_front.len(), fs6::params::PB_COMPACT_FRONT, "shape B compact logical front");
    let short_front = fs6::params::pack_compact_front(&logical_front);
    let pi = [short_front, payload].concat();
    // l49: one of the ten admissible sizes
    assert!(fs6::params::compact_len_ok(pi.len()), "shape B compact proof size {}", pi.len());
    assert_eq!(trace.len(), sh.qs, "shape B query count");
    Proved { pi, trace, c, h: *h, acc_out: Some(ty.acc_out), claims: n_claims, times }
}

fn transpose_sponge(stack: &mut [F64]) {
    if !fs6::params::B_SWAP {
        return;
    }
    // `Lvm6SpongeTranspose.transposeBits`: lanes 0..16 exchange address bits 10..14 with 17..21, lanes 16..24
    // bits 10..13 with 17..20, lanes 24..28 bits 11..13 with 17..19 (the lane index with a row-block index).
    transpose_band::<16, 8>(&mut stack[..16 << 17], 1 << 10);
    transpose_band::<8, 16>(&mut stack[16 << 17..24 << 17], 1 << 10);
    transpose_band::<4, 16>(&mut stack[24 << 17..28 << 17], 1 << 11);
}

// PR #303 (@minimalsm) parallelized independent off-diagonal swaps. Here a task
// owns a whole square at fixed high row bits, borrowed from disjoint lane slices.
// Keeping the low bits together gives each swap a contiguous 8 or 16 KiB range.
fn transpose_band<const LANES: usize, const TILES: usize>(band: &mut [F64], len: usize) {
    const HEIGHT: usize = 1 << 17;
    assert_eq!(band.len(), LANES * HEIGHT);
    assert_eq!(TILES * LANES * len, HEIGHT);
    let mut lanes = band.chunks_exact_mut(HEIGHT);
    let mut strips: [_; LANES] =
        std::array::from_fn(|_| lanes.next().unwrap().chunks_exact_mut(LANES * len));
    let mut tiles: [[&mut [F64]; LANES]; TILES] =
        std::array::from_fn(|_| strips.each_mut().map(|it| it.next().unwrap()));
    // for_each_mut would batch up to 64 items and serialize all of these tiles.
    parallel::chunks_mut(&mut tiles, 1, |_, task| {
        let tile = &mut task[0];
        for i in 1..LANES {
            let (before, rest) = tile.split_at_mut(i);
            for (j, other) in before.iter_mut().enumerate() {
                other[i * len..(i + 1) * len].swap_with_slice(&mut rest[0][j * len..(j + 1) * len]);
            }
        }
    });
}

#[test]
fn sponge_tiles_match_address_permutation() {
    for (lanes, low) in [(16usize, 10), (8, 10), (4, 11)] {
        let mut data: Vec<_> = (0..lanes << 17).map(|i| F64(i as u64)).collect();
        match lanes {
            16 => transpose_band::<16, 8>(&mut data, 1 << 10),
            8 => transpose_band::<8, 16>(&mut data, 1 << 10),
            4 => transpose_band::<4, 16>(&mut data, 1 << 11),
            _ => unreachable!(),
        }
        for (i, &word) in data.iter().enumerate() {
            let change = ((i >> 17) ^ (i >> low)) & (lanes - 1);
            let src = i ^ (change << 17) ^ (change << low);
            assert_eq!(word, F64(src as u64));
        }
    }
}

const TRACE_TAIL: usize = b::TRACE_TAIL_PAGE << b::PAGE_LOG;
const _: () = assert!(TRACE_TAIL == 69_632 && TRACE_TAIL >= layout::MSG_LANES * fs6::params::SHAPE.trace_rows + 54);

const _: () = assert!(TRACE_TAIL == layout::MSG_LANES * b::MSG_ROWS);

/// Each copy uses a reserved prefix in lane 39. No result cell aliases this prefix.
/// Write the shared cells only after the parallel copies. Mirror the resulting stack view
/// into both assignment regions, including the unused suffix of the flat stream.
fn fill_swap(stack: &mut [F64], z: [&mut Vec<F64>; 2]) {
    const H: usize = 1 << 16;
    const SIG: usize = (1 << 20) + 2 * H;
    const USED: usize = 2 * 597;
    for (c, z) in z.iter().enumerate() {
        let dest = b::SIG_LANE + c * H;
        stack[dest..dest + USED].copy_from_slice(&z[SIG + 2 * H..SIG + 2 * H + USED]);
    }
    for (c, z) in z.into_iter().enumerate() {
        let dest = b::SIG_LANE + c * H;
        let mut start = 0;
        for &(log, first, second) in &b::RESULT_RUNS {
            let page = if c == 0 { first } else { second };
            let end = start + (1 << log);
            let values = &z[start..end];
            if page < b::DEAD_PAGE {
                let address = page << b::PAGE_LOG;
                assert!(values == &stack[address..address + (1 << log)], "typed stack copy {c} at {start}");
            } else {
                assert!(values.iter().all(|&v| v == F64::ZERO), "nonzero unplaced assignment {c} at {start}");
            }
            start = end;
        }
        assert_eq!(start, 16 * H);
        z[SIG..SIG + H].copy_from_slice(&stack[dest..dest + H]);
        z[SIG + H..SIG + 2 * H].fill(F64::ZERO);
        z.copy_within(SIG..SIG + 2048, SIG + 2 * H);
        let flat = (1 << 20) + TRACE_TAIL;
        assert!(z[flat..SIG].iter().all(|&v| v == F64::ZERO));
    }
}
