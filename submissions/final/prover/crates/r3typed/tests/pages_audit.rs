//! CONV-CROWN-24 `placeB` support audit (`r3core::layout::b`, `Lvm6NodeBView.viewB`):
//! checks that every referenced committed word of `Q` (`com`, `STREAM`, `Y`, `X`) has an injective
//! Shape-B place below lane 60 (`60 << 16`), with `com` half-slots `14..16` unreferenced and all
//! `piecesW 16` regions contiguous and aligned (`Lvm6VTwBReg.regChkB`).
//!
//!   LVM6_AUDIT_QBIN=q.bin cargo test -p r3typed --features p17 --release --test pages_audit -- --nocapture
//!
//! Without `LVM6_AUDIT_QBIN` it validates `placeB`'s closed-form bijection and exits cleanly.

use r3core::layout::b;

#[test]
fn pages_support_audit() {
    // Unconditional check: `com_pos` & `reloc_opt` injectivity and bounds across all live P17_EVERY words.
    let p = r3core::layout::P17_EVERY_PLACE;
    for cp in 0..2 {
        for k in 0..b::COM_HALF_SLOTS {
            let off = k << b::ROW_LOG;
            let dest = b::com_pos(cp, off).expect("half-slot < 13 is placed");
            assert!(dest >= b::RESULT_BASE && dest + (1 << b::ROW_LOG) <= b::LANES << b::ROW_LOG);
            assert_eq!(dest % (1 << b::ROW_LOG), 0);
            assert_eq!(b::reloc_opt(cp, p.stub_com + off), Some(dest));
            assert_eq!(b::reloc_opt(cp, p.stub_com + off + (1 << b::ROW_LOG) - 1), Some(dest + (1 << b::ROW_LOG) - 1));
        }
        for k in b::COM_HALF_SLOTS..16 {
            assert_eq!(b::com_pos(cp, k << b::ROW_LOG), None);
        }
    }

    let Ok(path) = std::env::var("LVM6_AUDIT_QBIN") else { return };
    let (_id, l) = r3typed::qbin::decode(&std::fs::read(path).unwrap()).unwrap();
    let c = &l.c;
    let n_y: usize = c.regs.iter().map(|r| r.base + r.len()).max().unwrap();
    let mut refd = vec![false; n_y + 1];
    let mut mark = |y: usize| {
        if y < refd.len() {
            refd[y] = true;
        }
    };
    c.ents.iter().for_each(|e| mark(e.y as usize));
    c.outs.iter().for_each(|&(_, y)| mark(y as usize));
    for a in &l.bits {
        mark(a.y as usize);
        a.dst.iter().flatten().for_each(|&d| mark(d as usize));
    }
    for o in &l.bout {
        mark(o.y as usize);
        mark(o.d as usize);
    }
    for s in &l.csum {
        mark(s.bw as usize);
        s.c.iter().chain(s.bd.iter()).for_each(|&x| mark(x as usize));
    }
    l.xsrc.iter().for_each(|&(_, _, y)| mark(y as usize));

    let mut cells = std::collections::HashSet::new();
    for cp in 0..2 {
        for r in c.regs.iter().filter(|r| r.src.committed()) {
            for i in (0..r.len()).filter(|&i| refd[r.base + i]) {
                let s = r.stack_idx(i);
                let d = b::reloc_opt(cp, s)
                    .unwrap_or_else(|| panic!("copy {cp}: referenced word {s} (region {:?} +{i}) has no Shape-B place", r.src));
                assert!(d < b::LANES << b::ROW_LOG, "copy {cp}: placed word {d} >= {}*2^16", b::LANES);
                // stage 3: the stream tails hold `com` pages; no word `Q` references may sit there
                assert!(!b::stream_tail(d), "copy {cp}: referenced word {s} (region {:?} +{i}) is on a stream tail", r.src);
                // D2: copy 1's `SP`/`Y` words on the duplicated rows are copy 0's cells (`layout::b::dup_addr`)
                assert!(cells.insert(d) || (cp == 1 && b::dup_cell(d + 4096)), "copy {cp}: duplicate Shape-B target cell {d}");
            }
        }
    }
    let regs = r3typed::prove::regions_b(c);
    assert!(!regs.is_empty());
    println!("pages audit (EV544-C5 placeB): {} referenced cells placed injectively below lane {}, {} aligned pieces", cells.len(), b::LANES, regs.len());
}
