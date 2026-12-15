//! CONV-CROWN-24 `placeB` support audit (`r3core::layout::b`, `Lvm6NodeBView.viewB`):
//! checks that every referenced committed word of `Q` (`com`, `STREAM`, `Y`, `X`) has a per-copy injective
//! Shape-B place below lane 58 (`58 << 16`), with `com` half-slots `13..15` unreferenced and all
//! `piecesW 16` regions contiguous and aligned (`Lvm6VTwBReg.regChkB`).
//!
//!   LVM6_AUDIT_QBIN=q.bin cargo test -p r3typed --features p17 --release --test pages_audit -- --nocapture
//!
//! Without `LVM6_AUDIT_QBIN` it validates `placeB`'s declared shared-block layout and exits cleanly.

use r3core::layout::b;

#[test]
fn pages_support_audit() {
    // Unconditional check: `com_pos` & `reloc_opt` injectivity and bounds across all live P17_EVERY words.
    let p = r3core::layout::P17_EVERY_PLACE;
    let mut blocks = std::collections::BTreeMap::new();
    for cp in 0..2 {
        for off in (0..b::COM_HALF_SLOTS << b::ROW_LOG).step_by(512) {
            let dest = b::com_pos(cp, off).expect("valid block");
            let blk = dest / 512;
            assert!((3600..3712).contains(&blk) || (3780..3840).contains(&blk) || (4096..7252).contains(&blk));
            let rank = b::FORWARD[off / 512] as usize;
            let shared = rank < 40 || (617..809).contains(&rank);
            let prior = blocks.insert(blk, (cp, off));
            assert_eq!(prior, if cp == 1 && shared { Some((0,off)) } else { None });
            assert_eq!(dest % 512, 0);
            for i in 0..512 {
                assert_eq!(b::reloc_opt(cp, p.stub_com + off+i), Some(dest+i));
            }
        }
        for k in b::COM_HALF_SLOTS..16 {
            assert_eq!(b::com_pos(cp, k << b::ROW_LOG), None);
        }
    }

    assert_eq!(blocks.len(), 3328 - 232);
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

    let mut cells = std::collections::HashMap::new();
    for cp in 0..2 {
        for r in c.regs.iter().filter(|r| r.src.committed()) {
            for i in (0..r.len()).filter(|&i| refd[r.base + i]) {
                let s = r.stack_idx(i);
                let d = b::reloc_opt(cp, s)
                    .unwrap_or_else(|| panic!("copy {cp}: referenced word {s} (region {:?} +{i}) has no Shape-B place", r.src));
                assert!(d < b::LANES << b::ROW_LOG, "copy {cp}: placed word {d} >= 58*2^16");
                if let Some(prev) = cells.insert(d, (cp,s)) {
                    assert_eq!(cp, 1);
                    assert_eq!(prev, (0,s));
                    let off = s.checked_sub(p.stub_com).unwrap();
                    assert_eq!(b::com_pos(0, off), Some(d));
                    assert_eq!(b::com_pos(1, off), Some(d));
                }
            }
        }
    }
    let regs = r3typed::prove::regions_b(c);
    assert!(!regs.is_empty());
    println!("pages audit (CONV-CROWN-24 placeB): {} referenced cells placed with declared sharing below lane 58, {} aligned pieces", cells.len(), regs.len());
}
