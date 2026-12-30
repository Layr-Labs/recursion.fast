use primitives::field::{F128, F64};
use primitives::multilinear::eq_table;
use r3core::claim::PClaim;
use r3typed::circuit::{Circuit, Src, eq_bits};

const ROWS: usize = 1 << 16;
/// The plane half-slot (`fs6::sub32_l0::PB_L0_W_SLOT`): the sixteen bit planes as one `GF(2^32)` word a row.
const W_SLOT: usize = fs6::sub32_l0::PB_L0_W_SLOT;
/// Whether half-slot `h` holds nothing and is not sent (`fs6::sub32_l0::WIRE_ZERO_MASK`: the half-slots above the
/// plane lane and the dead checkpoint half-slots that take no pages).
const fn zero_slot(h: usize) -> bool {
    fs6::sub32_l0::WIRE_ZERO_MASK >> h & 1 == 1
}
/// The dead checkpoint half-slots (states 4 … 7 of the eight-state layout; no claim reads them).
const DEAD: std::ops::Range<usize> = 13..25;
const HALVES: [usize; 8] = [1, 2, 3, 4, 5, 10, 11, 12];
/// Each move gives a source word, target word and word count for one copy's result pages.
/// Lean's `Lvm6NodeBView.comMoves0/1` use units of 64 words. Each move is a maximal
/// aligned run and one piece of Lean's `splitComB`. Targets: the dead checkpoint half-slots that are not zero
/// (`DEAD`, `zero_slot`), the tails of half-slots 28 and 29, the virtual-`Y` cells, the duplicated rows, the fresh
/// `X` prefixes and the stream tails (`page_cell_free`); the zero half-slots stay empty.
/// An unmapped page contributes through the bit plane alone. Placement requires bit-valued words in a plane
/// half-slot and zeros elsewhere. Pages of one share class (`SHARE_CLASS`) may have one target (`place` asserts
/// that every later page equals what the first one wrote).
const MOVES: [&[(usize, usize, usize)]; 2] = [&[
    (9344,65088,64),
    (13376,65344,64),
    (15936,474688,64),
    (393216,835584,16384),
    (409600,1458176,16384),
    (425984,1490944,16384),
    (442368,1523712,16384),
    (458752,1556480,16384),
    (475136,1589248,16384),
    (491520,1622016,16384),
    (507904,1851392,16384),
    (524288,1884160,16384),
    (540672,1949696,16384),
    (557056,819200,16384),
    (573440,1843200,8192),
    (581632,1937408,4096),
    (585728,1935360,2048),
    (587776,474880,256),
    (588032,65152,128),
    (588160,482880,64),
    (752000,491072,64),
    (786432,1642496,2048),
    (788480,7680,512),
    (788992,474752,128),
    (789120,499264,64),
    (790784,507456,64),
    (791040,515648,64),
    (791552,482944,128),
    (791680,523840,64),
    (792064,532032,64),
    (794624,2019328,4096),
    (798720,15872,512),
    (799232,483072,256),
    (802816,24064,512),
    (803328,491264,256),
    (803584,491136,128),
    (804352,32256,512),
    (804864,540224,64),
    (805376,40448,512),
    (805888,2018304,1024),
    (806912,548416,64),
    (811008,48640,512),
    (811520,556608,64),
    (813056,1650688,2048),
    (816064,556864,64),
    (816128,2083840,1024),
    (817152,556992,64),
    (817280,499328,128),
    (817408,499456,256),
    (817664,56832,512),
    (819200,73216,512),
    (819712,81408,512),
    (820224,89600,512),
    (820736,507520,128),
    (823296,97792,512),
    (823808,507648,256),
    (824320,105984,512),
    (827392,1941504,8192),
    (835584,1474560,16384),
    (865344,564800,64),
    (866816,564928,64),
    (868096,565056,64),
    (869440,565184,64),
    (870720,572992,64),
    (872064,573120,64),
    (873408,573248,64),
    (874688,573376,64),
    (876032,581184,64),
    (877376,581312,64),
    (878656,581440,64),
    (880000,581568,64),
    (881280,589376,64),
    (882624,589504,64),
    (883968,589632,64),
    (885248,589760,64),
    (886592,597568,64),
    (887936,597696,64),
    (889216,597824,64),
    (890560,597952,64),
    (891840,605760,64),
    (893184,605888,64),
    (894528,606016,64),
],
&[
    (9344,606144,64),
    (13376,613952,64),
    (15936,614080,64),
    (393216,1540096,16384),
    (409600,1605632,16384),
    (425984,1867776,16384),
    (442368,1507328,16384),
    (458752,1441792,16384),
    (475136,1572864,16384),
    (491520,2084864,4096),
    (495616,2023424,4096),
    (499712,2088960,4096),
    (503808,1658880,2048),
    (505856,1667072,2048),
    (507904,1675264,2048),
    (509952,1683456,2048),
    (512000,1691648,2048),
    (514048,1699840,2048),
    (516096,1708032,2048),
    (518144,1716224,2048),
    (520192,1724416,2048),
    (522240,1732608,2048),
    (524288,1740800,2048),
    (526336,1748992,2048),
    (528384,1757184,2048),
    (530432,1765376,2048),
    (532480,1773568,2048),
    (534528,1781760,2048),
    (536576,1789952,2048),
    (538624,1798144,2048),
    (540672,1806336,2048),
    (542720,1814528,2048),
    (544768,1822720,2048),
    (546816,1830912,2048),
    (548864,1839104,2048),
    (550912,2027520,2048),
    (552960,2093056,2048),
    (555008,1646592,2048),
    (557056,1662976,2048),
    (559104,1679360,2048),
    (561152,1695744,2048),
    (563200,1712128,2048),
    (565248,1728512,2048),
    (567296,1744896,2048),
    (569344,1761280,2048),
    (571392,1777664,2048),
    (573440,1794048,2048),
    (575488,1810432,2048),
    (577536,1826816,2048),
    (579584,1654784,2048),
    (581632,1687552,2048),
    (583680,1720320,2048),
    (585728,1753088,2048),
    (587776,515840,256),
    (588032,515712,128),
    (588160,614208,64),
    (752000,614336,64),
    (786432,1785856,2048),
    (788480,114176,512),
    (788992,523904,128),
    (789120,622144,64),
    (790784,622272,64),
    (791040,622400,64),
    (791552,532096,128),
    (791680,622528,64),
    (792064,630336,64),
    (794624,1818624,2048),
    (796672,1671168,2048),
    (798720,122368,512),
    (799232,524032,256),
    (802816,130560,512),
    (803328,532224,256),
    (803584,540288,128),
    (804352,138752,512),
    (804864,630464,64),
    (805376,146944,512),
    (805888,155136,512),
    (806400,163328,512),
    (806912,630592,64),
    (811008,171520,512),
    (811520,630720,64),
    (813056,1736704,2048),
    (816064,638528,64),
    (816128,179712,512),
    (816640,187904,512),
    (817152,638656,64),
    (817280,548480,128),
    (817408,540416,256),
    (817664,196096,512),
    (819200,204288,512),
    (819712,212480,512),
    (820224,220672,512),
    (820736,556672,128),
    (823296,228864,512),
    (823808,548608,256),
    (824320,237056,512),
    (827392,1802240,2048),
    (829440,1638400,2048),
    (831488,1769472,2048),
    (833536,1703936,2048),
    (835584,1835008,2048),
    (837632,245248,512),
    (838144,253440,512),
    (838656,261632,512),
    (839168,269824,512),
    (839680,278016,512),
    (840192,286208,512),
    (840704,294400,512),
    (841216,302592,512),
    (841728,310784,512),
    (842240,318976,512),
    (842752,327168,512),
    (843264,335360,512),
    (843776,343552,512),
    (844288,351744,512),
    (844800,359936,512),
    (845312,368128,512),
    (845824,376320,512),
    (846336,384512,512),
    (846848,392704,512),
    (847360,400896,512),
    (847872,409088,512),
    (848384,417280,512),
    (848896,425472,512),
    (849408,433664,512),
    (849920,441856,512),
    (850432,450048,512),
    (850944,458240,512),
    (851456,466432,512),
    (865344,638784,64),
    (866816,638912,64),
    (868096,646720,64),
    (869440,646848,64),
    (870720,646976,64),
    (872064,647104,64),
    (873408,654912,64),
    (874688,655040,64),
    (876032,655168,64),
    (877376,655296,64),
    (878656,663104,64),
    (880000,663232,64),
    (881280,663360,64),
    (882624,663488,64),
    (883968,671296,64),
    (885248,671424,64),
    (886592,671552,64),
    (887936,671680,64),
    (889216,679488,64),
    (890560,679616,64),
    (891840,679744,64),
    (893184,679872,64),
    (894528,687680,64),
]];
const SHARE_CLASS: [&[(usize,usize,usize)];2]=[&[],&[]];
fn page_cell_free(a: usize) -> bool {
    use r3core::layout::b;
    if a >= 43 * ROWS || zero_slot(a / ROWS) || a / ROWS == W_SLOT {
        return false;
    }
    let (y0, y1) = (b::SP.y_idx(0, 0), b::SP.y_idx(0, 25));
    let (x0, x1) = (b::SP.x_idx(0, 0), b::SP.x_idx(0, r3core::layout::MSG_LANES));
    if a / 64 == LANE0_TOP / 64 {
        // the page of stack word 65,535 stays empty (see `LANE0_TOP`)
        false
    } else if (100 << 13..104 << 13).contains(&a) || ((x0..x1).contains(&a) && (a-x0) % (1 << r3core::layout::XL) < b::X_FRESH) || b::dup_cell(a) || b::stream_tail(a) {
        true
    } else if (y0..y1).contains(&a) {
        b::y_virtual((a - y0) & ((1 << 13) - 1))
    } else {
        (y1..x0).contains(&a) || (x1..b::stream_base(0)).contains(&a) || DEAD.contains(&(a / ROWS))
    }
}

/// Stack word 65,535, the last word of half-slot 0: the level-0 fold of the opening multiplies the even lane of a pair
/// by `X` (`pcs::whir_lanes::Folded::at`), so after its six rounds half-slot 0 carries `X^6` and this word alone
/// gives the top coefficient of the folded lane's high part, which the compact front does not send
/// (`fs6::diet`, `WireWord::Zero`). It must be zero. Before D2 it was the input state of an unused sponge row; it is
/// a duplicated cell now, and its page takes no `com` page (`page_cell_free`; `place` asserts the word).
const LANE0_TOP: usize = ROWS - 1;

/// The share class of copy `c`'s source page `p`, if it has one (`SHARE_CLASS`).
fn share_class(c: usize, p: usize) -> Option<usize> {
    SHARE_CLASS[c].iter().find(|&&(first, pages, _)| (first..first + pages).contains(&p)).map(|x| x.2)
}

/// The move table is a placement: aligned pieces on free cells, every source page moved at most once a copy, and
/// a target page taken once, or by source pages of one share class: a pair (class 0: the same source page of the
/// two copies) or the pages of one constant group (class `g > 0`).
fn moves_ok() -> bool {
    // per target page: its first taker `(copy, source page, class)`
    let mut used: Vec<Option<(usize, usize, Option<usize>)>> = vec![None; 42 * ROWS / 64];
    let mut ok = true;
    for (copy, m) in MOVES.iter().enumerate() {
        let mut moved = vec![false; 14 * ROWS / 64];
        for &(src, dst, len) in m.iter() {
            ok &= len.is_power_of_two() && len >= 64 && src % len == 0 && dst % len == 0 && dst + len <= 42 * ROWS && src + len <= 14 * ROWS;
            if !ok {
                return false;
            }
            for j in (0..len).step_by(64) {
                let (sp, dp) = ((src + j) / 64, (dst + j) / 64);
                ok &= page_cell_free(64 * dp) && page_cell_free(64 * dp + 63) && !std::mem::replace(&mut moved[sp], true);
                let cls = share_class(copy, sp);
                ok &= match used[dp] {
                    None => {
                        used[dp] = Some((copy, sp, cls));
                        true
                    }
                    Some((c0, p0, Some(0))) => cls == Some(0) && c0 != copy && p0 == sp,
                    Some((_, _, Some(g))) => cls == Some(g),
                    Some((_, _, None)) => false,
                };
            }
        }
    }
    ok
}

/// Populate the unrestricted halves, the zero halves (`zero_slot`) and one 16-plane subfield half (`W_SLOT`). Returns the
/// committed stack, the planes, and the logical sponge block: the first `2^21` words of the logical stack
/// `q ∘ dup_addr` (Lean `Lvm6.Dup.dupS`), which the sponge phase proves on.
pub fn place(mut logical: Vec<F64>) -> (Vec<F64>, Vec<u16>, Vec<F64>) {
    use r3core::layout::b;
    static OK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    assert!(*OK.get_or_init(moves_ok), "relocated_b: MOVES is not a placement on free cells");
    // dev controls (`LVM6_B_CHECK` with `LVM6_B_TAMPER`): one word of the stack changed before the placement, which
    // must then abort: `share` a word of copy 1's first pair-shared page, `const` a word of copy 0's second range of
    // a constant group, `zero` a word of copy 0's first unmapped wide page
    if std::env::var_os("LVM6_B_CHECK").is_some() {
        let com_word = |copy: usize, page: usize| (32 + 2 * (64 * page / ROWS) + copy) * ROWS + 64 * page % ROWS;
        match std::env::var("LVM6_B_TAMPER").as_deref() {
            Ok("share") => {
                let &(p, _, _) = SHARE_CLASS[1].iter().find(|x| x.2 == 0).expect("a pair-shared page");
                logical[com_word(1, p) + 5].0 ^= 1;
            }
            Ok("const") => {
                let &(p, _, _) = SHARE_CLASS[0].iter().filter(|x| x.2 != 0).last().expect("a constant group");
                logical[com_word(0, p) + 5].0 ^= 1;
            }
            Ok("zero") => {
                let mut mapped = vec![false; 14 * ROWS / 64];
                MOVES[0].iter().for_each(|&(src, _, len)| mapped[src / 64..(src + len) / 64].fill(true));
                // page 688 heads a run of the zero class when the tables unmap it; else the first unmapped wide page
                let p = std::iter::once(688).chain(0..mapped.len()).find(|&p| !mapped[p] && !HALVES.contains(&(64 * p / ROWS))).expect("an unmapped wide page");
                logical[com_word(0, p) + 5].0 ^= 1;
            }
            _ => {}
        }
    }
    let mut out = vec![F64::ZERO; logical.len()];
    out[..32*ROWS].copy_from_slice(&logical[..32*ROWS]);
    // Y1: `Y` is virtual on the rows `x mod 2^12 < Y_VIRT` of each half (the claims read `S0` and the message of
    // the next row there, Lean `Lvm6PhBSp.yOfB`): those cells do not carry `Y`; pages land on them below
    for l in 0..25 {
        for h in 0..2 {
            let at = b::SP.y_idx(h << 12, l);
            // the precondition of dropping these cells: the next row continues the trace hash, so its input state
            // is this row's output plus its message (150,400 words in all; an honest stack always passes)
            let next = b::SP.sp_idx((h << 12) + 1, l);
            assert!(
                (0..b::Y_VIRT).all(|k| {
                    let m = if l < r3core::layout::MSG_LANES { logical[b::SP.m_idx(h, k + 1, l)].0 } else { 0 };
                    logical[at + k].0 == logical[next + k].0 ^ m
                }),
                "Y of a virtual row is not the next row's input state plus message (half {h}, lane {l})"
            );
            out[at..at + b::Y_VIRT].fill(F64::ZERO);
        }
    }
    // D2: the sponge rows `7680 … 8191` (half 1, rows `3584 … 4095`: copy 1's check of `σ_leaf`, the same signature
    // as copy 0's) of every `SP` state and `Y` lane repeat half 0's; the claims and copy 1's view read them there
    // (`layout::b::dup_addr`), and the cells take pages below (115,200 words; an honest stack always passes)
    let dup_rows = (1 << 13) - b::DUP_ROW0;
    for k in 0..b::DUP_SLOTS {
        let at = (k << 13) + b::DUP_ROW0;
        assert!(
            logical[at..at + dup_rows] == logical[at - 4096..at - 4096 + dup_rows],
            "sponge sub-slot {k}: the rows of copy 1's leaf signature differ from copy 0's"
        );
        out[at..at + dup_rows].fill(F64::ZERO);
    }
    // stage 3: the stream tails take pages too; they hold nothing before (the trace's messages end below them)
    for t in 0..2 {
        let at = b::stream_base(t);
        assert!(
            logical[at + b::STREAM_TAIL0..at + b::STREAM_TAIL1].iter().all(|w| w.0 == 0),
            "stream {t}: words above the sponge's messages and below the signatures must be zero"
        );
    }
    let mut planes = vec![0u16; ROWS];
    // stage 3: target pages already written (a later page of the same share class must equal what is there)
    let mut written = vec![false; 42 * ROWS / 64];
    for copy in 0..2 {
        let mut stored = vec![false; 14*ROWS/64];
        for &(src, dst, len) in MOVES[copy] {
            stored[src/64..(src+len)/64].fill(true);
            for j in (0..len).step_by(64) {
                let y = src+j;
                let physical = (32+2*(y/ROWS)+copy)*ROWS + y%ROWS;
                if std::mem::replace(&mut written[(dst+j)/64], true) {
                    assert!(
                        out[dst+j..dst+j+64] == logical[physical..physical+64],
                        "com page {} of copy {copy} differs from the page already placed on its cells (a share class of the move table)", y/64
                    );
                } else {
                    out[dst+j..dst+j+64].copy_from_slice(&logical[physical..physical+64]);
                }
            }
        }
        for (page, &copied) in stored.iter().enumerate() {
            if copied {continue}
            let y = page*64;
            let half = y/ROWS;
            let row = y%ROWS;
            let at = (32+2*half+copy)*ROWS+row;
            let chunk = &logical[at..at+64];
            if let Some(i) = HALVES.iter().position(|&h| h==half) {
                let plane = 8*copy+i;
                for (j, v) in chunk.iter().enumerate() {
                    assert!(v.0<=1, "nonbit in plane {plane} at row {}",row+j);
                    planes[row+j] |= (v.0 as u16) << plane;
                }
            } else {
                assert!(chunk.iter().all(|v| v.0==0), "unmapped wide page {page} of copy {copy} is not zero");
            }
        }
    }
    assert_eq!(out[LANE0_TOP].0, 0, "stack word 65,535 must be zero (the front's zero word: the folded lane's top coefficient)");
    // the zero half-slots are zero (not sent: `fs6::sub32_l0::WIRE_ZERO_MASK`)
    for h in (0..43).filter(|&h| zero_slot(h)) {
        assert!(out[h*ROWS..(h+1)*ROWS].iter().all(|w| w.0 == 0), "half-slot {h} must stay zero");
    }
    for (row,&v) in planes.iter().enumerate() {
        out[W_SLOT*ROWS+row]=F64(fs6::sub32_l0::expand32(v.into()));
    }
    // The logical sponge block `out[dup_addr(a)]`, `a < 2^21`, in the old stack's buffer: half-slots 0..24 (`SP`) and
    // 30, 31 (the streams) are as they were (a duplicated `SP` cell equals its twin, checked above); half-slots 25..29
    // are `out`'s (pages on the virtual `Y` rows and in the tails, `X`), with `Y`'s duplicated rows from their twins
    // (stage 3: and the streams with the pages in their tails)
    logical.truncate(32 * ROWS);
    logical[25 * ROWS..32 * ROWS].copy_from_slice(&out[25 * ROWS..32 * ROWS]);
    for k in 200..b::DUP_SLOTS {
        let at = (k << 13) + b::DUP_ROW0;
        logical.copy_within(at - 4096..at - 4096 + dup_rows, at);
    }
    (out, planes, logical)
}

/// E2 `place-direct`: [`MOVES`] as page writes, made once (input-independent). `writes`: the first taker of each
/// target page `(copy, com word, target word, words)`, consecutive pages merged into pieces of at most 4096 words;
/// `same`: a later page of a share class on a taken target `(copy, com page, first copy, first com page)`, in
/// [`place`]'s order (copy 0's moves, then copy 1's); `stored[copy][page]`: the page is moved.
struct PagePlan {
    writes: Vec<(usize, usize, usize, usize)>,
    same: Vec<(usize, usize, usize, usize)>,
    stored: [Vec<bool>; 2],
}

fn page_plan() -> &'static PagePlan {
    static PLAN: std::sync::OnceLock<PagePlan> = std::sync::OnceLock::new();
    PLAN.get_or_init(|| {
        let mut first: Vec<Option<(usize, usize)>> = vec![None; 42 * ROWS / 64];
        let (mut writes, mut same) = (Vec::<(usize, usize, usize, usize)>::new(), Vec::new());
        let mut stored = [vec![false; 14 * ROWS / 64], vec![false; 14 * ROWS / 64]];
        for copy in 0..2 {
            for &(src, dst, len) in MOVES[copy] {
                stored[copy][src / 64..(src + len) / 64].fill(true);
                for j in (0..len).step_by(64) {
                    let (sp, dp) = ((src + j) / 64, (dst + j) / 64);
                    if let Some((c0, p0)) = first[dp] {
                        same.push((copy, sp, c0, p0));
                        continue;
                    }
                    first[dp] = Some((copy, sp));
                    match writes.last_mut() {
                        Some((c, s, d, l)) if *c == copy && *s + *l == 64 * sp && *d + *l == 64 * dp && *l < 4096 => *l += 64,
                        _ => writes.push((copy, 64 * sp, 64 * dp, 64)),
                    }
                }
            }
        }
        PagePlan { writes, same, stored }
    })
}

/// E2 `place-direct`: a pointer the pool's tasks write through, each to its own disjoint range.
struct Shared<T>(*mut T);
unsafe impl<T> Sync for Shared<T> {}
impl<T> Shared<T> {
    #[inline(always)]
    fn at(&self, i: usize) -> *mut T {
        // SAFETY (callers): `i` is inside the buffer the pointer was taken from
        unsafe { self.0.add(i) }
    }
}

/// [`moves_ok`], once (as `place`'s own).
static MOVES_OK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

/// E2 `place-direct`: [`place`] with the copies' `com` half-slots read where they are, in the two copies' `P17`
/// stacks (`copies[c][stub_com + y]`, `y < 14 · 2^16`: the word `place` reads at `logical[comB c y]`, Lean
/// `Lvm6NodeBView.comB`), never copied into the logical stack. `stack` is the logical stack without them (its
/// half-slots `32 .. 64` zero) and becomes the committed stack in place: no second `2^22`-word stack is zeroed and no
/// `2^21` words are copied on one thread. Everything runs on the pool, and every check of [`place`] is kept with its
/// message (the Y1 and D2 preconditions, the stream tails, the share classes, the plane bits, the unmapped pages, word
/// 65,535 and the zero half-slots). The copies' stacks are released once their pages are placed, before the logical
/// sponge block is made. Returns what [`place`] returns for the logical stack with the `com` half-slots: the
/// committed stack, the planes and the logical sponge block (the committed stack's first `2^21` words read through
/// `dup_addr`, Lean `Lvm6.Dup.dupS`).
pub fn place_direct(mut stack: Vec<F64>, copies: [Vec<F64>; 2], stub_com: usize) -> (Vec<F64>, Vec<u16>, Vec<F64>) {
    use r3core::layout::b;
    assert!(*MOVES_OK.get_or_init(moves_ok), "relocated_b: MOVES is not a placement on free cells");
    assert_eq!(stack.len(), 64 * ROWS);
    let [mut s0, mut s1] = copies;
    assert!(s0.len() >= stub_com + 14 * ROWS && s1.len() >= stub_com + 14 * ROWS);
    // dev controls (`LVM6_B_CHECK` with `LVM6_B_TAMPER`), as in [`place`]: the same `com` word changed, here in its
    // copy's stack (copy `c`'s page `p` is `copies[c][stub_com + 64 p ..]`)
    if std::env::var_os("LVM6_B_CHECK").is_some() {
        match std::env::var("LVM6_B_TAMPER").as_deref() {
            Ok("share") => {
                let &(p, _, _) = SHARE_CLASS[1].iter().find(|x| x.2 == 0).expect("a pair-shared page");
                s1[stub_com + 64 * p + 5].0 ^= 1;
            }
            Ok("const") => {
                let &(p, _, _) = SHARE_CLASS[0].iter().filter(|x| x.2 != 0).last().expect("a constant group");
                s0[stub_com + 64 * p + 5].0 ^= 1;
            }
            Ok("zero") => {
                let mut mapped = vec![false; 14 * ROWS / 64];
                MOVES[0].iter().for_each(|&(src, _, len)| mapped[src / 64..(src + len) / 64].fill(true));
                let p = std::iter::once(688).chain(0..mapped.len()).find(|&p| !mapped[p] && !HALVES.contains(&(64 * p / ROWS))).expect("an unmapped wide page");
                s0[stub_com + 64 * p + 5].0 ^= 1;
            }
            _ => {}
        }
    }
    let plan = page_plan();
    let dup_rows = (1 << 13) - b::DUP_ROW0;
    const PIECE: usize = 1 << 16;
    // phase 1 (reads the logical stack): the Y1, D2 and stream-tail preconditions of [`place`]
    {
        let logical = &stack[..];
        parallel::for_each(50 + b::DUP_SLOTS + 2, |i| {
            if i < 50 {
                let (l, h) = (i / 2, i % 2);
                let at = b::SP.y_idx(h << 12, l);
                let next = b::SP.sp_idx((h << 12) + 1, l);
                assert!(
                    (0..b::Y_VIRT).all(|k| {
                        let m = if l < r3core::layout::MSG_LANES { logical[b::SP.m_idx(h, k + 1, l)].0 } else { 0 };
                        logical[at + k].0 == logical[next + k].0 ^ m
                    }),
                    "Y of a virtual row is not the next row's input state plus message (half {h}, lane {l})"
                );
            } else if i < 50 + b::DUP_SLOTS {
                let k = i - 50;
                let at = (k << 13) + b::DUP_ROW0;
                assert!(
                    logical[at..at + dup_rows] == logical[at - 4096..at - 4096 + dup_rows],
                    "sponge sub-slot {k}: the rows of copy 1's leaf signature differ from copy 0's"
                );
            } else {
                let t = i - 50 - b::DUP_SLOTS;
                let at = b::stream_base(t);
                assert!(
                    logical[at + b::STREAM_TAIL0..at + b::STREAM_TAIL1].iter().all(|w| w.0 == 0),
                    "stream {t}: words above the sponge's messages and below the signatures must be zero"
                );
            }
        });
    }
    // phase 2: the virtual `Y` rows and the duplicated rows zeroed (as [`place`] zeroes them in its copy); pages land
    // on some of them below
    {
        let out = Shared(stack.as_mut_ptr());
        parallel::for_each(50 + b::DUP_SLOTS, |i| {
            let (at, len) = if i < 50 { (b::SP.y_idx((i % 2) << 12, i / 2), b::Y_VIRT) } else { (((i - 50) << 13) + b::DUP_ROW0, dup_rows) };
            // SAFETY: the virtual rows of one `Y` lane half, or the duplicated rows of one sub-slot: disjoint ranges
            unsafe { std::ptr::write_bytes(out.at(at), 0, len) };
        });
    }
    // phase 3: the moves' first takers write their pages; a later page of a share class must equal the first one;
    // the pages no move takes are checked (zero) or packed into the planes (bits), 4096 rows a task
    let mut planes = vec![0u16; ROWS];
    {
        let srcs: [&[F64]; 2] = [&s0, &s1];
        let com = |copy: usize, page: usize| &srcs[copy][stub_com + 64 * page..stub_com + 64 * page + 64];
        let out = Shared(stack.as_mut_ptr());
        let pl = Shared(planes.as_mut_ptr());
        let (n_w, n_s) = (plan.writes.len(), plan.same.len().div_ceil(64));
        const RP: usize = 64;
        parallel::for_each(n_w + n_s + ROWS / (64 * RP), |i| {
            if i < n_w {
                let (c, src, dst, len) = plan.writes[i];
                // SAFETY: first takers' targets are distinct pages below half-slot 42 (`moves_ok`)
                unsafe { std::ptr::copy_nonoverlapping(srcs[c].as_ptr().add(stub_com + src), out.at(dst), len) };
            } else if i < n_w + n_s {
                let lo = 64 * (i - n_w);
                for &(copy, p, c0, p0) in &plan.same[lo..(lo + 64).min(plan.same.len())] {
                    assert!(
                        com(c0, p0) == com(copy, p),
                        "com page {p} of copy {copy} differs from the page already placed on its cells (a share class of the move table)"
                    );
                }
            } else {
                let rp0 = (i - n_w - n_s) * RP;
                // SAFETY: rows `64 rp0 .. 64 (rp0 + RP)` of the planes, this task's alone
                let pp = unsafe { std::slice::from_raw_parts_mut(pl.at(64 * rp0), 64 * RP) };
                for copy in 0..2 {
                    for half in 0..14 {
                        for rp in rp0..rp0 + RP {
                            let page = half * (ROWS / 64) + rp;
                            if plan.stored[copy][page] {
                                continue;
                            }
                            let row = 64 * rp;
                            let chunk = com(copy, page);
                            if let Some(i) = HALVES.iter().position(|&h| h == half) {
                                let plane = 8 * copy + i;
                                for (j, v) in chunk.iter().enumerate() {
                                    assert!(v.0 <= 1, "nonbit in plane {plane} at row {}", row + j);
                                    pp[row - 64 * rp0 + j] |= (v.0 as u16) << plane;
                                }
                            } else {
                                assert!(chunk.iter().all(|v| v.0 == 0), "unmapped wide page {page} of copy {copy} is not zero");
                            }
                        }
                    }
                }
            }
        });
    }
    // the copies' stacks are dead: released before the logical sponge block is allocated
    primitives::release::give(s0);
    primitives::release::give(s1);
    assert_eq!(stack[LANE0_TOP].0, 0, "stack word 65,535 must be zero (the front's zero word: the folded lane's top coefficient)");
    // phase 4: the zero half-slots checked, and the planes expanded into the plane half-slot
    {
        const _: () = assert!(PIECE == ROWS && !zero_slot(W_SLOT));
        let zeros: Vec<usize> = (0..43).filter(|&h| zero_slot(h)).collect();
        let n_z = zeros.len();
        let all = Shared(stack.as_mut_ptr());
        let planes = &planes;
        parallel::for_each(n_z + ROWS / 4096, |i| {
            if i < n_z {
                let h = zeros[i];
                // SAFETY: a zero half-slot, read only; no task writes outside the plane half-slot
                let lane = unsafe { std::slice::from_raw_parts(all.at(h * ROWS) as *const F64, ROWS) };
                assert!(lane.iter().all(|w| w.0 == 0), "half-slot {h} must stay zero");
            } else {
                let r0 = (i - n_z) * 4096;
                for (r, &v) in planes[r0..r0 + 4096].iter().enumerate() {
                    // SAFETY: rows `r0 .. r0 + 4096` of the plane half-slot, this task's alone
                    unsafe { *all.at(W_SLOT * ROWS + r0 + r) = F64(fs6::sub32_l0::expand32(v.into())) };
                }
            }
        });
    }
    // phase 5: the logical sponge block, the committed stack's first `2^21` words read through `dup_addr`: as
    // [`place`] makes it (`SP` as it was, a duplicated cell equal to its twin as checked; half-slots `25 .. 32` as
    // placed, `Y`'s duplicated rows from their twins), here 8 sub-slots of `2^13` words a task
    // SAFETY: every word is written below before it is read
    let mut sp_block: Vec<F64> = unsafe { primitives::uninit_vec(32 * ROWS) };
    {
        let q = &stack[..32 * ROWS];
        let spb = Shared(sp_block.as_mut_ptr());
        parallel::for_each(32 * ROWS / (8 << 13), |t| {
            for k in 8 * t..8 * t + 8 {
                let at = k << 13;
                // SAFETY: sub-slot `k` of the logical sponge block, this task's alone
                unsafe {
                    if k < b::DUP_SLOTS {
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at), spb.at(at), b::DUP_ROW0);
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at + b::DUP_ROW0 - 4096), spb.at(at + b::DUP_ROW0), dup_rows);
                    } else {
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at), spb.at(at), 1 << 13);
                    }
                }
            }
        });
    }
    (stack, planes, sp_block)
}

/// Stage 3: a copy's view reads its stream half-slot whole (Lean `Lvm6NodeBView.viewB`, the `STREAM` window), the
/// pages in its tail included, and `Q`'s `sflat` region covers the window: the copy's assignment `z` takes the
/// placed stack's words there (`Q` references none of them, so no constraint moves; the region sum does).
/// Returns the number of nonzero words set.
pub fn mirror_stream_tails(circ: &Circuit, placed: &[F64], z: [&mut [F64]; 2]) -> usize {
    use r3core::layout::b;
    let mut n = 0;
    for (t, z) in z.into_iter().enumerate() {
        for r in circ.regs.iter().filter(|r| r.src.committed() && r.src != Src::Com) {
            for i in 0..r.len() {
                let Some(a) = b::reloc_opt(t, r.stack_idx(i)) else { continue };
                if b::stream_tail(a) {
                    assert!(matches!(r.src, Src::Sflat | Src::Sigma));
                    assert_eq!(z[r.base + i].0, 0, "copy {t}: the assignment's stream tail holds nothing before the mirror");
                    z[r.base + i] = placed[a];
                    n += usize::from(placed[a].0 != 0);
                }
            }
        }
    }
    n
}

pub fn plane_values(r: &[F128], planes: &[u16]) -> [F128;16] {
    let eq=eq_table(&r[..16]);
    let mut slices=[F128::ZERO;16];
    for (&word,&e) in planes.iter().zip(&eq) {
        let mut bits=word;
        while bits!=0 {
            slices[bits.trailing_zeros() as usize]+=e;
            bits&=bits-1;
        }
    }
    slices
}

/// The planes' part of the region total at `r = r_y ‖ t` (Lean `wBitEval`): plane `8·copy + i` holds the bits of
/// copy `copy`'s half-slot `HALVES[i]`.
pub fn plane_correction(r: &[F128], slices: &[F128;16]) -> F128 {
    let mut correction=F128::ZERO;
    for copy in 0..2 {
        for (plane, &half) in HALVES.iter().enumerate() {
            correction+=eq_bits(&r[16..],half+(copy<<5))*slices[8*copy+plane];
        }
    }
    correction
}

/// RF6 (Lean `Lvm6PhBClaims`, the plane bundle): the planes' part of the region total as a bit claim on the plane
/// half-slot `W_SLOT` at `r[..16]`: `Σ_z ξ_z·Σ_u eq(r[..16], u)·bit_z(q(W_SLOT·2^16 + u)) = v_W`, with `ξ_z = Σ_{j<16} D_{j,z}·κ_j`,
/// `κ_{8c+i} = eq_bits(r[16..], HALVES[i] + 32c)` and `D_{j,z}` = bit `j` of `INVERSE64[z]` (plane `j` of a word `a`
/// is coordinate `j` of `contract64(a)`, an `F₂`-linear form in `a`'s bits). `slices` are the sixteen plane slices at
/// `r[..16]`; the claim carries the lane's 64 standard bit slices (prover side).
pub fn plane_bits(r: &[F128], slices: &[F128; 16]) -> r3core::frob::BitClaim {
    let mut kappa = [F128::ZERO; 16];
    for copy in 0..2 {
        for (i, &half) in HALVES.iter().enumerate() {
            kappa[8 * copy + i] = eq_bits(&r[16..], half + (copy << 5));
        }
    }
    let omega: Vec<F128> = (0..64)
        .map(|z| (0..16).fold(F128::ZERO, |a, j| if fs6::sub32_l0::INVERSE64[z] >> j & 1 == 1 { a + kappa[j] } else { a }))
        .collect();
    let std_slices: Vec<F128> = (0..64)
        .map(|k| slices.iter().zip(fs6::sub32_l0::BASIS32).fold(F128::ZERO, |a, (&v, b)| if b >> k & 1 != 0 { a + v } else { a }))
        .collect();
    let value = plane_correction(r, slices);
    assert_eq!(
        omega.iter().zip(&std_slices).fold(F128::ZERO, |a, (&w, &s)| a + w * s),
        value,
        "the plane claim's bit weights against the lane's standard slices give v_W"
    );
    r3core::frob::BitClaim { off: W_SLOT, point: r[..16].to_vec(), omega, value, slices: std_slices, dup: false }
}

/// RF6: the region claim alone (its value is `sum + v_W`, `v_w` the planes' part as sent).
pub fn region_claim(circ: &Circuit, r: &[F128], sum: F128, v_w: F128) -> PClaim {
    let [region, _] = claims_with(circ, r, sum, v_w, None);
    region
}

pub fn claims(circ: &Circuit, r: &[F128], sum: F128, slices: [F128;16]) -> [PClaim; 2] {
    claims_with(circ, r, sum, plane_correction(r, &slices), Some(slices))
}

fn claims_with(circ: &Circuit, r: &[F128], sum: F128, correction: F128, slices: Option<[F128; 16]>) -> [PClaim; 2] {
    let slices = slices.unwrap_or([F128::ZERO; 16]);
    let mut terms=Vec::new();
    for g in r3typed::prove::regions_b(circ) {
        if g.src!=Src::Com {
            terms.push((g.stack0,r[..g.log].to_vec(),eq_bits(&r[g.log..],g.base>>g.log)));
        }
    }
    for copy in 0..2 {
        for &(from,to,len) in MOVES[copy] {
            let b=len.trailing_zeros() as usize;
            let y=from+(copy<<21);
            // a piece below 2^10 words (the virtual-`Y` cells, the duplicated rows): its 2^10-word block with the
            // target's bits as selector coordinates (`eq(1, ·)` is the bit), so that pieces at the same place of
            // their blocks share one row pattern in the opening's batch
            let mut point=r[..b].to_vec();
            point.extend((b..10).map(|i| if to>>i&1==1 {F128::ONE} else {F128::ZERO}));
            terms.push((to>>point.len()<<point.len(),point,eq_bits(&r[b..],y>>b)));
        }
    }
    let std_slices=(0..64).map(|k| {
        slices.iter().zip(fs6::sub32_l0::BASIS32).fold(F128::ZERO,|a,(&v,b)| if b>>k&1!=0 {a+v} else {a})
    }).collect();
    [PClaim::points("relocated typed region",0,22,sum+correction,terms),
      PClaim::ring("sixteen packed bit planes",W_SLOT,r[..16].to_vec(),std_slices,0)]
}
