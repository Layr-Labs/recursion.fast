//! Bridge for the pinned x86-64 terminal. The assembly stubs and this file
//! share the frame offsets. Only use this ABI with the checked input revision.
use super::*;
use crate::sponge::chunks_mut;
use std::ffi::c_void;
use std::slice;
unsafe extern "C" {
    fn fusion_ground(dst: *mut [u64; 3], tr: *mut c_void, threshold: u64);
    fn fusion_draws(dst: *mut [usize; 3], tr: *mut c_void, n: usize);
    fn fusion_write(tr: *mut c_void, data: *const F, n: usize);
    fn fusion_plane(stack: *const u64, y: *const F, n: usize) -> F;
    fn free(data: *mut c_void);
}
struct Native(*mut c_void);
impl Rounds for Native {
    fn draw(&mut self, price: usize) -> Result<F, &'static str> {
        let mut d = [0u64; 3];
        unsafe { fusion_ground(&mut d, self.0, 1u64 << (64 - price)) };
        Ok(F::new(d[0], d[1]))
    }
    fn squeeze(&mut self) -> F {
        let mut raw = [0usize; 3];
        unsafe {
            fusion_draws(&mut raw, self.0, 1);
            assert_eq!(raw[2], 1);
            let d = (raw[1] as *const F).read();
            free(raw[1] as *mut c_void);
            d
        }
    }
    fn write(&mut self, xs: &[F]) {
        unsafe { fusion_write(self.0, xs.as_ptr(), xs.len()) }
    }
}
fn owned(v: Vec<F>) -> [usize; 3] {
    let (ptr, len, cap) = v.into_raw_parts();
    [cap, ptr as usize, len]
}
// The old terminal resumes before the public-word correction and Frobenius
// fold. Its two endpoint views borrow these four owned arrays.
#[unsafe(no_mangle)]
unsafe extern "C" fn fusion_rounds(frame: *mut u8) {
    unsafe {
        let at = |n: usize| frame.add(n).cast::<usize>();
        let word = |n| at(n).read();
        let data = |n| word(n) as *const u64;
        let rows = slice::from_raw_parts(data(296).cast::<usize>(), word(304));
        let coeff = slice::from_raw_parts(data(320).cast::<[u64; 3]>(), word(328));
        let m = wiring::CsrMatrix::new(rows, coeff).expect("native matrix");
        let z_raw = slice::from_raw_parts(data(96), 1 << 21);
        let mut z = vec![Z; 1 << 21];
        chunks_mut(&mut z, 1, |start, dst| {
            for (off, out) in dst.iter_mut().enumerate() {
                *out = F::new(z_raw[start + off], 0);
            }
        });
        let stack = data(848);
        let mut tr = Native((word(3480) as *mut u8).add(24).cast());
        let gates = m.gates(&z).expect("native gates");
        let p = prove_with(
            &mut tr,
            |stage, c| {
                let v = 536 + 24 * stage;
                assert_eq!(word(v + 16), 32768);
                let input = slice::from_raw_parts(data(v + 8).cast::<State>(), 32768);
                Layer::from_pre(stage, input, c, true)
            },
            gates,
            |x, g| Wires {
                matrix: m.evaluate_rows(x, g),
                witness: z,
            },
            |y| fusion_plane(stack, y.as_ptr(), y.len()),
        )
        .expect("shared rounds");
        for j in 0..4 {
            free(word(520 + 24 * j) as *mut c_void);
        }
        for (i, e) in [p.bottom, p.top].into_iter().enumerate() {
            let a = 1232 + 48 * i;
            let [pc, pt, pn] = owned(e.point);
            let [wc, wt, wn] = owned(e.weights);
            at([4808, 896][i]).write(pc);
            at([4816, 1384][i]).write(wc);
            at(a).cast::<[usize; 4]>().write([pt, pn, wt, wn]);
            at(a + 32).cast::<F>().write(e.value);
        }
        at(4160).cast::<[usize; 3]>().write(owned(p.ry));
        at(64).cast::<F>().write(O);
        at(80).cast::<F>().write(p.full);
        at(416).write(p.bits.c0 as usize);
        at(160).write(p.bits.c1 as usize);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fusion_pack(header: *const u8, body: *const u8) -> *mut u8 {
    unsafe {
        let h = header.add(24).cast::<[u8; 816]>().read();
        let p = codec::Front::from_body(h, slice::from_raw_parts(body.add(136), 4656)).unwrap();
        let mut out = vec![0u8; 6208];
        out[..codec::SIZE].copy_from_slice(&p.pack().expect("native nonce width"));
        out.into_raw_parts().0
    }
}
