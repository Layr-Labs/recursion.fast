//! Dev (`top3`): Φ_Q∘ℓ's three leading coefficients from Q's constants `M0 = Σ c`, `M1_i = Σ c·bit_i`,
//! `M2_ij = Σ c·bit_i·bit_j` (i < j), checked against `line_poly`; prints the constants (`TOP3_DUMP=path`).
use primitives::field::F128;
use r3typed::circuit::{PHI_VARS, SEL_BITS, X_VARS, circuit};

fn consts() -> (F128, Vec<F128>, Vec<Vec<F128>>) {
    let c = circuit();
    let n = PHI_VARS;
    let (mut m0, mut m1, mut m2) = (F128::ZERO, vec![F128::ZERO; n], vec![vec![F128::ZERO; n]; n]);
    for e in &c.ents {
        let w = u64::from(e.o) | u64::from(e.x) << SEL_BITS | u64::from(e.y) << (SEL_BITS + X_VARS);
        m0 += e.c;
        let bits: Vec<usize> = (0..n).filter(|&i| w >> i & 1 == 1).collect();
        for (k, &i) in bits.iter().enumerate() {
            m1[i] += e.c;
            for &j in &bits[k + 1..] {
                m2[i][j] += e.c;
            }
        }
    }
    (m0, m1, m2)
}

/// `[h_{n-2}, h_{n-1}, h_n]` of `Φ_Q(a + t·(a + b))`.
pub fn top3(m0: F128, m1: &[F128], m2: &[Vec<F128>], a: &[F128], b: &[F128]) -> [F128; 3] {
    let n = a.len();
    let d: Vec<F128> = a.iter().zip(b).map(|(&x, &y)| x + y).collect();
    let u: Vec<F128> = a.iter().map(|&x| F128::ONE + x).collect();
    let mut pre = vec![F128::ONE; n + 1];
    for i in 0..n {
        pre[i + 1] = pre[i] * d[i];
    }
    let mut suf = vec![F128::ONE; n + 1];
    for i in (0..n).rev() {
        suf[i] = suf[i + 1] * d[i];
    }
    let h_n = m0 * pre[n];
    let mut h_n1 = F128::ZERO;
    for i in 0..n {
        h_n1 += pre[i] * suf[i + 1] * (m0 * u[i] + m1[i]);
    }
    let mut h_n2 = F128::ZERO;
    for i in 0..n {
        let mut mid = F128::ONE; // Π_{i<k<j} d_k
        for j in i + 1..n {
            let w = m0 * u[i] * u[j] + u[i] * m1[j] + u[j] * m1[i] + m2[i][j];
            h_n2 += pre[i] * mid * suf[j + 1] * w;
            mid *= d[j];
        }
    }
    [h_n2, h_n1, h_n]
}

#[test]
fn top3_matches_line_poly() {
    let (m0, m1, m2) = consts();
    let mut s = 0x0f1e_2d3c_4b5a_6978u64;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let c = circuit();
    for _ in 0..3 {
        let a: Vec<F128> = (0..PHI_VARS).map(|_| F128::new(next(), next())).collect();
        let b: Vec<F128> = (0..PHI_VARS).map(|_| F128::new(next(), next())).collect();
        let h = r3typed::prove::line_poly(c, &a, &b, c.phi_q(&a), c.phi_q(&b));
        let t = top3(m0, &m1, &m2, &a, &b);
        assert_eq!(&h[PHI_VARS - 2..], &t[..], "Φ_Q∘ℓ's top three coefficients");
    }
    eprintln!("top3: ok over {} entries", c.ents.len());
    if let Ok(p) = std::env::var("TOP3_DUMP") {
        let mut out = format!("{:016x} {:016x}\n", m0.c0, m0.c1);
        for x in &m1 {
            out += &format!("{:016x} {:016x}\n", x.c0, x.c1);
        }
        for i in 0..PHI_VARS {
            for j in i + 1..PHI_VARS {
                out += &format!("{:016x} {:016x}\n", m2[i][j].c0, m2[i][j].c1);
            }
        }
        std::fs::write(p, out).unwrap();
    }
}
