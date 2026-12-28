use super::*;
use std::fs;
const N: usize = 1 << 20;
fn fe(seed: &mut u64) -> F {
    fn word(s: &mut u64) -> u64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        *s
    }
    F::new(word(seed), word(seed))
}
fn dot(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(Z, |s, (&x, &y)| s + x * y)
}
fn export(path: &str, v: &[F]) {
    let b: Vec<_> = v
        .iter()
        .flat_map(|x| x.to_limbs().into_iter().flat_map(u64::to_le_bytes))
        .collect();
    fs::write(path, b).unwrap();
}
#[test]
fn shared_full() {
    let mut seed = 100;
    let mut segments = vec![[0u64; 25]; 32768];
    for i in 0..3712 {
        segments[i] = std::array::from_fn(|_| fe(&mut seed).c0);
        for j in 1..6 {
            segments[i + 4096 * j] = sponge::advance(segments[i + 4096 * (j - 1)], 4 * (j - 1), 4);
        }
    }
    // A dense test circuit with a closed-form matrix. The two halves of the
    // witness contain A and B. C selects the odd rows of A.
    let a: Vec<_> = (0..N).map(|_| fe(&mut seed)).collect();
    let b: Vec<_> = (0..N).map(|i| if i % 2 == 1 { O } else { Z }).collect();
    let c: Vec<_> = (0..N).map(|i| a[i] * b[i]).collect();
    let gates = Gates {
        a: a.clone(),
        b: b.clone(),
        c,
    };
    let wire = |rx: &[F], gamma: F| {
        let e = eq(rx);
        let mut matrix: Vec<_> = (0..N).map(|i| e[i] * (O + gamma * gamma * b[i])).collect();
        matrix.extend(e.iter().map(|&x| gamma * x));
        Wires {
            matrix,
            witness: [a.clone(), b.clone()].concat(),
        }
    };
    let mut t = Transcript::new(keccak256::hash, [0; 32], &[]);
    let v = prove(&mut t, &segments, gates, wire, |r| r[0] * r[20]).unwrap();
    let e = eq(&v.ry[..20]);
    assert_eq!(v.full, mix(dot(&a, &e), v.ry[0], v.ry[20]));
    assert_eq!(v.bits, v.ry[0] * v.ry[20]);
    let u = &v.shifted;
    let mut e = O;
    for (x, y) in v.rx.iter().zip(u).skip(1) {
        e *= O + *x + *y;
    }
    let g = v.gamma;
    let all = e * (O + v.rx[0] + u[0]);
    let odd = e * v.rx[0] * u[0];
    let m = (O + u[20]) * (all + g * g * odd) + g * u[20] * all;
    assert_eq!(v.m_eval, m);
    assert_eq!(t.fields.len(), 217);
    assert_eq!(t.nonces.len(), 84);
    t.finish(|mu| std::array::from_fn(|i| mu * F::new(i as u64, 0)))
        .unwrap();
    let front = codec::Front {
        header: [0; 816],
        fields: t.fields,
        nonces: t.nonces,
    };
    let bytes = front.pack().unwrap();
    assert_eq!(codec::Front::unpack(&bytes).unwrap(), front);
    println!(
        "front={} body={} fields={} nonces={} draws={}",
        bytes.len(),
        front.body().unwrap().len(),
        front.fields.len(),
        front.nonces.len(),
        t.answers.len()
    );
    if let Ok(dir) = std::env::var("SHARED_FIXTURES") {
        fs::write(format!("{dir}/front.bin"), bytes).unwrap();
        fs::write(format!("{dir}/answers.bin"), t.answers.concat()).unwrap();
        fs::write(format!("{dir}/body.bin"), front.body().unwrap()).unwrap();
        let mut values = vec![v.bottom.value, v.top.value, v.full, v.bits];
        values.extend(v.ry);
        values.extend(v.bottom.point);
        values.extend(v.top.point);
        values.extend(v.bottom.weights);
        values.extend(v.top.weights);
        assert_eq!(values.len(), 3255);
        export(&format!("{dir}/expected.bin"), &values);
    }
}
#[test]
fn exceptions() {
    assert!(shift(&[F::Y], &[F::Y]).is_err());
    let mut t = Transcript::new(|_| [255; 32], [0; 32], &[]);
    assert_eq!(t.draw(6), Err("nonce search exhausted"));
    assert!(t.nonces.is_empty());
}

#[test]
#[ignore = "requires Export.lean and the pinned terminal"]
fn live_matrix() {
    let dir = std::env::var("SHARED_FIXTURES").unwrap();
    let data = fs::read(format!("{dir}/matrix.bin")).unwrap();
    assert_eq!(data.len(), 2104722 * 24);
    let matrix = wiring::Matrix::from_rows(&data).unwrap();
    let z = matrix.fixture();
    let gates = matrix.gates(&z).unwrap();
    assert!(gates.b.iter().any(|&v| v != Z));
    let mut segments = vec![[0u64; 25]; 32768];
    let mut seed = 103;
    for i in 0..3712 {
        segments[i] = std::array::from_fn(|_| fe(&mut seed).c0);
        for j in 1..6 {
            segments[i + 4096 * j] = sponge::advance(segments[i + 4096 * (j - 1)], 4 * (j - 1), 4);
        }
    }
    let mut t = Transcript::new(keccak256::hash, [0; 32], &[42; 96]);
    let v = prove(
        &mut t,
        &segments,
        gates,
        |rx, gamma| Wires {
            matrix: matrix.evaluate_rows(rx, gamma),
            witness: z.clone(),
        },
        |_| Z,
    )
    .unwrap();
    assert_eq!(v.full, dot(&eq(&v.ry), &z));
    assert_ne!(v.full, Z);
    assert_eq!(
        v.m_eval,
        dot(&eq(&v.shifted), &matrix.evaluate_rows(&v.rx, v.gamma))
    );
    assert_ne!(v.m_eval, Z);
    t.finish(|mu| std::array::from_fn(|i| mu * F::new(i as u64, 0)))
        .unwrap();
    let front = codec::Front {
        header: [0; 816],
        fields: t.fields,
        nonces: t.nonces,
    };
    fs::write(format!("{dir}/live-front.bin"), front.pack().unwrap()).unwrap();
    fs::write(format!("{dir}/live-answers.bin"), t.answers.concat()).unwrap();
    fs::write(format!("{dir}/live-body.bin"), front.body().unwrap()).unwrap();
    let mut values = vec![v.bottom.value, v.top.value, v.full, v.bits];
    values.extend(v.ry);
    values.extend(v.bottom.point);
    values.extend(v.top.point);
    values.extend(v.bottom.weights);
    values.extend(v.top.weights);
    assert_eq!(values.len(), 3255);
    export(&format!("{dir}/live-expected.bin"), &values);
}

#[test]
fn frobenius_batch() {
    let mut seed = 1209;
    let mu = fe(&mut seed);
    let columns = std::array::from_fn(|_| std::array::from_fn(|_| fe(&mut seed)));
    let tail = transcript::frobenius_tail(mu, &columns);
    let mut total = Z;
    for k in 0..32 {
        let [bottom, top, bits] = columns[k];
        let mut b = bottom;
        let mut t = top;
        let mut w = bits;
        for _ in 0..k {
            b *= b;
            t *= t;
            w *= w;
        }
        total += b + mu * t + mu * mu * w;
    }
    for (i, &v) in tail.iter().enumerate() {
        let mut y = v;
        for _ in 0..=i {
            y *= y;
        }
        total += y;
    }
    assert_eq!(
        total,
        columns[0][0] + mu * columns[0][1] + mu * mu * columns[0][2]
    );
}
