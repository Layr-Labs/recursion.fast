//! `refv`: the lvm6 reference verifier (WP R1, a development oracle, never shipped).
//!
//! It checks a signed proof file exactly as the contract's `acc` does (`harness/FORMAT.md`): strict file parse,
//! `|q_i| ≤ 2^20`, `m ≤ qV`, `SigOk vk (traceDigest tr) σ`, then `V_S` with its `i`-th oracle query answered by the
//! `i`-th trace entry (`OProg.runSeq`: the query must be equal, every entry used). `V_S` follows
//! `docs/lvm6/design/FORMAT6.md` byte for byte; the arithmetic of each check is leanVM's `crates/verifier` at
//! `fdb317982` (`arith`), patched to the v6 transcript (`chain`).
//!
//! Coverage (see `docs/lvm6/stages/R1-refv.md`): §1 codec, §2 header and statement, §3–§4 the chain, §5 Merkle with
//! caps, §6.1, §6.5, §6.6, §8 the signed file. §6.2–§6.4 and §T are stubs ([`vs::Stubs`]) until they freeze.
//!
//! Reused, not forked: `fs6` (RT, prover side of FORMAT6) for the codec, the oracle, `Level`/`P18`, the Merkle node
//! query and the positions; the prover binary's `keccak.rs`/`format.rs` (statement hashes, file, `SigOk`) by path.

pub mod arith;
pub mod chain;
pub mod frob {
    //! RF6 (Lean `Lvm6FrobK`, `Lvm6PhBRing`): shape B's Frobenius bus on the verifier's side, written from the
    //! definition on refv's own field types. Nothing here is shared with the prover's `r3core::frob`: the dual basis is
    //! derived differently (the classical formula `τ_j = b_j(x)/f'(x)`, not a Gram inverse), `φ^n` is `n` squarings with
    //! no shortcut, and the fold coefficients come from tracking each conjugate through the six halvings.
    //!
    //! Transcript (`fs6::schedule::frob_bus_b`): `G(1)` (`μ`), then six times `E(1)` (`R_i`), `G(1)` (`λ_i`).
    //! Claims in: the sponge input end `Σ_z ω_z·s_z(r_sp) = v_sp` (on the logical stack) and the planes'
    //! `Σ_z ξ_z·s^W_z(r_W) = v_W` (half-slot 42). Claim out: one stack claim `(C_fin, c_fin)`,
    //!
    //! ```text
    //! C_fin(x) = pushR[ Σ_k cf_k·υ_k·eq(φ^k(r_sp) ‖ 0, ·) ](x) + Σ_k cf_k·φ^k(μ)·ϑ_k·eq(φ^k(r_W) ‖ bits(42, 6), x)
    //! c_fin    : c ← (c + ψ^h(R_i)) + λ_i·R_i from c = v_sp + μ·v_W,  h = 32, 16, 8, 4, 2, 1
    //! ```

    use crate::arith::{ONE, ZERO, eq_eval};
    use crate::chain::VChain;
    use crate::{E, K, Res};

    /// The halvings of a 64-conjugate bundle.
    pub const ROUNDS: usize = 6;

    /// `φ^n(v) = v^(2^n)`, by `n` squarings.
    pub fn phi(v: E, n: usize) -> E {
        (0..n).fold(v, |v, _| v.square())
    }

    /// `ψ^n(v)`, `ψ = φ⁻¹`: `φ^(128 − n)` (`φ^128 = id` on `E`), `1 ≤ n ≤ 128`.
    pub fn psi(v: E, n: usize) -> E {
        assert!((1..=128).contains(&n));
        phi(v, 128 - n)
    }

    /// `Tr_{K/F₂}(a) = Σ_{k<64} a^(2^k)`, by definition.
    fn trace(a: K) -> bool {
        let (mut acc, mut p) = (K(0), a);
        for _ in 0..64 {
            acc = acc + p;
            p = p.square();
        }
        assert!(acc.0 <= 1, "a trace is in F₂");
        acc.0 == 1
    }

    /// The trace-dual basis `τ` of `K`'s polynomial basis `1, x, …, x^63` (`K = F₂[x]/f`, `f = x^64 + x^4 + x^3 + x + 1`):
    /// with `f(X)/(X − x) = Σ_j b_j X^j` over `K` (`b_j = Σ_{i>j} f_i·x^(i−j−1)`), `τ_j = b_j / f'(x)`, `f'(X) = X² + 1`.
    /// Checked by definition: `Tr(τ_z·x^y) = [z = y]` for all 64 × 64 pairs.
    pub fn tau64() -> &'static [K; 64] {
        static TAU: std::sync::OnceLock<[K; 64]> = std::sync::OnceLock::new();
        TAU.get_or_init(|| {
            let f: [u8; 65] = std::array::from_fn(|i| u8::from(matches!(i, 0 | 1 | 3 | 4 | 64)));
            let x = K(2);
            // powers of `x`
            let mut xp = [K(1); 64];
            for i in 1..64 {
                xp[i] = xp[i - 1] * x;
            }
            let dinv = (x * x + K(1)).inv();
            let tau: [K; 64] = std::array::from_fn(|j| {
                let b = (j + 1..=64).filter(|&i| f[i] == 1).fold(K(0), |a, i| a + xp[i - j - 1]);
                b * dinv
            });
            for z in 0..64 {
                for y in 0..64 {
                    assert_eq!(trace(tau[z] * xp[y]), z == y, "Tr(τ_{z}·x^{y})");
                }
            }
            tau
        })
    }

    /// `Σ_z τ_z·φ^k(w_z)`, `k < 64`: the conjugate coefficients of 64 bit weights `w`.
    pub fn conj_coefficients(w: &[E]) -> Vec<E> {
        assert_eq!(w.len(), 64);
        let tau = tau64();
        (0..64).map(|k| E::sum((0..64).map(|z| phi(w[z], k) * tau[z]))).collect()
    }

    /// The planes' bit weights at `r = r_y ‖ t_x` (22 coordinates), from the definition of a plane (Lean
    /// `Lvm6PhBClaims`: plane `j` of a word `a` is bit `j` of its `Subfield32` coordinates, `fs6::sub32_l0::contract64`,
    /// an `F₂`-linear form of `a`'s bits) and of `wBitEval` (Lean `Lvm6PhBTySpec`: plane `8t + i` carries copy `t`'s
    /// half-slot `wHalfs[i]`): `ξ_z = Σ_{t<2, i<8} eq(r[16..], wHalfs[i] + 32t)·[bit 8t + i of contract64(x^z)]`.
    pub fn plane_bit_weights(r: &[E]) -> Vec<E> {
        assert_eq!(r.len(), 22);
        const W_HALFS: [usize; 8] = [1, 2, 3, 4, 5, 10, 11, 12];
        let eq_bits = |z: &[E], v: usize| z.iter().enumerate().fold(ONE, |acc, (k, &x)| acc * if v >> k & 1 == 1 { x } else { ONE + x });
        (0..64)
            .map(|z| {
                let coords = fs6::sub32_l0::contract64(1u64 << z);
                E::sum((0..2).flat_map(|t| (0..8).map(move |i| (t, i))).filter(|&(t, i)| coords >> (8 * t + i) & 1 == 1).map(|(t, i)| eq_bits(&r[16..], W_HALFS[i] + 32 * t)))
            })
            .collect()
    }

    /// What the bus leaves.
    #[derive(Clone, Debug)]
    pub struct BusV {
        pub mu: E,
        pub rs: Vec<E>,
        pub lams: Vec<E>,
        /// `v_sp + μ·v_W`.
        pub c0: E,
        pub c_fin: E,
        /// `cf_k`, `k < 64`.
        pub cf: Vec<E>,
    }

    /// The bus on the chain: `G(1)` (`μ`), six `E(1), G(1)` (`R_i`, `λ_i`); the value fold and the fold coefficients.
    pub fn verify_bus(ch: &mut VChain, v_sp: E, v_w: E) -> Res<BusV> {
        let mu = ch.ground(1)?;
        let c0 = v_sp + mu * v_w;
        let (mut c, mut h) = (c0, 32usize);
        let (mut rs, mut lams) = (Vec::new(), Vec::new());
        // conjugate `j` of the 64-bundle: where it sits now and with which coefficient
        let mut at: Vec<(usize, E)> = (0..64).map(|j| (j, ONE)).collect();
        for _ in 0..ROUNDS {
            let r = ch.read_e(1)?[0];
            let lam = ch.ground(1)?;
            // halve: `C'_k = C_k + φ^k(λ)·C_{k+h}` for `k < h`, `c' = (c + ψ^h(R)) + λ·R`
            c = (c + psi(r, h)) + lam * r;
            for (idx, coef) in at.iter_mut() {
                if *idx >= h {
                    *idx -= h;
                    *coef = *coef * phi(lam, *idx);
                }
            }
            rs.push(r);
            lams.push(lam);
            h /= 2;
        }
        assert!(at.iter().all(|a| a.0 == 0));
        Ok(BusV { mu, rs, lams, c0, c_fin: c, cf: at.into_iter().map(|a| a.1).collect() })
    }

    /// The final claim's weight at a stack point `x` (22 coordinates): the sponge part on the logical stack, pushed whole
    /// onto the committed cells (`push_r` = Lean `Dup.pushR`, `crate::sponge::d2_push_r`), and the plane part on
    /// half-slot 42. `r_sp` has 21 coordinates (the `SP` block is the stack's lower half), `r` is `r_y ‖ t_x`.
    pub fn bundle_weight(bus: &BusV, r_sp: &[E], omega: &[E], r: &[E], x: &[E]) -> E {
        assert_eq!((r_sp.len(), r.len(), x.len()), (21, 22, 22));
        let ups = conj_coefficients(omega);
        let the = conj_coefficients(&plane_bit_weights(r));
        let sponge = |y: &[E]| -> E {
            // `Σ_k cf_k·υ_k·eq(φ^k(r_sp) ‖ 0, y)`
            E::sum((0..64).map(|k| {
                let pk: Vec<E> = r_sp.iter().map(|&v| phi(v, k)).collect();
                bus.cf[k] * ups[k] * eq_eval(&pk, &y[..21]) * (ONE + y[21])
            }))
        };
        let bits42: Vec<E> = (0..6).map(|b| if 42usize >> b & 1 == 1 { ONE } else { ZERO }).collect();
        let planes = E::sum((0..64).map(|k| {
            let pk: Vec<E> = r[..16].iter().map(|&v| phi(v, k)).collect();
            bus.cf[k] * phi(bus.mu, k) * the[k] * eq_eval(&pk, &x[..16]) * eq_eval(&bits42, &x[16..])
        }));
        // dev negative control `REFV_D2_OLD`: the sponge part unpushed (must then differ from the prover's)
        if crate::sponge::d2_on() { crate::sponge::d2_push_r(&sponge, x) + planes } else { sponge(x) + planes }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn tau64_dual_and_bits() {
            let tau = tau64();
            let mut s = 0x1234_5678_9abc_def1u64;
            for _ in 0..100 {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let a = K(s ^ (s >> 31));
                for z in 0..64 {
                    assert_eq!(trace(tau[z] * a), a.0 >> z & 1 == 1);
                }
            }
        }
    }
}
pub mod prover;
pub mod hdr;
pub mod hot;
pub mod merkle;
pub mod minibus;
pub mod shape;
pub mod sponge;
pub mod stack;
pub mod tree;
pub mod typed;
pub mod full;
pub mod vs;
pub mod whir;

/// The prover binary's contract hashes (`leafStmt`, `nodeStmt`, `Keyed`), included by path (not copied).
#[path = "../../../prover/src/keccak.rs"]
#[allow(dead_code)]
pub mod keccak;

/// What the included `format.rs` imports as `crate::oracle::Trace`.
pub mod oracle {
    pub type Trace = fs6::Trace;
}

/// The signed-proof file, `traceDigest`, `SigOk` and the toy signer, included by path (not copied).
#[path = "../../../prover/src/format.rs"]
#[allow(dead_code)]
pub mod format;

pub use fs6::Digest;
pub use verifier::{E, K};

/// Where the walk was when it rejected (and what the per-part counters are keyed by).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    /// The signed file and the header (before any query).
    File,
    /// `q₀` and the seed.
    Seed,
    /// §6.1.
    Commit,
    /// §6.2, the tree batch (frozen in FORMAT6 v2.1; its check is R2's `tree.rs`, through [`vs::Stubs::tree`]).
    Tree,
    /// §6.3–§6.4 (§T, stubs).
    Stub,
    /// §6.5.
    Batch,
    /// §6.6 level `i`.
    Level(usize),
    /// §6.6 the tail sumcheck after the final level's openings.
    Tail,
}

impl std::fmt::Display for Part {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Part::File => write!(f, "file"),
            Part::Seed => write!(f, "seed"),
            Part::Commit => write!(f, "6.1"),
            Part::Tree => write!(f, "6.2"),
            Part::Stub => write!(f, "6.3-6.4"),
            Part::Batch => write!(f, "6.5"),
            Part::Level(i) => write!(f, "6.6.L{i}"),
            Part::Tail => write!(f, "6.6.tail"),
        }
    }
}

/// Why `refv` rejected. Every variant is a rejection of the input, never a bug of `refv` (those panic).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Not exactly one signed-proof encoding (`FORMAT.md` "Strict").
    File,
    /// Trace entry `i` has a query above `queryCap = 2^20`.
    QueryCap(usize),
    /// `m > qV`.
    TraceLen(usize),
    /// `SigOk vk (traceDigest tr) σ` fails.
    Sig,
    /// Dev check (only with an oracle key): trace entry `i`'s answer is not `Keccak-256(k ‖ q_i)`.
    NotOracle(usize),
    /// `π` shorter than `HDR`.
    HdrLen,
    /// Magic bytes.
    Magic,
    /// `b ∉ {0, 1}`.
    HdrB,
    /// `n ≠ N★`.
    HdrN,
    /// `b = 0` and `c' ≠ 0^32`.
    HdrCPrime,
    /// `HDR.vk` is not `V_S`'s `vk` (v2.2).
    HdrVk,
    /// `c ≠ leafStmtF h n` (`b = 0`) or `c ≠ nodeStmtF c' L` (`b = 1`).
    Statement,
    /// `BODY` ended inside an item.
    BodyShort(Part),
    /// Bytes left in `BODY` after the last item.
    BodyLeft(usize),
    /// `V_S` asked query `i` but the trace's entry `i` is another query (runSeq).
    TraceMismatch(usize, Part),
    /// `V_S` asked more queries than the trace has.
    TraceShort(Part),
    /// Trace entries left unused after `V_S` returned.
    TraceLeft(usize),
    /// A ground group's PoW lane has one of its top `g` bits set.
    Pow(Part),
    /// An opening's last node differs from its cap entry (level `i`).
    MerkleCap(usize),
    /// A final-level opening does not fold to the final polynomial at its point.
    FinalQuery,
    /// The terminal check of the opening.
    Terminal,
    /// More than `J₀` stacked claims.
    StackedClaims,
    /// A full proof (`refv::full`) without FORMAT6 §6.5's 53 claims or §7's `qS = 4,349` queries.
    FullShape,
    /// A check of §6.3 (sponge caller, core, link).
    Sponge(sponge::SpongeCheck),
    /// A check of §6.4a (typed phases).
    Typed(typed::TyCheck),
    /// A check of §6.4b (mini-bus).
    MiniBus(minibus::MbCheck),
    /// C12: a check of the Hotwire lookup's row side (shape B, in §6.4b's place).
    Hot(hot::HotCheck),
    /// `V_S`'s last check (FORMAT6 §T): `Φ_Q(accOut.pt) ≠ accOut.y`.
    AccOut,
    /// A check of §6.2, the tree batch (R2, `tree.rs`).
    Tree(tree::TreeCheck),
    /// L9 DIET: a derived scalar's check has a zero coefficient (the scalar is not determined: the prover could not
    /// have omitted it).
    Derived(Part),
}

impl std::fmt::Display for Reject {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for Reject {}

pub type Res<T> = Result<T, Reject>;

pub(crate) fn require(ok: bool, r: Reject) -> Res<()> {
    if ok { Ok(()) } else { Err(r) }
}

/// FORMAT6 §1: an `E` scalar is `c₀ ‖ c₁`; `fs6` keeps it as `[c₀, c₁]`.
pub fn e_of(x: fs6::E) -> E {
    E::new(x[0], x[1])
}

pub fn fs_e(x: E) -> fs6::E {
    [x.c0, x.c1]
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn unhex32(s: &str) -> Option<Digest> {
    let s = s.trim();
    if s.len() != 64 {
        return None;
    }
    let mut d = [0u8; 32];
    for (i, o) in d.iter_mut().enumerate() {
        *o = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(d)
}
