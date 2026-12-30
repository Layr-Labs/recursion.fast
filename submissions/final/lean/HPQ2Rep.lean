-- Modified by the submitting authors to represent the unfolded terminal and its challenges.
import HPQ2Core
/- KFIX-5: prefer cheap instances, as in `HPQ2P1`. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

-- ===== module BFmt =====
section

/-!
# CN-BLD: FORMAT-HPQ2's basis `b = (1, x, y, x·y)` of `E2` over `B32`

FORMAT-HPQ2 §0: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `E2 = K[y]/(y^2 + x·y + 1)` (`y = ω`), and
`B32 = GF(2^32) ⊂ K`. The basis of `E2` over `B32` is `b = (b_0, b_1, b_2, b_3) = (1, x, y, x·y)`; the
coordinates of `e = k0 + y·k1` with `k0 = a0 + x·b0`, `k1 = a1 + x·b1` (`a_i, b_i ∈ B32`) are `(a0, b0, a1, b1)`,
and `τ(e) = a0` is coordinate `0`.

* `xK`, `xE`: the generator `x` of `K` (the word `2`), in `K` and in `E2`.
* `bFmt`: the basis, `bFmt_apply` (its four vectors), `bFmt_repr` (the coordinates of
  `a0 + b0·x + a1·y + b1·x·y`), `bFmt_coord0` (`τ`).
* Control: `xE_not_mem` (`x ∉ B32`, the fact that makes `1, x` independent).
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open LeanVM.Parameters Module Lvm6.PQFields

/-- The generator `x` of `K = GF(2^64)` (the word `2`). -/
noncomputable def xK : K := Lvm.FK.toBF64 Lvm.FK.x

/-- `x` in `E2`. -/
noncomputable def xE : E2 := algebraMap K E2 xK

/-- `x^(2^32) ≠ x` in `K`: `x` does not lie in `GF(2^32)` (the 64 conjugates of `x` are distinct). -/
theorem xK_pow32_ne : xK ^ 2 ^ 32 ≠ xK := by
  intro h
  have hn := Lvm.FK.conj_distinct
  have hinj := List.inj_on_of_nodup_map hn
  have e : Lvm.FK.x ^ 2 ^ 32 = Lvm.FK.x ^ 2 ^ 0 := by
    apply Lvm.FK.toBF64_injective
    rw [Lvm.FK.toBF64_npow, Lvm.FK.toBF64_npow, pow_zero, pow_one]
    exact h
  have := hinj (List.mem_range.2 (by norm_num : 32 < 64)) (List.mem_range.2 (by norm_num : 0 < 64)) e
  omega

/-- An element of `B32` is the image of its real part, and that part is fixed by `2^32`-Frobenius. -/
theorem mem_B32_re {e : E2} (he : e ∈ B32) : e = algebraMap K E2 e.re ∧ e.re ^ 2 ^ 32 = e.re := by
  have h1 : e = algebraMap K E2 e.re := eq_algebraMap_of_im (im_of_mem_B32 he)
  refine ⟨h1, ?_⟩
  have h2 := mem_B32.1 he
  rw [h1, ← map_pow] at h2
  exact (algebraMap K E2).injective h2

/-- `a + b·x = 0` with `a, b` fixed by `2^32`-Frobenius forces `a = b = 0`. -/
theorem eq_zero_of_add_mul_x {a b : K} (ha : a ^ 2 ^ 32 = a) (hb : b ^ 2 ^ 32 = b)
    (h : a + b * xK = 0) : a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hx : xK = -(a / b) := by
      field_simp
      linear_combination h
    apply xK_pow32_ne
    rw [hx, Even.neg_pow ⟨2 ^ 31, by norm_num⟩, div_pow, ha, hb]
    exact (CharTwo.neg_eq _).symm

/-- The four vectors `(1, x, y, x·y)`. -/
noncomputable def bvec : Fin 4 → E2 := ![1, xE, omega, xE * omega]

theorem re_im_alg_mul_omega (k : K) : (algebraMap K E2 k * omega).re = 0 ∧
    (algebraMap K E2 k * omega).im = k := by
  have e : algebraMap K E2 k * omega = k • omega := (Algebra.smul_def k omega).symm
  rw [e, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul]
  simp [omega]

theorem linIndep_bvec : LinearIndependent B32 bvec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨h0, f0⟩ := mem_B32_re (g 0).2
  obtain ⟨h1, f1⟩ := mem_B32_re (g 1).2
  obtain ⟨h2, f2⟩ := mem_B32_re (g 2).2
  obtain ⟨h3, f3⟩ := mem_B32_re (g 3).2
  rw [Fin.sum_univ_four] at hg
  simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Subfield.smul_def, smul_eq_mul] at hg
  rw [h0, h1, h2, h3] at hg
  set a0 := ((g 0 : E2)).re
  set a1 := ((g 1 : E2)).re
  set a2 := ((g 2 : E2)).re
  set a3 := ((g 3 : E2)).re
  have e : algebraMap K E2 a0 * 1 + algebraMap K E2 a1 * xE + algebraMap K E2 a2 * omega +
      algebraMap K E2 a3 * (xE * omega) =
      algebraMap K E2 (a0 + a1 * xK) + algebraMap K E2 (a2 + a3 * xK) * omega := by
    simp only [xE, map_add, map_mul]; ring
  rw [e] at hg
  have hre := congrArg QuadraticAlgebra.re hg
  have him := congrArg QuadraticAlgebra.im hg
  rw [QuadraticAlgebra.re_add, (re_im_alg_mul_omega _).1] at hre
  rw [QuadraticAlgebra.im_add, (re_im_alg_mul_omega _).2] at him
  simp only [add_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
  have hre' : a0 + a1 * xK = 0 := by simpa using hre
  have him' : a2 + a3 * xK = 0 := by simpa using him
  obtain ⟨z0, z1⟩ := eq_zero_of_add_mul_x f0 f1 hre'
  obtain ⟨z2, z3⟩ := eq_zero_of_add_mul_x f2 f3 him'
  have key : ∀ i : Fin 4, ((g i : E2)).re = 0 → g i = 0 := fun i hi ↦ by
    obtain ⟨hi', -⟩ := mem_B32_re (g i).2
    apply Subtype.ext
    rw [hi', hi, map_zero]; rfl
  intro i
  fin_cases i
  · exact key 0 z0
  · exact key 1 z1
  · exact key 2 z2
  · exact key 3 z3

/-- **FORMAT-HPQ2's basis** `b = (1, x, y, x·y)` of `E2` over `B32`. -/
noncomputable def bFmt : Basis (Fin 4) B32 E2 :=
  basisOfLinearIndependentOfCardEqFinrank linIndep_bvec (by rw [finrank_B32]; rfl)

/-- The four vectors of `bFmt`. -/
theorem bFmt_apply (i : Fin 4) : bFmt i = bvec i := by
  rw [bFmt, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **The coordinates** of `a0 + b0·x + a1·y + b1·x·y` are `(a0, b0, a1, b1)`. -/
theorem bFmt_repr (c : Fin 4 → B32) :
    bFmt.repr ((c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega)) =
      Finsupp.equivFunOnFinite.symm c := by
  have e : (c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega) =
      ∑ i, c i • bFmt i := by
    rw [Fin.sum_univ_four]
    simp only [bFmt_apply, bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Subfield.smul_def, smul_eq_mul, mul_one]
  refine Finsupp.ext fun i ↦ ?_
  rw [e, Basis.repr_sum_self]
  simp

/-- **`τ = bFmt.coord 0`** reads `a0`. -/
theorem bFmt_coord0 (c : Fin 4 → B32) :
    bFmt.coord 0 ((c 0 : E2) + (c 1 : E2) * xE + (c 2 : E2) * omega + (c 3 : E2) * (xE * omega)) = c 0 := by
  rw [Basis.coord_apply, bFmt_repr]; rfl

/-- Control: `x ∉ B32` (the vectors `1, x` are independent over `B32`). -/
theorem xE_not_mem : xE ∉ B32 := fun h ↦ xK_pow32_ne (by
  have := (mem_B32_re h).2
  simpa [xE] using this)

end Lvm6.Whir.PQ.BLD


end

/- New terminal proof interface for the 17-round version.
   Only the claim type is relaxed. The fraction, reading, packed polynomial,
   physical program, projection, opening and complete error hypotheses stay fixed. -/
namespace Lvm6.Whir.PQ.Unfolded
open Lvm6.Params17BS
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal

open LeanVM.Protocol
open scoped NNReal
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
def PinViol {n m ks : ℕ} {β : Type} (N : NamedIface E2 n m ks β) (g : Wd E2 n m)
    (s : Fin (ks + 1) → E2) (v : List E2) (W : Tup E2 m → E2) (σ : E2) : Prop :=
  ∀ D P, N.nm g s v = some (D, P) → W (N.rd D P) ≠ σ

abbrev Claim (WI : WtIface E2) := {m : ℕ} → WI.Wt m → Tup E2 m → E2

section
variable {WI : WtIface E2} (claim : Claim WI) (εmax : ℝ≥0∞)
/-- **N2's required shape (doom)**: the inner protocol, from a good sample and a doomed named fraction, ends in
a final claim the named fraction fails (each group `≤ εmax`; CN-B: 12 rounds of `2/q` by CN-A
`card_lineFoldBad_le`, the block fold `(H − 1 + r₀)/q`, the fixed-modulus reading). -/
def InnerASpec {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (h2 : ℕ) : Prop :=
  ∀ w σ s v, V.WOK w → Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ PinViol V.N (V.word (commits h₀)) s v (claim w) σ)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ V.N.adm b ∧
      ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) → ¬ V.N.ClF b D P) εmax)

/-- **N2's required shape (unconditional)**: on return of the inner protocol, outside its bad sets, a named
fraction satisfying the final claim reads to a tuple meeting the claim, for admitted weights (soundness for
fractions; guarded as the leader's `OpenSemS .fin`), and the final claim is admissible. -/
def InnerASpecU {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (h2 : ℕ) : Prop :=
  ∀ w σ s v (Nl : ℕ), Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      h₀.length = Nl)
    (fun b h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h2, wd0, Wc)) ∧
      Nl ≤ h₀.length ∧ V.N.adm b ∧ (V.WOK w → ∀ D P, V.N.nm (V.word (commits h₀)) s v = some (D, P) →
        V.N.ClF b D P → claim w (V.N.rd D P) = σ)) εmax)

/-- **The named last level's hypotheses** (N3; replaces `FinOKS`/`FinOKSMchg`): thresholds, the named array's
counts and the projection escape, the inner protocol's shapes, the MCHG query law, the projected quotient read
from the opened columns, and the leader's domain. -/
structure FinOKPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop where
  hTγ : V.Tγ ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  /-- The named-array theorem (deployed: crypto-notes Thm 1G + Thm 4 + Lemma 6 through `BridgePin`). -/
  hsmp : SmpCount V.N
  /-- The projection's escape. -/
  heγ : eSmpT E2 V.Tγ V.N.kg V.N.Nγ < 1
  heγT : eSmpT E2 V.Tγ V.N.kg V.N.Nγ ≤ εmax
  /-- The inner protocol (N2). -/
  hinner : InnerASpec (@claim) εmax V h
  hinnerU : InnerASpecU (@claim) εmax V h
  /-- The query group (MCHG positions, as `FinOKSMchg`). -/
  hc : 0 < mchgDrawC V.i
  hch : mchgDrawC V.i * h ≤ 128
  ht : V.t ≤ (V.kq + 1) * mchgDrawC V.i
  hpos_eq : V.pos = posE2 h (mchgDrawC V.i) (V.kq + 1) V.t hc ht
  hA : 2 ≤ V.N.Θ
  heq : eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 < 1
  heqT : eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 ≤ εmax
  hX : ∀ x, eTermθ V.Tq V.t (2 ^ h) V.N.Θ x ≤ eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 +
    mchgX (Function.update (fun _ => (0, 0)) V.i (x, 0))
  hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((V.N.Θ - 1 + (θ' V.i).1 : ℕ) : ℝ≥0∞) ^ V.t ≤
    mchgM θ' * ((V.N.Θ - 1 + (θ V.i).1 : ℕ) : ℝ≥0∞) ^ V.t
  /-- `pv` reads the projected quotient word at an opened column of commitment `V.i`. -/
  hcom : ∀ cs wd0 Wc, cs.length = V.i + 1 → cs[V.i]? = some (h, wd0, Wc) →
    ∀ s v b γ ps rows (r : Fin V.t), rows.length = V.t → rows.getD r.val [] = Wc (ps r).val →
      V.pv s v b γ ps rows r = V.N.qw (V.word cs) s v b γ (ps r)
  /-- The named array's domain is the leader's (`Deployed.domE`, `= ↑(domB h)` by N1's `domE_eq_domB`). -/
  hdom : ∀ j, V.N.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)

/-- **N3, the doom spec** (statement; replaces `finASpecS`): from a good sample and a doomed named fraction, the
named last level rejects, each group `≤ εmax`. Proof: `hinner`; the projection group (`SmpGood` gives
`GammaGood` outside `Nγ`); `finQryASpecθ_core` generalised to the response's agreement set (`< Θ` columns, else
`GammaGood` names a fraction with `ClF`, contradicting the inner protocol's post). -/
def FinASpecPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop :=
  FinOKPQ (@claim) εmax V → ∀ w σ s v, V.WOK w → Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s ∧ PinViol V.N (V.word (commits h₀)) s v (claim w) σ)
    (fun b _ ↦ b = false) εmax)

/-- **The named last level's facts for the extractor** (replaces `OpenSemS .fin`): the run splits into the
inner protocol (output `b`, with the soundness-for-fractions fact), the projection `γ` and the response `rv`;
`γ` is good, and the response agrees with the projected quotient word on at least `Θ` columns. -/
def FinSemPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (w : WI.Wt (0 + ℓ)) (σ : E2) (s : Fin (ks + 1) → E2)
    (v : List E2) (cs : List (ℕ × ℕ × Word)) (l : List Ev) : Prop :=
  ∃ b l₁ l₂, l = l₁ ++ l₂ ∧ (V.inner w σ s v).after l₁ = some (.ret b) ∧ V.N.adm b ∧
    (V.WOK w → ∀ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) → V.N.ClF b D P →
      claim w (V.N.rd D P) = σ) ∧
    ∃ γv rv l₃ l₄ l₅, l₂ = l₃ ++ (l₄ ++ l₅) ∧ (chalE2T.grpT V.Tγ V.N.kg).after l₃ = some (.ret γv) ∧
      (readFs chalE2T.toChalIface V.N.nr).after l₄ = some (.ret rv) ∧
      GammaGood V.N (V.word (cs.take (V.i + 1))) s v b (gv γv) ∧
      V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card

/-- **N3, the unconditional spec** (statement; replaces `ladASpecUS .fin`): on acceptance, `FinSemPQ`. -/
def FinASpecUPQ {h ℓ ks : ℕ} (V : FinPQ WI (2 ^ h) ℓ ks) : Prop :=
  FinOKPQ (@claim) εmax V → ∀ w σ s v (Nl : ℕ), Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
      h₀.length = Nl ∧ SmpGood V.N (V.word (commits h₀)) s)
    (fun b h₀ ↦ b = true → FinSemPQ (@claim) V w σ s v (commits h₀) (h₀.drop Nl)) εmax)
def FinSemRead {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) : Prop :=
  ∀ w σ s v cs l, V.WOK w → FinSemPQ (@claim) V w σ s v cs l →
    ∃ b γv rv, V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
        (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card ∧
      ∀ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv)) →
      S.card = V.N.Θ → ∃ D P, V.N.nm (V.word (cs.take (V.i + 1))) s v = some (D, P) ∧ D.Monic ∧
        claim w (V.N.rd D P) = σ ∧
        (∃ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, χ ≠ 0) ∧
        ∀ χ ∈ V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S, IsMul χ D P
theorem finSemRead {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) : FinSemRead (@claim) V := by
  intro w σ s v cs l hw hF
  obtain ⟨b, l₁, l₂, -, -, -, hsound, γv, rv, l₃, l₄, l₅, -, -, -, hgood, hΘ⟩ := hF
  refine ⟨b, γv, rv, hΘ, fun S hS hc ↦ ?_⟩
  obtain ⟨D, P, hnm, -, hcl, hk, hmul⟩ := hgood rv S hS hc
  exact ⟨D, P, hnm, (V.N.nm_bd _ _ _ D P hnm).1, hsound hw D P hnm hcl, hk, hmul⟩

end
section P78

variable {WI : WtIface E2} {εmax : ℝ≥0∞} {h ℓ ks : ℕ}
variable {claim : Claim WI}
/-- Proof helper: the leader's final-level interface carrying the named level's domain and query positions, with
the constant final polynomial `R` (the response). -/
noncomputable def fvPQ (V : FinPQ WI (2 ^ h) ℓ ks) (hok : FinOKPQ (@claim) εmax V) (R : E2[X]) :
    FinIface E2 (2 ^ h) where
  dom := V.N.dom
  d := R.natDegree
  nf := 0
  fpoly := fun _ _ ↦ R
  fdeg := fun _ _ ↦ le_rfl
  kq := V.kq
  t := V.t
  pos := V.pos
  card_pos S := by
    classical
    rw [hok.hpos_eq]
    convert card_posE2 hok.hc hok.hch hok.ht S using 2

/-- Proof helper: the leader's agreement of a scalar polynomial with a one-lane word is `agreeSet`. -/
theorem agree_eq_agreeSet {n : ℕ} (dom : Fin n ↪ E2) (R : E2[X]) (q : Fin n → E2) :
    agree dom (fun _ : Fin 0 → Bool ↦ R) (fun _ ↦ q) = agreeSet dom R q := by
  ext x
  rw [mem_agree0]
  simp [agreeSet]

/-- Proof helper: an agreement set of at least `Θ` columns contains a `Θ`-subset, so a good projection names a
fraction meeting the final claim. -/
theorem gammaGood_name {n m : ℕ} {β : Type} (N : NamedIface E2 n m ks β) (g : Wd E2 n m) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : β) (γ : Fin (N.kg + 1) → E2) (rv : List E2) (hG : GammaGood N g s v b γ)
    (hΘ : N.Θ ≤ (agreeSet N.dom (N.Resp rv) (N.qw g s v b γ)).card) :
    ∃ D P, N.nm g s v = some (D, P) ∧ N.ClF b D P := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hΘ
  obtain ⟨D, P, hnm, -, hcl, -⟩ := hG rv S hS hcard
  exact ⟨D, P, hnm, hcl⟩


open Classical in
/-- Proof helper: the terminal's query stage, on the leader's `finQryASpecθ_core`. From the commitment invariant,
on acceptance the response agrees with the projected quotient word on at least `Θ` columns. -/
noncomputable def termQry (V : FinPQ WI (2 ^ h) ℓ ks) (hok : FinOKPQ (@claim) εmax V) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : V.β) (γ : Fin (V.N.kg + 1) → E2) (rv : List E2) (Pre : List Ev → Prop)
    (hpre : ∀ h₀, Pre h₀ → (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
    (Post : Bool → List Ev → Prop)
    (hPost : ∀ h₀ l, Pre h₀ → commits l = [] →
      V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (commits h₀)) s v b γ)).card →
      Post true (h₀ ++ l)) :
    ASpecFam (chalE2T.grpT V.Tq V.kq >>= fun qv ↦
      queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k : ℕ)) >>= fun rows ↦
      if ∀ k, V.pv s v b γ (V.pos (gv qv)) rows k = (V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
        pure true
      else VerifierProgram.fail) Pre Post εmax :=
  finQryASpecθ_core (fvPQ V hok (V.N.Resp rv)) V.i V.Tq (mchgDrawC V.i) hok.hTq hok.hc hok.hch hok.ht rfl
    hok.hpos_eq (V.pv s v b γ) (fun _ ↦ V.N.Resp rv) (fun cs _ ↦ V.N.qw (V.word cs) s v b γ) V.N.Θ hok.hA
    (pure true) ⟨true, rfl⟩ Pre
    (fun h₀ hp ↦ by
      obtain ⟨hl, wd0, Wc, hc0⟩ := hpre h₀ hp
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ hok.hcom (commits h₀) wd0 Wc hl hc0 s v b γ ps rows r hr heq⟩)
    Post
    (fun h₀ b' l hp hret hcm hag ↦ by
      cases hret
      exact hPost h₀ l hp hcm (by rwa [← agree_eq_agreeSet]))
    εmax hok.heqT hok.hX hok.hM1

open Classical in
/-- Proof helper: the projection group's escape from a good sample (`SmpGood` at an admissible final claim). -/
theorem grpTE_gamma_le (V : FinPQ WI (2 ^ h) ℓ ks) (g : Wd E2 (2 ^ h) (0 + ℓ)) (s : Fin (ks + 1) → E2)
    (v : List E2) (b : V.β) (hs : SmpGood V.N g s) (hb : V.N.adm b) (Q : Prop) (hQ : Q) :
    grpTE E2 V.Tγ V.N.kg (fun u ↦ ¬ (Q ∧ GammaGood V.N g s v b u)) ≤ eSmpT E2 V.Tγ V.N.kg V.N.Nγ := by
  refine le_trans (grpTE_mono E2 (Q := fun u ↦ ¬ GammaGood V.N g s v b u) fun u hu hg ↦ hu ⟨hQ, hg⟩) ?_
  rw [grpTE_eq]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right (hs v b hb) _)

variable (εmax) in
/-- **P7, N3's doom spec**: from a good sample and a doomed named fraction, the named last level rejects. -/
theorem finASpecPQ (V : FinPQ WI (2 ^ h) ℓ ks) : FinASpecPQ (@claim) εmax V := by
  intro hok w σ s v hw
  obtain ⟨Sin⟩ := hok.hinner w σ s v hw
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  refine ⟨Sin.bind' fun b ↦ ?_⟩
  let Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧ SmpGood V.N (V.word cs) s ∧ V.N.adm b ∧
    ∀ D P, V.N.nm (V.word cs) s v = some (D, P) → ¬ V.N.ClF b D P
  unfold termPQ
  refine (ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv (fun u cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2.1 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).bind' fun γv ↦ ?_
  let Inv' : List (ℕ × ℕ × Word) → Prop := fun cs ↦ Inv cs ∧ GammaGood V.N (V.word cs) s v b (gv γv)
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv := Inv') (T := 0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun rv ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv' εmax 0)).bind' fun _ ↦ ?_
  exact termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv' (commits h₀)) (fun _ hp ↦ ⟨hp.1.1, hp.1.2.1⟩)
    (fun b' _ ↦ b' = false) (fun h₀ _ hp _ hag ↦ by
      obtain ⟨D, P, hnm, hcl⟩ := gammaGood_name V.N _ s v b (gv γv) rv hp.2 hag
      exact absurd hcl (hp.1.2.2.2.2 D P hnm))

variable (εmax) in
/-- **P8, N3's unconditional spec**: on acceptance, the run splits into the inner protocol, a good projection and
a response agreeing with the projected quotient word on at least `Θ` columns (`FinSemPQ`). -/
theorem finASpecUPQ (V : FinPQ WI (2 ^ h) ℓ ks) : FinASpecUPQ (@claim) εmax V := by
  intro hok w σ s v Nl
  obtain ⟨Sin⟩ := hok.hinnerU w σ s v Nl
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  let Sm : List Ev → Prop := fun h₀ ↦ V.i + 1 ≤ (commits h₀).length ∧
    SmpGood V.N (V.word ((commits h₀).take (V.i + 1))) s
  have hSm : ∀ h₀ l, Sm h₀ → Sm (h₀ ++ l) := fun h₀ l hj ↦
    ⟨le_commits_append hj.1 l, by simp only [take_commits_append hj.1 l]; exact hj.2⟩
  refine ⟨(((Sin.runRec Nl).frameAll Sm hSm).mono (fun h₀ hp ↦ ⟨⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.1⟩,
    le_of_eq hp.1.symm, by rw [List.take_of_length_le (le_of_eq hp.1)]; exact hp.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun b ↦ ASpecFam.atLen fun N₁ ↦ ?_⟩
  let J1 : List Ev → Prop := fun h₀ ↦ Sm h₀ ∧ RunAt (V.inner w σ s v) Nl N₁ b h₀ ∧ V.N.adm b ∧
    (V.WOK w → ∀ D P, V.N.nm (V.word ((commits h₀).take (V.i + 1))) s v = some (D, P) → V.N.ClF b D P →
      claim w (V.N.rd D P) = σ)
  have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦
    ⟨hSm h₀ l hj.1, hj.2.1.append l, hj.2.2.1, by simp only [take_commits_append hj.1.1 l]; exact hj.2.2.2⟩
  let Inv1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧ SmpGood V.N (V.word cs) s ∧ V.N.adm b
  unfold termPQ
  refine ((((ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv1 (fun u cs ↦ Inv1 cs ∧ GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).runRec N₁).frameAll J1 hJ1).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hl, hc, -, hadm, hsnd⟩, hrun⟩, hsm⟩, hN⟩ := hp
      have ht : (commits h₀).take (V.i + 1) = commits h₀ := List.take_of_length_le (le_of_eq hl)
      refine ⟨⟨⟨hl, hc, ?_, hadm⟩, hN⟩, hsm, hN ▸ hrun, hadm, ?_⟩
      · have := hsm.2; rwa [ht] at this
      · rw [ht]; exact hsnd)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun γv ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2 : List Ev → Prop := fun h₀ ↦ J1 h₀ ∧ RunAt (chalE2T.grpT V.Tγ V.N.kg) N₁ N₂ γv h₀ ∧
    GammaGood V.N (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv)
  have hJ2 : ∀ h₀ l, J2 h₀ → J2 (h₀ ++ l) := fun h₀ l hj ↦
    ⟨hJ1 h₀ l hj.1, hj.2.1.append l, by simp only [take_commits_append hj.1.1.1 l]; exact hj.2.2⟩
  let Inv2 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = V.i + 1 ∧
    ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)
  refine ((((ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv := Inv2) (T := 0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).runRec N₂).frameAll J2 hJ2).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hI, hgg⟩, hrun⟩, hj1⟩, hN⟩ := hp
      have ht : (commits h₀).take (V.i + 1) = commits h₀ := List.take_of_length_le (le_of_eq hI.1)
      exact ⟨⟨⟨hI.1, hI.2.1⟩, hN⟩, hj1, hN ▸ hrun, by rw [ht]; exact hgg⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun rv ↦ ASpecFam.atLen fun N₃ ↦ ?_
  let J3 : List Ev → Prop := fun h₀ ↦ J2 h₀ ∧ RunAt (readFs chalE2 V.N.nr) N₂ N₃ rv h₀
  have hJ3 : ∀ h₀ l, J3 h₀ → J3 (h₀ ++ l) := fun h₀ l hj ↦ ⟨hJ2 h₀ l hj.1, hj.2.append l⟩
  let PostR : Bool → List Ev → Prop := fun b' h₀ ↦ b' = true →
    V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv)
      (V.N.qw (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv))).card
  have Rem := (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv2 εmax 0)).bind' fun _ ↦
      termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv2 (commits h₀)) (fun _ hp ↦ hp) PostR
        (fun h₀ l hp hcm hag _ ↦ by
          simp only [VerifierProgram.commits_app, hcm, List.append_nil, List.take_of_length_le (le_of_eq hp.1)]
          exact hag)
  refine (Rem.frameAll J3 hJ3).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨hI, hrun⟩, hj2⟩, hN⟩ := hp
      exact ⟨hI, hj2, hN ▸ hrun⟩)
    (fun b' h₀ hp hbt ↦ ?_) le_rfl
  obtain ⟨hag, ⟨⟨⟨-, hr1, hadm, hsnd⟩, hr2, hgg⟩, hr3⟩⟩ := hp
  obtain ⟨e1, a1⟩ := split_runs hr1
  obtain ⟨e2, a2⟩ := split_runs hr2
  obtain ⟨e3, a3⟩ := split_runs hr3
  exact ⟨b, _, _, e1, a1, hadm, hsnd, γv, rv, _, _, _, by rw [← e3]; exact e2, a2, a3, hgg, hag hbt⟩

end P78

end Lvm6.Whir.PQ.Unfolded

/- Keep 32 packed E2 lanes for the named fraction and extractor. Interpret the
   terminal claim on 4 independent B32 components of each polynomial. -/
namespace Lvm6.Whir.PQ.Unfolded
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.PQFields BLD CNPD
open LeanVM.Protocol.Whir Lvm6.Subfield32.Deployed
open scoped Classical
noncomputable section
variable {m : ℕ}
abbrev Rows (m : ℕ) := ((Fin m → Bool) × Fin 4) → B32[X]
def rowIndex (i : (Fin m → Bool) × Fin 4) : ℕ := 4 * bitsToNat i.1 + i.2.val

theorem rowIndex_lt (i : (Fin m → Bool) × Fin 4) : rowIndex i < 2^(m+2) := by
  have h := bitsToNat_lt i.1
  rw [pow_add]
  unfold rowIndex
  omega

theorem rowIndex_inj : Function.Injective (rowIndex (m:=m)) := by
  intro i j h
  unfold rowIndex at h
  have he : bitsToNat i.1 = bitsToNat j.1 := by omega
  apply Prod.ext
  · funext l
    rw [← testBit_bitsToNat i.1 l, he, testBit_bitsToNat]
  · apply Fin.ext; omega

def bits (n v : ℕ) : List E2 :=
  (List.range n).map fun k => if v.testBit k then 1 else 0

def rowClaim (Φ : List E2 → E2) (Q : Rows m) : E2 :=
  ∑ i, ∑ c : Fin 10 → Bool,
    Φ (bits (m+2) (rowIndex i) ++ bl c) *
      Lvm6.Subfield32.Deployed.lowMsgF 10 ((Q i).map (algebraMap B32 E2)) c

def unpackClaim (w : WtE.Wt m) (U : Tup E2 m) : E2 :=
  rowClaim w.2 (coordTuple bFmt U)

theorem unpack_lift (w : WtE.Wt m) (Q : Rows m) :
    unpackClaim w (liftT bFmt Q) = rowClaim w.2 Q := by
  rw [unpackClaim, coordTuple_liftT]

theorem recover_all (Q : Rows m) (f : Rows m → E2) :
    f (coordTuple bFmt (liftT bFmt Q)) = f Q := by rw [coordTuple_liftT]

theorem exact_shape : Fintype.card ((Fin 5 → Bool) × Fin 4) = 128 ∧
    Fintype.card (Fin 10 → Bool) = 1024 ∧ 128 * 1024 = 2^17 ∧
    32 * 2 = 64 ∧ 560 = 16 * 35 ∧ 592 = 16 * 37 := by
  simp [Fintype.card_fun]

end
end Lvm6.Whir.PQ.Unfolded

namespace Lvm6.Whir.PQ.Unfolded
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.PQFields BLD CNPD CNPD2
open Lvm6.Subfield32.Deployed
open scoped ENNReal Classical
noncomputable section
def projected : Claim WtE := fun {_} w U => unpackClaim w U

theorem P7 (eps : ℝ≥0∞) (V : FinPQ WtE (2^22) 5 303) :
    FinASpecPQ (@projected) eps V := finASpecPQ eps V
theorem P8 (eps : ℝ≥0∞) (V : FinPQ WtE (2^22) 5 303) :
    FinASpecUPQ (@projected) eps V := finASpecUPQ eps V
theorem P12 (V : FinPQ WtE (2^22) 5 303) :
    FinSemRead (@projected) V := finSemRead (@projected) V

-- One field multiplication and one tau extract each independent B32 component.
def dualize : E2 →ₗ[B32] (E2 →ₗ[B32] B32) where
  toFun d := (tau bFmt).comp (LinearMap.mul B32 E2 d)
  map_add' a b := by
    apply LinearMap.ext; intro e
    change tau bFmt ((a + b) * e) = tau bFmt (a * e) + tau bFmt (b * e)
    rw [add_mul, map_add]
  map_smul' a b := by
    apply LinearMap.ext; intro e
    change tau bFmt ((a • b) * e) = a • tau bFmt (b * e)
    rw [smul_mul_assoc, map_smul]

theorem dualize_inj : Function.Injective dualize := by
  intro a b he
  apply sub_eq_zero.mp
  apply tau_nondeg bFmt
  intro e
  have h := congrArg (fun f : E2 →ₗ[B32] B32 => f e) he
  change tau bFmt (a * e) = tau bFmt (b * e) at h
  rw [sub_mul, map_sub, h, sub_self]

theorem unpack_muls : ∃ d : Fin 4 → E2, ∀ i e, tau bFmt (d i * e) = bFmt.coord i e := by
  have hs : Function.Surjective dualize := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := dualize)
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp dualize_inj
  choose d hd using fun i : Fin 4 => show ∃ x : E2, dualize x = bFmt.coord i from hs (bFmt.coord i)
  exact ⟨d, fun i e => congrArg (fun f : E2 →ₗ[B32] B32 => f e) (hd i)⟩


def unpackB32 {m : ℕ} : Tup E2 m →ₗ[B32] Rows m where
  toFun := coordTuple bFmt
  map_add' U V := by
    funext i
    apply Polynomial.ext
    intro k
    simp only [coordTuple, coeff_coordPoly, Pi.add_apply, coeff_add, map_add, Finsupp.add_apply]
  map_smul' a U := by
    funext i
    apply Polynomial.ext
    intro k
    simp only [coordTuple, coeff_coordPoly, Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply, map_smul,
      Finsupp.smul_apply, RingHom.id_apply]

theorem unpackB32_lift {m : ℕ} (Q : Rows m) :
    unpackB32 (liftT bFmt Q) = Q := coordTuple_liftT bFmt Q

theorem lift_unpackB32 {m : ℕ} (U : Tup E2 m) :
    liftT bFmt (unpackB32 U) = U := liftT_coordTuple bFmt U

def packedClaim (f : Rows 5 →ₗ[B32] E2) : Tup E2 5 →ₗ[B32] E2 :=
  f.comp unpackB32

theorem packedClaim_lift (f : Rows 5 →ₗ[B32] E2) (Q : Rows 5) :
    packedClaim f (liftT bFmt Q) = f Q := by
  rw [packedClaim, LinearMap.comp_apply, unpackB32_lift]


end
end Lvm6.Whir.PQ.Unfolded

namespace Lvm6.Whir.PQ.Unfolded
end Lvm6.Whir.PQ.Unfolded

section
namespace Lvm6.Whir.PQ.TermP1
open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ.CNPD
open LeanVM.Protocol.Compile
open scoped ENNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 32000
abbrev Row128 := Wide.Row128
abbrev rowD := Wide.p1
noncomputable abbrev shortD := Wide.shortD 152
structure FClaim (c' : ℕ) : Type 1 where
  R : Type
  [acg : AddCommGroup R]
  [modB : Module B32 R]
  [modX : Module (Polynomial B32) R]
  [tower : IsScalarTower B32 (Polynomial B32) R]
  [fin : Finite R]
  gap : Gap B32 R c'
  ψ' : Row128 → R
  v' : R

attribute [instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin


noncomputable def liftV (b : Module.Basis (Fin 4) B32 E2) (χ : Vec B32 Row128) :
    Polynomial E2 × Tup E2 (0 + 5) :=
  (χ.1.map (algebraMap B32 E2), liftT b χ.2)

noncomputable def y1 (o : OutD) (i : Row128) : E2 :=
  eqAt (o.rs.take 7) (Unfolded.rowIndex i)
noncomputable def y2 (o : OutD) (u : Fin 16) : E2 := eqAt ((o.rs.drop 7).take 4) u
noncomputable def MuD (_b : Module.Basis (Fin 4) B32 E2) (o : OutD) (i : Row128) : B32[X] :=
  aeval W4B (gPre (zeta' o) (y1 o i))
variable (b : Module.Basis (Fin 4) B32 E2)
def ClFD (o : OutD) (D : E2[X]) (P : Tup E2 (0 + 5)) : Prop :=
  ∃ χ : Vec B32 Row128, liftV b χ = (D, P) ∧
    defect (R := FoldMod splitD (zeta' o)) (fun i ↦ Ideal.Quotient.mk _ (MuD b o i)) (vD o) χ = 0

noncomputable def xp6 (c : ℕ) (z : E2) : E2 :=
  ∏ k ∈ range 6, if c.testBit k then Pk k z else 1
noncomputable def hAt17 (h : List E2) (z : E2) : E2 :=
  ∑ c ∈ range 35, h.getD c 0 * xp6 c z
def midProd (rs : List E2) : E2 := ∏ i ∈ range 4, rs.getD (7+i) 0
noncomputable def implied (rs h V : List E2) (z : E2) : E2 :=
  (hAt17 h z + ∑ u ∈ range 15, eqAt ((rs.drop 7).take 4) u * V.getD u 0) / midProd rs
noncomputable def wTil17 (Φ : List E2 → E2) (rs : List E2) : E2 :=
  ∑ i ∈ range (2^17), eqAt rs i * Φ (Unfolded.bits 17 i)
noncomputable def wTil11 (Φ : List E2 → E2) (rs : List E2) (c : ℕ) : E2 :=
  ∑ a ∈ range (2^11), eqAt rs a * Φ (Unfolded.bits 17 (a + 2^11 * c))
noncomputable def innerD (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (σ : E2)
    (_s : Fin (303 + 1) → E2) (_v : List E2) : VerifierProgram OutD :=
  roundsD 11 (σ, []) >>= fun st ↦
  readFs chalE2T.toChalIface 35 >>= fun h ↦
  VerifierProgram.require
    (st.1 = ∑ c ∈ range 35, wTil11 w.2 st.2 c * h.getD c 0) >>= fun _ ↦
  chalE2T.grpT (2 ^ 58) 0 >>= fun zv ↦
  VerifierProgram.require ((gv (k := 1) zv 0).im ≠ 0) >>= fun _ ↦
  readFs chalE2T.toChalIface 15 >>= fun V ↦
  VerifierProgram.require (midProd st.2 ≠ 0) >>= fun _ ↦
  pure ⟨st.2, h, gv (k := 1) zv 0, V ++ [implied st.2 h V (gv (k := 1) zv 0)]⟩

def ixi (l : Fin 152) : Fin (303 + 1) := ⟨2 * l, by omega⟩


def ixa (l : Fin 152) : Fin (303 + 1) := ⟨2 * l + 1, by omega⟩


@[irreducible] def smpOKD (s : Fin (303 + 1) → E2) : Bool := decide (∀ l : Fin 152, (s (ixi l)).im ≠ 0)


noncomputable def gen0 : (GensD : Finset E2) := ⟨omega, mem_GensD.2 (by rw [omega_im]; exact one_ne_zero)⟩




noncomputable def coinD (s : Fin (303 + 1) → E2) : (shortD b).Coins := fun l ↦
  (if h : (s (ixi l)).im ≠ 0 then ⟨s (ixi l), mem_GensD.2 h⟩ else gen0, s (ixa l))


noncomputable def ansD (s : Fin (303 + 1) → E2) (v : List E2) : (shortD b).Mod (coinD b s) :=
  Module.AEval.of B32 (Fin 152 → E2) _ fun t ↦ v.getD t 0



theorem zeta'_im {o : OutD} (h : admD o) : (zeta' o).im ≠ 0 := by
  have hc : cE ≠ 0 := by
    rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)
  have hre : cE = algebraMap K E2 cE.re := eq_algebraMap_of_im (im_of_mem_B32 (cB 4).2)
  have hre0 : cE.re ≠ 0 := by
    intro h0; rw [h0, map_zero] at hre; exact hc hre
  rw [zeta', hre, ← Algebra.smul_def, QuadraticAlgebra.im_smul, smul_eq_mul]
  exact mul_ne_zero hre0 h


noncomputable def fcD (bo : OutD) (ha : admD bo) : FClaim rowD.c' where
  R := FoldMod splitD (zeta' bo)
  gap := P18.bf_gap splitD (zeta'_im ha)
  ψ' i := Ideal.Quotient.mk _ (MuD b bo i)
  v' := vD bo




noncomputable def tau : E2 →ₗ[B32] B32 := b.coord 0


noncomputable def Nz (z : E2) : E2[X] := W4B.map (algebraMap B32 E2) - C z

theorem natDegree_W4map : (W4B.map (algebraMap B32 E2)).natDegree = 16 := by
  rw [natDegree_map, W4B, natDegree_vanB]; norm_num

theorem W4B_monic : W4B.Monic := vanB_monic 4

theorem Nz_monic (z : E2) : (Nz z).Monic := by
  refine Monic.sub_of_left (W4B_monic.map _) (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (W4B_monic.map _).ne_zero, natDegree_W4map]; norm_num

theorem natDegree_Nz (z : E2) : (Nz z).natDegree = 16 := by
  rw [Nz, natDegree_sub_C, natDegree_W4map]


theorem Nz_dvd (z : E2) (G : B32[X]) :
    Nz z ∣ (aeval W4B G).map (algebraMap B32 E2) - C (aeval z G) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := G.map (algebraMap B32 E2))
  refine ⟨q.comp (W4B.map (algebraMap B32 E2)), ?_⟩
  rw [← comp_eq_aeval, Polynomial.map_comp, ← eval_map_algebraMap]
  calc (G.map (algebraMap B32 E2)).comp (W4B.map (algebraMap B32 E2)) -
        C ((G.map (algebraMap B32 E2)).eval z)
      = (G.map (algebraMap B32 E2) - C ((G.map (algebraMap B32 E2)).eval z)).comp
          (W4B.map (algebraMap B32 E2)) := by rw [sub_comp, C_comp]
    _ = Nz z * q.comp (W4B.map (algebraMap B32 E2)) := by
        rw [hq, mul_comp, sub_comp, X_comp, C_comp]; rfl


noncomputable def lamT (z : E2) (g0 : E2[X]) : B32[X] →ₗ[B32] E2 where
  toFun p := cE * ((g0 * p.map (algebraMap B32 E2)) %ₘ Nz z).coeff 15
  map_add' p q := by rw [Polynomial.map_add, mul_add, add_modByMonic, coeff_add, mul_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, RingHom.id_apply, Algebra.smul_def,
      show g0 * (C (algebraMap B32 E2 c) * p.map (algebraMap B32 E2)) =
        algebraMap B32 E2 c • (g0 * p.map (algebraMap B32 E2)) by rw [smul_eq_C_mul]; ring,
      smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring

theorem lamT_eq_zero (z : E2) (g0 : E2[X]) {p : B32[X]} (h : Nz z ∣ p.map (algebraMap B32 E2)) :
    lamT z g0 p = 0 := by
  show cE * _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (Nz_monic z)).2 (dvd_mul_of_dvd_right h _), coeff_zero, mul_zero]

theorem lamT_ideal (z : E2) (g0 : E2[X]) {p : B32[X]}
    (hp : p ∈ Ideal.span {aeval splitD.sg (minpoly B32 z)}) : lamT z g0 p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  refine lamT_eq_zero z g0 ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

theorem lamT_congr {z : E2} {g0 : E2[X]} {p q : B32[X]}
    (h : (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 z)}) p) = Ideal.Quotient.mk _ q) :
    lamT z g0 p = lamT z g0 q := by
  rw [Ideal.Quotient.eq] at h
  have := lamT_ideal z g0 h
  rwa [map_sub, sub_eq_zero] at this


noncomputable def lamQ (z : E2) (g0 : E2[X]) : FoldMod splitD z →ₗ[B32] E2 where
  toFun m := lamT z g0 (Quotient.out m)
  map_add' m m' := by
    rw [← map_add]
    exact lamT_congr (by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out])
  map_smul' c m := by
    rw [RingHom.id_apply, ← map_smul]
    refine lamT_congr ?_
    rw [Ideal.Quotient.mk_out, ← Ideal.Quotient.mkₐ_eq_mk B32, map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_out]

theorem lamQ_mk (z : E2) (g0 : E2[X]) (p : B32[X]) :
    lamQ z g0 (Ideal.Quotient.mk _ p) = lamT z g0 p :=
  lamT_congr (Ideal.Quotient.mk_out _)


noncomputable def rfun (γ : Fin (167 + 1) → E2) : (Fin 152 → E2) →ₗ[B32] E2 where
  toFun m := ∑ t : Fin 152, γ ⟨t, by omega⟩ * m t
  map_add' m m' := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c m := by simp only [Pi.smul_apply, mul_smul_comm, ← smul_sum, RingHom.id_apply]


noncomputable def gam0 (γ : Fin (167 + 1) → E2) : E2[X] :=
  ∑ u : Fin 16, C (γ ⟨152 + u, by omega⟩) * (novelB u).map (algebraMap B32 E2)


noncomputable def genc (o : (shortD b).Coins) (bo : OutD) (γ : Fin (167 + 1) → E2) :
    ((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row128) → B32) →ₗ[B32]
      Fin 1 → B32 :=
  LinearMap.pi fun _ ↦ tau b ∘ₗ
    (rfun γ ∘ₗ (Module.AEval.of B32 (Fin 152 → E2) fun l ↦ (o l).1.1).symm.toLinearMap ∘ₗ
        LinearMap.fst B32 _ _ + lamQ (zeta' bo) (gam0 γ) ∘ₗ LinearMap.snd B32 _ _) ∘ₗ
      LinearMap.fst B32 _ _




theorem sum_testBit : ∀ (k c : ℕ), c < 2 ^ k → ∑ i ∈ range k, (if c.testBit i then 2 ^ i else 0) = c
  | 0, c, hc => by simp at hc; simp [hc]
  | k + 1, c, hc => by
    rw [sum_range_succ', Nat.testBit_zero]
    have ih := sum_testBit k (c / 2) (by rw [pow_succ] at hc; omega)
    have e : ∀ i ∈ range k, (if c.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (if (c / 2).testBit i then 2 ^ i else 0) := fun i _ ↦ by
      rw [Nat.testBit_succ]; split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, ih]
    have := Nat.div_add_mod c 2
    split_ifs with h <;> simp at h <;> omega


noncomputable def novel8 (c : ℕ) : B32[X] := ∏ i ∈ range 10, if c.testBit i then WhB i else 1

theorem natDegree_novel8_le {c : ℕ} (hc : c < 2 ^ 10) : (novel8 c).natDegree ≤ c := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ range 10, (if c.testBit i then WhB i else 1).natDegree ≤
      if c.testBit i then 2 ^ i else 0 := fun i _ ↦ by
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (natDegree_vanB i).le
    · simp
  exact (sum_le_sum this).trans (sum_testBit 10 c hc).le


noncomputable def codeAt (rv : List E2) (c : ℕ) : ℕ :=
  if c % 2 = 0 then (rv.getD (c / 2) 0).re.toBitVec.toNat % 2 ^ 32
  else (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ 32 % 2 ^ 32


noncomputable def respB (rv : List E2) : B32[X] := ∑ c ∈ range 545, C (ptB (codeAt rv c)) * novel8 c

theorem respB_degree (rv : List E2) : (respB rv).degree < 545 := by
  have : (respB rv).natDegree ≤ 544 := natDegree_sum_le_of_forall_le _ _ fun c hc ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novel8_le (by simp at hc; omega)).trans (by simp at hc; omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (544 : ℕ) < 545))


noncomputable def respG (rv : List E2) : Fin 1 → degreeLT B32 545 :=
  fun _ ↦ ⟨respB rv, mem_degreeLT.2 (respB_degree rv)⟩


noncomputable def RespD (rv : List E2) : E2[X] := (respB rv).map (algebraMap B32 E2)



theorem domB32_bijective : Function.Bijective (domB 32 le_rfl) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨domB_injective 32 le_rfl, by simp [card_B32]⟩


noncomputable def codeB (b : B32) : ℕ := ((Equiv.ofBijective _ domB32_bijective).symm b : ℕ)

theorem codeB_lt (b : B32) : codeB b < 2 ^ 32 := ((Equiv.ofBijective _ domB32_bijective).symm b).isLt

theorem ptB_codeB (b : B32) : ptB (codeB b) = b := by
  have e : (⟨codeB b % 2 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ 32)) =
      (Equiv.ofBijective _ domB32_bijective).symm b := Fin.ext (Nat.mod_eq_of_lt (codeB_lt b))
  rw [ptB, e]
  exact Equiv.ofBijective_apply_symm_apply _ domB32_bijective b


noncomputable def wordsOf (g : ℕ → B32) : List E2 :=
  List.ofFn fun k : Fin 273 ↦ (⟨K.ofBits (codeB (g (2 * k)) + 2 ^ 32 * codeB (g (2 * k + 1))), 0⟩ : E2)

theorem codeAt_wordsOf (g : ℕ → B32) {c : ℕ} (hc : c < 546) : codeAt (wordsOf g) c = codeB (g c) := by
  have hk : c / 2 < 273 := by omega
  have hw : (wordsOf g).getD (c / 2) 0 =
      (⟨K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1))), 0⟩ : E2) := by
    rw [wordsOf, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  have h0 := codeB_lt (g (2 * (c / 2)))
  have h1 := codeB_lt (g (2 * (c / 2) + 1))
  have hn : (K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)))).toBitVec.toNat =
      codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)) := by
    rw [K.ofBits, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [codeAt, hw]
  dsimp only
  rw [hn]
  split_ifs with h
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, show 2 * (c / 2) = c by omega]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1,
      show 2 * (c / 2) + 1 = c by omega]


theorem respD_wordsOf (g : ℕ → B32) :
    RespD (wordsOf g) = (∑ c ∈ range 545, C (g c) * novel8 c).map (algebraMap B32 E2) := by
  rw [RespD, respB]
  refine congrArg (Polynomial.map _) (sum_congr rfl fun c hc ↦ ?_)
  rw [codeAt_wordsOf g (by have := mem_range.1 hc; omega), ptB_codeB]




noncomputable def psD (bo : OutD) : Row128 → FoldMod splitD (zeta' bo) :=
  fun i ↦ Ideal.Quotient.mk _ (MuD b bo i)


noncomputable def qwD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (x : Fin (2 ^ 22)) : E2 :=
  ((genc b (coinD b s) bo γ (ProjQuotientTest.word (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) x) 0 : B32) : E2)


theorem qwD_col (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (x : Fin (2 ^ 22)) :
    qwD b g s v bo γ x = qwD b (fun u _ ↦ g u x) s v bo γ x := by
  unfold qwD
  have e : rereadU b g x = rereadU b (fun u _ ↦ g u x) x := rfl
  simp only [ProjQuotientTest.word, e]

open Classical in

def GoodPhi (g : Wd E2 (2 ^ 22) (0 + 5)) (o : (shortD b).Coins) (v : (shortD b).Mod o)
    (φs : Option (Vec B32 Row128)) : Prop :=
  (∀ φ ∈ φs, Cand rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B32 R'] [Module B32[X] R'] [IsScalarTower B32 B32[X] R']
      [Finite R'], Gap B32 R' rowD.c' → ∀ (ψ' : Row128 → R') (v' : R'),
      PolyMultLevels.Pr (fun γ : ((shortD b).Mod o × R') × ((∅ : Finset Row128) → B32) →ₗ[B32]
          Fin rowD.s → B32 ↦
        ¬ Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
          ((shortD b).psi o) v ψ' v' φs γ) ≤ dy rowD.tγ

open Classical in

noncomputable def nmD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) :
    Option (E2[X] × Tup E2 (0 + 5)) :=
  if h : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs then
    (h.choose.filter fun φ ↦ decide (nrm rowD.d φ ≤ rowD.r₀)).map (liftV b)
  else none


noncomputable def kerD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (_γ : Fin (167 + 1) → E2) (S : Finset (Fin (2 ^ 22))) : Set (E2[X] × Tup E2 (0 + 5)) :=
  liftV b '' (NS rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) S : Set (Vec B32 Row128))

theorem nmD_some {g : Wd E2 (2 ^ 22) (0 + 5)} {s : Fin (303 + 1) → E2} {v : List E2} {D : E2[X]}
    {P : Tup E2 (0 + 5)} (h : nmD b g s v = some (D, P)) :
    ∃ φs φ, GoodPhi b g (coinD b s) (ansD b s v) φs ∧ φs = some φ ∧ nrm rowD.d φ ≤ rowD.r₀ ∧
      liftV b φ = (D, P) := by
  unfold nmD at h
  split_ifs at h with hφ
  refine ⟨hφ.choose, ?_⟩
  rcases e : hφ.choose with _ | φ
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [Option.filter, Option.map] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq] at h
      exact ⟨φ, by rw [← e]; exact hφ.choose_spec, rfl, by simpa using hn, h⟩

theorem nmD_bd (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (D : E2[X])
    (P : Tup E2 (0 + 5)) (h : nmD b g s v = some (D, P)) : D.Monic ∧ PinBounds 545 3 D P := by
  obtain ⟨φs, φ, hG, rfl, hn, hl⟩ := nmD_some b h
  simp only [liftV, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have hc := hG.1 φ rfl
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 545) ≤ 3 := hn
  refine ⟨hc.1.1.map _, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective]
    exact (le_max_left _ _).trans hn'
  · refine degLE_liftT b fun i ↦ ?_
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 545) (mem_univ i)).trans
      ((le_max_right _ _).trans hn')
    omega



theorem natDegree_divByMonic_le' (p q : E2[X]) : (p /ₘ q).natDegree ≤ p.natDegree := by
  by_cases hq : q.Monic
  · rw [natDegree_divByMonic _ hq]; omega
  · rw [divByMonic_eq_of_not_monic _ hq, natDegree_zero]; omega


noncomputable def N2 : NamedIface E2 (2 ^ 22) (0 + 5) 303 OutD where
  dom := Lvm6.Subfield32.Deployed.domE 22 (by norm_num)
  dc := 545
  r₀ := 3
  ms := 369
  Θ := 1288
  d := 548
  na := 152
  kg := 167
  nr := 273
  post := id
  rd_deg _ _ h u := (natDegree_divByMonic_le' _ _).trans (h.2 u)
  smpOK := smpOKD
  adm := admD
  nm := nmD b
  nm_bd := nmD_bd b
  ClF := ClFD b
  qw := qwD b
  ker := kerD b
  Resp := RespD
  N₁ := ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (303 + 1)
  Nγ := ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (167 + 1)


noncomputable def pvD (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (167 + 1) → E2)
    (ps : Fin 9 → Fin (2 ^ 22)) (rows : List (List K)) (k : Fin 9) : E2 :=
  qwD b (fun u _ ↦ Lvm6.Subfield32.Deployed.laneVal false (Lvm6.Subfield32.Deployed.rowAt rows k)
    (Lvm6.Subfield32.Whir.bitsToNat u)) s v bo γ (ps k)


noncomputable def V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 5 303 where
  β := OutD
  N := N2 b
  Tγ := 2 ^ 60
  Tq := 2220641374847
  i := 1
  inner := innerD
  kq := 1
  t := 9
  pos := posE2 22 (Lvm6.Params17BS.mchgDrawC 1) (1 + 1) 9 (by decide) (by decide)
  pv := pvD b
  word := Lvm6.Subfield32.Deployed.wordE false 1 (0 + 5) 22
  WOK := Lvm6.Subfield32.Deployed.wokE 12 5
theorem tau_nondeg {δ : E2} (h : ∀ e, tau b (δ * e) = 0) : δ = 0 := by
  by_contra hδ
  have := h (δ⁻¹ * b 0)
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, tau, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this

theorem genc_r (o : (shortD b).Coins) (bo : OutD) (γ : Fin (167 + 1) → E2) (m : Fin 152 → E2) :
    genc b o bo γ ((Module.AEval.of B32 (Fin 152 → E2) (fun l ↦ (o l).1.1) m, 0), 0) 0 =
      tau b (rfun γ m) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem genc_q (o : (shortD b).Coins) (bo : OutD) (γ : Fin (167 + 1) → E2) (q : FoldMod splitD (zeta' bo)) :
    genc b o bo γ ((0, q), 0) 0 = tau b (lamQ (zeta' bo) (gam0 γ) q) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, zero_add]

theorem rfun_single (γ : Fin (167 + 1) → E2) (t : Fin 152) (e : E2) :
    rfun γ (Pi.single t e) = γ ⟨t, by omega⟩ * e := by
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun t' _ h ↦ by rw [Pi.single_eq_of_ne h, mul_zero])
    (fun h ↦ (h (mem_univ t)).elim), Pi.single_eq_same]

theorem lamT_sub (z : E2) (g0 g0' : E2[X]) (p : B32[X]) :
    lamT z g0 p - lamT z g0' p = lamT z (g0 - g0') p := by
  show cE * _ - cE * _ = cE * _
  rw [sub_mul, sub_modByMonic, coeff_sub, mul_sub]

theorem modByMonic_congr {N a c : E2[X]} (hN : N.Monic) (h : N ∣ a - c) : a %ₘ N = c %ₘ N := by
  rw [← sub_eq_zero, ← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd hN).2 h


theorem eq_zero_of_top {N δ : E2[X]} (hN : N.Monic) (hd : N.natDegree = 16) (hδ : δ.degree < 16)
    (h : ∀ k, ((δ * X ^ k) %ₘ N).coeff 15 = 0) : δ = 0 := by
  by_contra h0
  have hn : δ.natDegree ≤ 15 := by
    have := (degree_eq_natDegree h0) ▸ hδ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hk := h (15 - δ.natDegree)
  have hdeg : (δ * X ^ (15 - δ.natDegree)).degree < N.degree := by
    rw [degree_eq_natDegree hN.ne_zero, hd, degree_mul, degree_X_pow, degree_eq_natDegree h0]
    exact_mod_cast (by omega : δ.natDegree + (15 - δ.natDegree) < 16)
  rw [(modByMonic_eq_self_iff hN).2 hdeg, coeff_mul_X_pow'] at hk
  simp only [show 15 - δ.natDegree ≤ 15 from by omega, ite_true,
    show 15 - (15 - δ.natDegree) = δ.natDegree from by omega, coeff_natDegree] at hk
  exact h0 (leadingCoeff_eq_zero.1 hk)

theorem natDegree_novelB_map {u : ℕ} (hu : u < 16) : ((novelB u).map (algebraMap B32 E2)).natDegree = u := by
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective, natDegree_novelB hu]

theorem degree_gam0_sub (γ γ' : Fin (167 + 1) → E2) : (gam0 γ - gam0 γ').degree < 16 := by
  have : (gam0 γ - gam0 γ').natDegree ≤ 15 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (15 : ℕ) < 16))

theorem gam0_inj {γ γ' : Fin (167 + 1) → E2} (h : gam0 γ = gam0 γ') (u : Fin 16) :
    γ ⟨152 + u, by omega⟩ = γ' ⟨152 + u, by omega⟩ := by
  have hli := linIndep_of_natDegree (R := E2) (fun u : Fin 16 ↦ (novelB u).map (algebraMap B32 E2))
    (fun u ↦ by
      intro h0
      have := natDegree_novelB_map (u := u) u.isLt
      rw [h0, natDegree_zero] at this
      exact novelB_ne_zero u (by
        have h1 : (novelB u).map (algebraMap B32 E2) = 0 := h0
        exact (Polynomial.map_eq_zero_iff (algebraMap B32 E2).injective).1 h1))
    (fun u ↦ natDegree_novelB_map u.isLt)
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun u ↦ γ ⟨152 + u, by omega⟩ - γ' ⟨152 + u, by omega⟩) (by
    rw [← sub_eq_zero] at h
    rw [← h, gam0, gam0, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_C_mul, C_sub, sub_mul])
  exact sub_eq_zero.1 (this u)

theorem lamT_aeval_mul (z : E2) (δ : E2[X]) (G : B32[X]) (k : ℕ) :
    lamT z δ (aeval W4B G * X ^ k) = cE * (aeval z G * ((δ * X ^ k) %ₘ Nz z).coeff 15) := by
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hd : Nz z ∣ δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) -
      C (aeval z G) * (δ * X ^ k) := by
    rw [show δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) - C (aeval z G) * (δ * X ^ k) =
      ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * (δ * X ^ k) by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd _ G) _
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, modByMonic_congr (Nz_monic _) hd,
    ← smul_eq_C_mul, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem mem_range_aeval {z e : E2} (hz : z.im ≠ 0) : ∃ G : B32[X], aeval z G = e := by
  have hgen : IntermediateField.adjoin B32 {z} = ⊤ := (isGen_B32_iff _).2 hz
  have he : e ∈ Algebra.adjoin B32 {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨G, rfl⟩ := he
  exact ⟨G, rfl⟩

theorem cE_ne_zero : cE ≠ 0 := by rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)


theorem genc_inj (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) : Function.Injective (genc b o bo) := by
  intro γ γ' h
  have hz := zeta'_im ha
  have hR : ∀ t : Fin 152, γ ⟨t, by omega⟩ = γ' ⟨t, by omega⟩ := fun t ↦ by
    refine sub_eq_zero.1 (tau_nondeg b fun e ↦ ?_)
    have h1 := genc_r b o bo γ (Pi.single t e)
    have h2 := genc_r b o bo γ' (Pi.single t e)
    rw [h, h2, rfun_single, rfun_single] at h1
    rw [sub_mul, map_sub, h1, sub_self]
  have hQ : gam0 γ = gam0 γ' := by
    rw [← sub_eq_zero]
    refine eq_zero_of_top (Nz_monic (zeta' bo)) (natDegree_Nz _) (degree_gam0_sub γ γ') fun k ↦ ?_
    have hG : ∀ G : B32[X], tau b (cE * (aeval (zeta' bo) G *
        (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15)) = 0 := fun G ↦ by
      have h1 := genc_q b o bo γ
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      have h2 := genc_q b o bo γ'
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      rw [h, h2, lamQ_mk, lamQ_mk] at h1
      rw [← lamT_aeval_mul, ← lamT_sub, map_sub, h1, sub_self]
    have h2 : cE * (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15 = 0 :=
      tau_nondeg b fun e ↦ by
        obtain ⟨G, hGe⟩ := mem_range_aeval (e := e) hz
        rw [← hGe]
        convert hG G using 2
        ring
    exact (mul_eq_zero.1 h2).resolve_left cE_ne_zero
  funext k
  by_cases hk : (k : ℕ) < 152
  · have := hR ⟨k, hk⟩; simpa using this
  · have := gam0_inj hQ ⟨k - 152, by omega⟩
    have e : (⟨152 + (k - 152), by omega⟩ : Fin (167 + 1)) = k := Fin.ext (by simp; omega)
    simpa only [e] using this

theorem foldMod_monic (bo : OutD) (_ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).Monic := by
  rw [← comp_eq_aeval]
  exact (minpoly.monic (IsIntegral.of_finite B32 _)).comp W4B_monic
    (by rw [show splitD.sg = W4B from rfl, W4B, natDegree_vanB]; norm_num)

theorem foldMod_natDegree (bo : OutD) (ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).natDegree = 64 := by
  rw [← comp_eq_aeval, natDegree_comp, P17a.natDegree_minpoly_of_gen ((isGen_B32_iff _).2 (zeta'_im ha)),
    show splitD.sg = W4B from rfl, W4B, natDegree_vanB]
  norm_num

theorem finrank_foldMod (bo : OutD) (ha : admD bo) :
    Module.finrank B32 (FoldMod splitD (zeta' bo)) = 64 := by
  show Module.finrank B32 (AdjoinRoot (aeval splitD.sg (minpoly B32 (zeta' bo)))) = 64
  rw [(AdjoinRoot.powerBasis' (foldMod_monic bo ha)).finrank, AdjoinRoot.powerBasis'_dim,
    foldMod_natDegree bo ha]

theorem finrank_mod (o : (shortD b).Coins) : Module.finrank B32 ((shortD b).Mod o) = 608 := by
  rw [← (Module.AEval.of B32 (Fin 152 → E2) fun l ↦ (o l).1.1).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_B32]


theorem card_hom_le (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) :
    Fintype.card (((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row128) → B32) →ₗ[B32]
      Fin 1 → B32) ≤ Fintype.card (Fin (167 + 1) → E2) := by
  have : Module.Finite B32 ((shortD b).Mod o) := Module.Finite.of_finite
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := B32), Module.finrank_linearMap, Module.finrank_prod,
    Module.finrank_prod, finrank_mod, finrank_foldMod bo ha, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_B32, Fintype.card_fun, card_E2]
  have e0 : Fintype.card (∅ : Finset Row128) = 0 := by simp
  rw [e0, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]

open Classical in

theorem card_bad_le_of_inj {A C : Type} [Fintype A] [Fintype C] (enc : A → C)
    (hinj : Function.Injective enc) (hc : Fintype.card C ≤ Fintype.card A) (bad : C → Prop) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) :
    ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (Fintype.card A : ℝ≥0∞) := by
  classical
  have h1 : (Finset.univ.filter fun a ↦ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha) hinj.injOn
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ bad (enc a)).card = 0 by omega, Nat.cast_zero]; exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  have key : ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ) ≤ ε * (Fintype.card A : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * Fintype.card A := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card A), ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key



theorem liftV_injective : Function.Injective (liftV b) := by
  intro χ χ' h
  simp only [liftV, Prod.mk.injEq] at h
  have h1 := Polynomial.map_injective _ (algebraMap B32 E2).injective h.1
  have h2 : χ.2 = χ'.2 := by
    rw [← coordTuple_liftT b χ.2, ← coordTuple_liftT b χ'.2, h.2]
  exact Prod.ext h1 h2

theorem liftV_zero : liftV b 0 = (0, 0) := by
  simp only [liftV, Prod.fst_zero, Prod.snd_zero, Polynomial.map_zero, Prod.mk.injEq, true_and]
  funext r
  simp [liftT]

theorem liftV_smul (f : B32[X]) (φ : Vec B32 Row128) :
    liftV b (f • φ) = (f.map (algebraMap B32 E2) * (liftV b φ).1,
      fun u ↦ f.map (algebraMap B32 E2) * (liftV b φ).2 u) := by
  simp only [liftV, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.map_mul, Prod.mk.injEq,
    true_and]
  funext r
  simp only [liftT, Pi.smul_apply, smul_eq_mul, Polynomial.map_mul, mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring

theorem fitsAt_of_fits (g : Wd E2 (2 ^ 22) (0 + 5)) (φ : Vec B32 Row128) (hm : φ.1.Monic)
    (hn : nrm 545 φ ≤ 3) (x : Fin (2 ^ 22)) (hx : Fits (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) φ x) :
    FitsAt (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g (liftV b φ).1 (liftV b φ).2 x := by
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 545) ≤ 3 := hn
  have hb : φ.1.natDegree ≤ 3 ∧ ∀ u, (φ.2 u).natDegree ≤ 545 + 3 := ⟨(le_max_left _ _).trans hn', fun u ↦ by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 545) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  have := (Lvm6.Whir.PQ.p16 b g {x} φ.1 φ.2 545 3 hm (fun y hy u ↦ by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx u) hb).1.2 x (Finset.mem_singleton_self x)
  exact this

set_option maxRecDepth 8000 in
theorem agrees_of_agreeSet (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2) (rv : List E2) (p : Fin (2 ^ 22))
    (hp : p ∈ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ)) :
    Agrees rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
      (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo)
      (genc b (coinD b s) bo γ) (respG rv) p := by
  rw [agreeSet, mem_filter] at hp
  have h := hp.2
  rw [qwD, RespD, domE_eq_domB 22 (by norm_num), eval_map,
    eval₂_at_apply] at h
  intro a
  have ha0 : a = 0 := Subsingleton.elim _ _
  subst ha0
  apply Subtype.val_injective
  have e1 : (respG rv 0 : B32[X]) = respB rv := rfl
  rw [e1]
  exact h



attribute [local instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin

set_option maxRecDepth 8000 in

theorem gammaGood_of_found (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (167 + 1) → E2)
    (hg : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs)
    (hF : Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
      ((shortD b).psi (coinD b s)) (ansD b s v) (psD b bo) (vD bo) hg.choose
      (genc b (coinD b s) bo γ)) :
    GammaGood (N2 b) g s v bo γ := by
  intro rv S hS hc
  have hS' : S ⊆ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ) :=
    hS
  obtain ⟨φ, hφ, ⟨hn, hm⟩, hd, hne, hmul⟩ := hF (respG rv) S
    (fun p _ q _ h ↦ domB_injective 22 (by norm_num) h) hc
    (fun p hp ↦ agrees_of_agreeSet b g s v bo γ rv p (hS' hp))
  have hφs : hg.choose = some φ := Option.mem_def.1 hφ
  have hcand := hg.choose_spec.1 φ hφ
  have hnm : nmD b g s v = some (liftV b φ) := by
    rw [nmD, dif_pos hg, hφs]
    simp only [Option.filter, Option.map]
    rw [if_pos (by simpa using hn)]
  refine ⟨(liftV b φ).1, (liftV b φ).2, hnm, ?_, ⟨φ, rfl, hd⟩, ?_, ?_⟩
  · classical
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (le_trans (Nat.le_add_left _ _) hm)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, fun hfit ↦ hx.2 (fitsAt_of_fits b g φ hcand.1.1 hn x hfit)⟩
  · obtain ⟨χ, hχ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨liftV b χ, ?_, fun h ↦ h0 (liftV_injective b (h.trans (liftV_zero b).symm))⟩
    show liftV b χ ∈ kerD b g s v bo γ S
    exact ⟨χ, hχ, rfl⟩
  · intro χ hχ
    have hχ' : χ ∈ kerD b g s v bo γ S := hχ
    obtain ⟨χ', hχ', rfl⟩ := hχ'
    obtain ⟨f, rfl⟩ := hmul χ' hχ'
    exact ⟨f.map (algebraMap B32 E2), liftV_smul b f φ⟩

open Classical in

theorem card_le_of_injOn {A C : Type} [Fintype A] [Fintype C] (P : A → Prop) (enc : A → C)
    (hinj : Set.InjOn enc {a | P a}) (bad : C → Prop) {ε : ℝ} (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ}
    (hc : Fintype.card C ≤ M) :
    ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  have h1 : (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha.2)
      (fun a ha a' ha' h ↦ hinj (by simp at ha; exact ha.1) (by simp at ha'; exact ha'.1) h)
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key



theorem coinD_fst {s : Fin (303 + 1) → E2} (hs : smpOKD s = true) (l : Fin 152) :
    ((coinD b s l).1 : E2) = s (ixi l) := by
  have hall : ∀ l : Fin 152, (s (ixi l)).im ≠ 0 := by
    unfold smpOKD at hs; exact of_decide_eq_true hs
  show ((if h : (s (ixi l)).im ≠ 0 then (⟨s (ixi l), mem_GensD.2 h⟩ : (GensD : Finset E2)) else gen0 :
    (GensD : Finset E2)) : E2) = s (ixi l)
  rw [dif_pos (hall l)]


theorem coinD_injOn : Set.InjOn (coinD b) {s | smpOKD s = true} := by
  intro s hs s' hs' h
  funext k
  have hl : (k : ℕ) / 2 < 152 := by omega
  have h1 := congrArg (fun c ↦ ((c ⟨k / 2, hl⟩).1 : E2)) h
  have h2 := congrArg (fun c ↦ (c ⟨k / 2, hl⟩).2) h
  rw [coinD_fst b hs, coinD_fst b hs'] at h1
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e : ixi ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixi]; omega)
    rwa [e] at h1
  · have e : ixa ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixa]; omega)
    rw [← e]; exact h2

theorem card_coins_le : Fintype.card (shortD b).Coins ≤ Fintype.card E2 ^ (303 + 1) := by
  rw [Fintype.card_pi]
  have : ∀ l : Fin 152, Fintype.card (((shortD b).A l : Finset E2) × E2) ≤ Fintype.card E2 ^ 2 :=
    fun l ↦ by
      rw [Fintype.card_prod, Fintype.card_coe, sq]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc ∏ l : Fin 152, Fintype.card (((shortD b).A l : Finset E2) × E2)
      ≤ ∏ _l : Fin 152, Fintype.card E2 ^ 2 := Finset.prod_le_prod' fun l _ ↦ this l
    _ = Fintype.card E2 ^ (303 + 1) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]


theorem card_le_of_injOn' {A C : Type} [Fintype A] [Fintype C] (T : Finset A) (enc : A → C)
    (hinj : Set.InjOn enc T) (bad : C → Prop) (hbad : ∀ a ∈ T, bad (enc a)) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ} (hc : Fintype.card C ≤ M) :
    (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  classical
  have h1 : T.card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp; exact hbad a ha) hinj
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show T.card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : (T.card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key


theorem of_mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : p a :=
  ((@Finset.mem_filter α p inst s a).1 h).2

open Classical in

theorem smpGood_of (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (303 + 1) → E2)
    (hgood : ∀ v : (shortD b).Mod (coinD b s), ∃ φs, GoodPhi b g (coinD b s) v φs) :
    SmpGood (N2 b) g s := by
  intro v bo ha
  have hg := hgood (ansD b s v)
  have hP := hg.choose_spec.2 (FoldMod splitD (zeta' bo)) (P18.bf_gap splitD (zeta'_im ha)) (psD b bo) (vD bo)
  have hc : Fintype.card (((shortD b).Mod (coinD b s) × FoldMod splitD (zeta' bo)) ×
      ((∅ : Finset Row128) → B32) →ₗ[B32] Fin 1 → B32) ≤ Fintype.card E2 ^ (167 + 1) :=
    (card_hom_le b (coinD b s) bo ha).trans (by rw [Fintype.card_fun, Fintype.card_fin])
  refine (card_le_of_injOn' _ (fun γ ↦ genc b (coinD b s) bo γ) (fun γ _ γ' _ h ↦ genc_inj b _ bo ha h) _
    (fun γ hγ hF ↦ (of_mem_filter' hγ) (gammaGood_of_found b g s v bo γ hg hF)) hP hc).trans
    (le_of_eq ?_)
  push_cast
  rfl

open Classical in

theorem names_D (g : Wd E2 (2 ^ 22) (0 + 5)) :
    PolyMultLevels.Pr (fun o : (shortD b).Coins ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs) ≤
      dy rowD.t₁ :=
  Wide.p1_names b ∅ g

theorem smpOK_N2 : (N2 b).smpOK = smpOKD := rfl

open Classical in

theorem smpCount_V2 : SmpCount (N2 b) := by
  intro g
  refine (card_le_of_injOn' _ (coinD b)
    (fun s hs s' hs' h ↦ coinD_injOn b (smpOK_N2 b ▸ (of_mem_filter' hs).1) (smpOK_N2 b ▸ (of_mem_filter' hs').1) h)
    (fun o ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs)
    (fun s hs h ↦ (of_mem_filter' hs).2 (smpGood_of b g s h)) (names_D b g) (card_coins_le b)).trans
    (le_of_eq ?_)
  push_cast
  rfl

end Lvm6.Whir.PQ.TermP1

end
section
namespace Lvm6.Whir.PQ.TermP2
open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ.CNPD
open LeanVM.Protocol.Compile
open scoped ENNReal
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 32000
abbrev Row128 := Wide.Row128
abbrev rowD := Wide.p2
noncomputable abbrev shortD := Wide.shortD 161
structure FClaim (c' : ℕ) : Type 1 where
  R : Type
  [acg : AddCommGroup R]
  [modB : Module B32 R]
  [modX : Module (Polynomial B32) R]
  [tower : IsScalarTower B32 (Polynomial B32) R]
  [fin : Finite R]
  gap : Gap B32 R c'
  ψ' : Row128 → R
  v' : R

attribute [instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin


noncomputable def liftV (b : Module.Basis (Fin 4) B32 E2) (χ : Vec B32 Row128) :
    Polynomial E2 × Tup E2 (0 + 5) :=
  (χ.1.map (algebraMap B32 E2), liftT b χ.2)

noncomputable def y1 (o : OutD) (i : Row128) : E2 :=
  eqAt (o.rs.take 7) (Unfolded.rowIndex i)
noncomputable def y2 (o : OutD) (u : Fin 16) : E2 := eqAt ((o.rs.drop 7).take 4) u
noncomputable def MuD (_b : Module.Basis (Fin 4) B32 E2) (o : OutD) (i : Row128) : B32[X] :=
  aeval W4B (gPre (zeta' o) (y1 o i))
variable (b : Module.Basis (Fin 4) B32 E2)
def ClFD (o : OutD) (D : E2[X]) (P : Tup E2 (0 + 5)) : Prop :=
  ∃ χ : Vec B32 Row128, liftV b χ = (D, P) ∧
    defect (R := FoldMod splitD (zeta' o)) (fun i ↦ Ideal.Quotient.mk _ (MuD b o i)) (vD o) χ = 0

noncomputable def xp6 (c : ℕ) (z : E2) : E2 :=
  ∏ k ∈ range 6, if c.testBit k then Pk k z else 1
noncomputable def hAt17 (h : List E2) (z : E2) : E2 :=
  ∑ c ∈ range 37, h.getD c 0 * xp6 c z
def midProd (rs : List E2) : E2 := ∏ i ∈ range 4, rs.getD (7+i) 0
noncomputable def implied (rs h V : List E2) (z : E2) : E2 :=
  (hAt17 h z + ∑ u ∈ range 15, eqAt ((rs.drop 7).take 4) u * V.getD u 0) / midProd rs
noncomputable def wTil17 (Φ : List E2 → E2) (rs : List E2) : E2 :=
  ∑ i ∈ range (2^17), eqAt rs i * Φ (Unfolded.bits 17 i)
noncomputable def innerD (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (σ : E2)
    (_s : Fin (321 + 1) → E2) (_v : List E2) : VerifierProgram OutD :=
  roundsD 17 (σ, []) >>= fun st ↦
  readFs chalE2T.toChalIface 37 >>= fun h ↦
  VerifierProgram.require
    (st.1 = wTil17 w.2 st.2 * ∑ c ∈ range 37, eqAt (st.2.drop 11) c * h.getD c 0) >>= fun _ ↦
  chalE2T.grpT (2 ^ 58) 0 >>= fun zv ↦
  VerifierProgram.require ((gv (k := 1) zv 0).im ≠ 0) >>= fun _ ↦
  readFs chalE2T.toChalIface 15 >>= fun V ↦
  VerifierProgram.require (midProd st.2 ≠ 0) >>= fun _ ↦
  pure ⟨st.2, h, gv (k := 1) zv 0, V ++ [implied st.2 h V (gv (k := 1) zv 0)]⟩

def ixi (l : Fin 161) : Fin (321 + 1) := ⟨2 * l, by omega⟩


def ixa (l : Fin 161) : Fin (321 + 1) := ⟨2 * l + 1, by omega⟩


@[irreducible] def smpOKD (s : Fin (321 + 1) → E2) : Bool := decide (∀ l : Fin 161, (s (ixi l)).im ≠ 0)


noncomputable def gen0 : (GensD : Finset E2) := ⟨omega, mem_GensD.2 (by rw [omega_im]; exact one_ne_zero)⟩




noncomputable def coinD (s : Fin (321 + 1) → E2) : (shortD b).Coins := fun l ↦
  (if h : (s (ixi l)).im ≠ 0 then ⟨s (ixi l), mem_GensD.2 h⟩ else gen0, s (ixa l))


noncomputable def ansD (s : Fin (321 + 1) → E2) (v : List E2) : (shortD b).Mod (coinD b s) :=
  Module.AEval.of B32 (Fin 161 → E2) _ fun t ↦ v.getD t 0



theorem zeta'_im {o : OutD} (h : admD o) : (zeta' o).im ≠ 0 := by
  have hc : cE ≠ 0 := by
    rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)
  have hre : cE = algebraMap K E2 cE.re := eq_algebraMap_of_im (im_of_mem_B32 (cB 4).2)
  have hre0 : cE.re ≠ 0 := by
    intro h0; rw [h0, map_zero] at hre; exact hc hre
  rw [zeta', hre, ← Algebra.smul_def, QuadraticAlgebra.im_smul, smul_eq_mul]
  exact mul_ne_zero hre0 h


noncomputable def fcD (bo : OutD) (ha : admD bo) : FClaim rowD.c' where
  R := FoldMod splitD (zeta' bo)
  gap := P18.bf_gap splitD (zeta'_im ha)
  ψ' i := Ideal.Quotient.mk _ (MuD b bo i)
  v' := vD bo




noncomputable def tau : E2 →ₗ[B32] B32 := b.coord 0


noncomputable def Nz (z : E2) : E2[X] := W4B.map (algebraMap B32 E2) - C z

theorem natDegree_W4map : (W4B.map (algebraMap B32 E2)).natDegree = 16 := by
  rw [natDegree_map, W4B, natDegree_vanB]; norm_num

theorem W4B_monic : W4B.Monic := vanB_monic 4

theorem Nz_monic (z : E2) : (Nz z).Monic := by
  refine Monic.sub_of_left (W4B_monic.map _) (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (W4B_monic.map _).ne_zero, natDegree_W4map]; norm_num

theorem natDegree_Nz (z : E2) : (Nz z).natDegree = 16 := by
  rw [Nz, natDegree_sub_C, natDegree_W4map]


theorem Nz_dvd (z : E2) (G : B32[X]) :
    Nz z ∣ (aeval W4B G).map (algebraMap B32 E2) - C (aeval z G) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := G.map (algebraMap B32 E2))
  refine ⟨q.comp (W4B.map (algebraMap B32 E2)), ?_⟩
  rw [← comp_eq_aeval, Polynomial.map_comp, ← eval_map_algebraMap]
  calc (G.map (algebraMap B32 E2)).comp (W4B.map (algebraMap B32 E2)) -
        C ((G.map (algebraMap B32 E2)).eval z)
      = (G.map (algebraMap B32 E2) - C ((G.map (algebraMap B32 E2)).eval z)).comp
          (W4B.map (algebraMap B32 E2)) := by rw [sub_comp, C_comp]
    _ = Nz z * q.comp (W4B.map (algebraMap B32 E2)) := by
        rw [hq, mul_comp, sub_comp, X_comp, C_comp]; rfl


noncomputable def lamT (z : E2) (g0 : E2[X]) : B32[X] →ₗ[B32] E2 where
  toFun p := cE * ((g0 * p.map (algebraMap B32 E2)) %ₘ Nz z).coeff 15
  map_add' p q := by rw [Polynomial.map_add, mul_add, add_modByMonic, coeff_add, mul_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, Polynomial.map_mul, map_C, RingHom.id_apply, Algebra.smul_def,
      show g0 * (C (algebraMap B32 E2 c) * p.map (algebraMap B32 E2)) =
        algebraMap B32 E2 c • (g0 * p.map (algebraMap B32 E2)) by rw [smul_eq_C_mul]; ring,
      smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring

theorem lamT_eq_zero (z : E2) (g0 : E2[X]) {p : B32[X]} (h : Nz z ∣ p.map (algebraMap B32 E2)) :
    lamT z g0 p = 0 := by
  show cE * _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (Nz_monic z)).2 (dvd_mul_of_dvd_right h _), coeff_zero, mul_zero]

theorem lamT_ideal (z : E2) (g0 : E2[X]) {p : B32[X]}
    (hp : p ∈ Ideal.span {aeval splitD.sg (minpoly B32 z)}) : lamT z g0 p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  refine lamT_eq_zero z g0 ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

theorem lamT_congr {z : E2} {g0 : E2[X]} {p q : B32[X]}
    (h : (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 z)}) p) = Ideal.Quotient.mk _ q) :
    lamT z g0 p = lamT z g0 q := by
  rw [Ideal.Quotient.eq] at h
  have := lamT_ideal z g0 h
  rwa [map_sub, sub_eq_zero] at this


noncomputable def lamQ (z : E2) (g0 : E2[X]) : FoldMod splitD z →ₗ[B32] E2 where
  toFun m := lamT z g0 (Quotient.out m)
  map_add' m m' := by
    rw [← map_add]
    exact lamT_congr (by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out])
  map_smul' c m := by
    rw [RingHom.id_apply, ← map_smul]
    refine lamT_congr ?_
    rw [Ideal.Quotient.mk_out, ← Ideal.Quotient.mkₐ_eq_mk B32, map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_out]

theorem lamQ_mk (z : E2) (g0 : E2[X]) (p : B32[X]) :
    lamQ z g0 (Ideal.Quotient.mk _ p) = lamT z g0 p :=
  lamT_congr (Ideal.Quotient.mk_out _)


noncomputable def rfun (γ : Fin (176 + 1) → E2) : (Fin 161 → E2) →ₗ[B32] E2 where
  toFun m := ∑ t : Fin 161, γ ⟨t, by omega⟩ * m t
  map_add' m m' := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c m := by simp only [Pi.smul_apply, mul_smul_comm, ← smul_sum, RingHom.id_apply]


noncomputable def gam0 (γ : Fin (176 + 1) → E2) : E2[X] :=
  ∑ u : Fin 16, C (γ ⟨161 + u, by omega⟩) * (novelB u).map (algebraMap B32 E2)


noncomputable def genc (o : (shortD b).Coins) (bo : OutD) (γ : Fin (176 + 1) → E2) :
    ((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row128) → B32) →ₗ[B32]
      Fin 1 → B32 :=
  LinearMap.pi fun _ ↦ tau b ∘ₗ
    (rfun γ ∘ₗ (Module.AEval.of B32 (Fin 161 → E2) fun l ↦ (o l).1.1).symm.toLinearMap ∘ₗ
        LinearMap.fst B32 _ _ + lamQ (zeta' bo) (gam0 γ) ∘ₗ LinearMap.snd B32 _ _) ∘ₗ
      LinearMap.fst B32 _ _




theorem sum_testBit : ∀ (k c : ℕ), c < 2 ^ k → ∑ i ∈ range k, (if c.testBit i then 2 ^ i else 0) = c
  | 0, c, hc => by simp at hc; simp [hc]
  | k + 1, c, hc => by
    rw [sum_range_succ', Nat.testBit_zero]
    have ih := sum_testBit k (c / 2) (by rw [pow_succ] at hc; omega)
    have e : ∀ i ∈ range k, (if c.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (if (c / 2).testBit i then 2 ^ i else 0) := fun i _ ↦ by
      rw [Nat.testBit_succ]; split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, ih]
    have := Nat.div_add_mod c 2
    split_ifs with h <;> simp at h <;> omega


noncomputable def novel8 (c : ℕ) : B32[X] := ∏ i ∈ range 10, if c.testBit i then WhB i else 1

theorem natDegree_novel8_le {c : ℕ} (hc : c < 2 ^ 10) : (novel8 c).natDegree ≤ c := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ range 10, (if c.testBit i then WhB i else 1).natDegree ≤
      if c.testBit i then 2 ^ i else 0 := fun i _ ↦ by
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (natDegree_vanB i).le
    · simp
  exact (sum_le_sum this).trans (sum_testBit 10 c hc).le


noncomputable def codeAt (rv : List E2) (c : ℕ) : ℕ :=
  if c % 2 = 0 then (rv.getD (c / 2) 0).re.toBitVec.toNat % 2 ^ 32
  else (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ 32 % 2 ^ 32


noncomputable def respB (rv : List E2) : B32[X] := ∑ c ∈ range 591, C (ptB (codeAt rv c)) * novel8 c

theorem respB_degree (rv : List E2) : (respB rv).degree < 591 := by
  have : (respB rv).natDegree ≤ 590 := natDegree_sum_le_of_forall_le _ _ fun c hc ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novel8_le (by simp at hc; omega)).trans (by simp at hc; omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (590 : ℕ) < 591))


noncomputable def respG (rv : List E2) : Fin 1 → degreeLT B32 591 :=
  fun _ ↦ ⟨respB rv, mem_degreeLT.2 (respB_degree rv)⟩


noncomputable def RespD (rv : List E2) : E2[X] := (respB rv).map (algebraMap B32 E2)



theorem domB32_bijective : Function.Bijective (domB 32 le_rfl) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨domB_injective 32 le_rfl, by simp [card_B32]⟩


noncomputable def codeB (b : B32) : ℕ := ((Equiv.ofBijective _ domB32_bijective).symm b : ℕ)

theorem codeB_lt (b : B32) : codeB b < 2 ^ 32 := ((Equiv.ofBijective _ domB32_bijective).symm b).isLt

theorem ptB_codeB (b : B32) : ptB (codeB b) = b := by
  have e : (⟨codeB b % 2 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ 32)) =
      (Equiv.ofBijective _ domB32_bijective).symm b := Fin.ext (Nat.mod_eq_of_lt (codeB_lt b))
  rw [ptB, e]
  exact Equiv.ofBijective_apply_symm_apply _ domB32_bijective b


noncomputable def wordsOf (g : ℕ → B32) : List E2 :=
  List.ofFn fun k : Fin 296 ↦ (⟨K.ofBits (codeB (g (2 * k)) + 2 ^ 32 * codeB (g (2 * k + 1))), 0⟩ : E2)

theorem codeAt_wordsOf (g : ℕ → B32) {c : ℕ} (hc : c < 592) : codeAt (wordsOf g) c = codeB (g c) := by
  have hk : c / 2 < 296 := by omega
  have hw : (wordsOf g).getD (c / 2) 0 =
      (⟨K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1))), 0⟩ : E2) := by
    rw [wordsOf, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  have h0 := codeB_lt (g (2 * (c / 2)))
  have h1 := codeB_lt (g (2 * (c / 2) + 1))
  have hn : (K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)))).toBitVec.toNat =
      codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)) := by
    rw [K.ofBits, BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [codeAt, hw]
  dsimp only
  rw [hn]
  split_ifs with h
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, show 2 * (c / 2) = c by omega]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, Nat.mod_eq_of_lt h1,
      show 2 * (c / 2) + 1 = c by omega]


theorem respD_wordsOf (g : ℕ → B32) :
    RespD (wordsOf g) = (∑ c ∈ range 591, C (g c) * novel8 c).map (algebraMap B32 E2) := by
  rw [RespD, respB]
  refine congrArg (Polynomial.map _) (sum_congr rfl fun c hc ↦ ?_)
  rw [codeAt_wordsOf g (by have := mem_range.1 hc; omega), ptB_codeB]




noncomputable def psD (bo : OutD) : Row128 → FoldMod splitD (zeta' bo) :=
  fun i ↦ Ideal.Quotient.mk _ (MuD b bo i)


noncomputable def qwD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (176 + 1) → E2) (x : Fin (2 ^ 22)) : E2 :=
  ((genc b (coinD b s) bo γ (ProjQuotientTest.word (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) x) 0 : B32) : E2)


theorem qwD_col (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (176 + 1) → E2) (x : Fin (2 ^ 22)) :
    qwD b g s v bo γ x = qwD b (fun u _ ↦ g u x) s v bo γ x := by
  unfold qwD
  have e : rereadU b g x = rereadU b (fun u _ ↦ g u x) x := rfl
  simp only [ProjQuotientTest.word, e]

open Classical in

def GoodPhi (g : Wd E2 (2 ^ 22) (0 + 5)) (o : (shortD b).Coins) (v : (shortD b).Mod o)
    (φs : Option (Vec B32 Row128)) : Prop :=
  (∀ φ ∈ φs, Cand rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B32 R'] [Module B32[X] R'] [IsScalarTower B32 B32[X] R']
      [Finite R'], Gap B32 R' rowD.c' → ∀ (ψ' : Row128 → R') (v' : R'),
      PolyMultLevels.Pr (fun γ : ((shortD b).Mod o × R') × ((∅ : Finset Row128) → B32) →ₗ[B32]
          Fin rowD.s → B32 ↦
        ¬ Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
          ((shortD b).psi o) v ψ' v' φs γ) ≤ dy rowD.tγ

open Classical in

noncomputable def nmD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) :
    Option (E2[X] × Tup E2 (0 + 5)) :=
  if h : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs then
    (h.choose.filter fun φ ↦ decide (nrm rowD.d φ ≤ rowD.r₀)).map (liftV b)
  else none


noncomputable def kerD (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD)
    (_γ : Fin (176 + 1) → E2) (S : Finset (Fin (2 ^ 22))) : Set (E2[X] × Tup E2 (0 + 5)) :=
  liftV b '' (NS rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) S : Set (Vec B32 Row128))

theorem nmD_some {g : Wd E2 (2 ^ 22) (0 + 5)} {s : Fin (321 + 1) → E2} {v : List E2} {D : E2[X]}
    {P : Tup E2 (0 + 5)} (h : nmD b g s v = some (D, P)) :
    ∃ φs φ, GoodPhi b g (coinD b s) (ansD b s v) φs ∧ φs = some φ ∧ nrm rowD.d φ ≤ rowD.r₀ ∧
      liftV b φ = (D, P) := by
  unfold nmD at h
  split_ifs at h with hφ
  refine ⟨hφ.choose, ?_⟩
  rcases e : hφ.choose with _ | φ
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [Option.filter, Option.map] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq] at h
      exact ⟨φ, by rw [← e]; exact hφ.choose_spec, rfl, by simpa using hn, h⟩

theorem nmD_bd (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (D : E2[X])
    (P : Tup E2 (0 + 5)) (h : nmD b g s v = some (D, P)) : D.Monic ∧ PinBounds 591 3 D P := by
  obtain ⟨φs, φ, hG, rfl, hn, hl⟩ := nmD_some b h
  simp only [liftV, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have hc := hG.1 φ rfl
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 591) ≤ 3 := hn
  refine ⟨hc.1.1.map _, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective]
    exact (le_max_left _ _).trans hn'
  · refine degLE_liftT b fun i ↦ ?_
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 591) (mem_univ i)).trans
      ((le_max_right _ _).trans hn')
    omega



theorem natDegree_divByMonic_le' (p q : E2[X]) : (p /ₘ q).natDegree ≤ p.natDegree := by
  by_cases hq : q.Monic
  · rw [natDegree_divByMonic _ hq]; omega
  · rw [divByMonic_eq_of_not_monic _ hq, natDegree_zero]; omega


noncomputable def N2 : NamedIface E2 (2 ^ 22) (0 + 5) 321 OutD where
  dom := Lvm6.Subfield32.Deployed.domE 22 (by norm_num)
  dc := 591
  r₀ := 3
  ms := 387
  Θ := 1361
  d := 594
  na := 161
  kg := 176
  nr := 296
  post := id
  rd_deg _ _ h u := (natDegree_divByMonic_le' _ _).trans (h.2 u)
  smpOK := smpOKD
  adm := admD
  nm := nmD b
  nm_bd := nmD_bd b
  ClF := ClFD b
  qw := qwD b
  ker := kerD b
  Resp := RespD
  N₁ := ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2 : ℝ≥0∞) ^ (321 + 1)
  Nγ := ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2 : ℝ≥0∞) ^ (176 + 1)


noncomputable def pvD (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (176 + 1) → E2)
    (ps : Fin 9 → Fin (2 ^ 22)) (rows : List (List K)) (k : Fin 9) : E2 :=
  qwD b (fun u _ ↦ Lvm6.Subfield32.Deployed.laneVal false (Lvm6.Subfield32.Deployed.rowAt rows k)
    (Lvm6.Subfield32.Whir.bitsToNat u)) s v bo γ (ps k)


noncomputable def V2 : FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 5 321 where
  β := OutD
  N := N2 b
  Tγ := 2 ^ 60
  Tq := 1351559514352
  i := 1
  inner := innerD
  kq := 1
  t := 9
  pos := posE2 22 (Lvm6.Params17BS.mchgDrawC 1) (1 + 1) 9 (by decide) (by decide)
  pv := pvD b
  word := Lvm6.Subfield32.Deployed.wordE false 1 (0 + 5) 22
  WOK := Lvm6.Subfield32.Deployed.wokE 12 5
theorem tau_nondeg {δ : E2} (h : ∀ e, tau b (δ * e) = 0) : δ = 0 := by
  by_contra hδ
  have := h (δ⁻¹ * b 0)
  rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, tau, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this

theorem genc_r (o : (shortD b).Coins) (bo : OutD) (γ : Fin (176 + 1) → E2) (m : Fin 161 → E2) :
    genc b o bo γ ((Module.AEval.of B32 (Fin 161 → E2) (fun l ↦ (o l).1.1) m, 0), 0) 0 =
      tau b (rfun γ m) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem genc_q (o : (shortD b).Coins) (bo : OutD) (γ : Fin (176 + 1) → E2) (q : FoldMod splitD (zeta' bo)) :
    genc b o bo γ ((0, q), 0) 0 = tau b (lamQ (zeta' bo) (gam0 γ) q) := by
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_zero, zero_add]

theorem rfun_single (γ : Fin (176 + 1) → E2) (t : Fin 161) (e : E2) :
    rfun γ (Pi.single t e) = γ ⟨t, by omega⟩ * e := by
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun t' _ h ↦ by rw [Pi.single_eq_of_ne h, mul_zero])
    (fun h ↦ (h (mem_univ t)).elim), Pi.single_eq_same]

theorem lamT_sub (z : E2) (g0 g0' : E2[X]) (p : B32[X]) :
    lamT z g0 p - lamT z g0' p = lamT z (g0 - g0') p := by
  show cE * _ - cE * _ = cE * _
  rw [sub_mul, sub_modByMonic, coeff_sub, mul_sub]

theorem modByMonic_congr {N a c : E2[X]} (hN : N.Monic) (h : N ∣ a - c) : a %ₘ N = c %ₘ N := by
  rw [← sub_eq_zero, ← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd hN).2 h


theorem eq_zero_of_top {N δ : E2[X]} (hN : N.Monic) (hd : N.natDegree = 16) (hδ : δ.degree < 16)
    (h : ∀ k, ((δ * X ^ k) %ₘ N).coeff 15 = 0) : δ = 0 := by
  by_contra h0
  have hn : δ.natDegree ≤ 15 := by
    have := (degree_eq_natDegree h0) ▸ hδ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hk := h (15 - δ.natDegree)
  have hdeg : (δ * X ^ (15 - δ.natDegree)).degree < N.degree := by
    rw [degree_eq_natDegree hN.ne_zero, hd, degree_mul, degree_X_pow, degree_eq_natDegree h0]
    exact_mod_cast (by omega : δ.natDegree + (15 - δ.natDegree) < 16)
  rw [(modByMonic_eq_self_iff hN).2 hdeg, coeff_mul_X_pow'] at hk
  simp only [show 15 - δ.natDegree ≤ 15 from by omega, ite_true,
    show 15 - (15 - δ.natDegree) = δ.natDegree from by omega, coeff_natDegree] at hk
  exact h0 (leadingCoeff_eq_zero.1 hk)

theorem natDegree_novelB_map {u : ℕ} (hu : u < 16) : ((novelB u).map (algebraMap B32 E2)).natDegree = u := by
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective, natDegree_novelB hu]

theorem degree_gam0_sub (γ γ' : Fin (176 + 1) → E2) : (gam0 γ - gam0 γ').degree < 16 := by
  have : (gam0 γ - gam0 γ').natDegree ≤ 15 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num : (15 : ℕ) < 16))

theorem gam0_inj {γ γ' : Fin (176 + 1) → E2} (h : gam0 γ = gam0 γ') (u : Fin 16) :
    γ ⟨161 + u, by omega⟩ = γ' ⟨161 + u, by omega⟩ := by
  have hli := linIndep_of_natDegree (R := E2) (fun u : Fin 16 ↦ (novelB u).map (algebraMap B32 E2))
    (fun u ↦ by
      intro h0
      have := natDegree_novelB_map (u := u) u.isLt
      rw [h0, natDegree_zero] at this
      exact novelB_ne_zero u (by
        have h1 : (novelB u).map (algebraMap B32 E2) = 0 := h0
        exact (Polynomial.map_eq_zero_iff (algebraMap B32 E2).injective).1 h1))
    (fun u ↦ natDegree_novelB_map u.isLt)
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun u ↦ γ ⟨161 + u, by omega⟩ - γ' ⟨161 + u, by omega⟩) (by
    rw [← sub_eq_zero] at h
    rw [← h, gam0, gam0, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_C_mul, C_sub, sub_mul])
  exact sub_eq_zero.1 (this u)

theorem lamT_aeval_mul (z : E2) (δ : E2[X]) (G : B32[X]) (k : ℕ) :
    lamT z δ (aeval W4B G * X ^ k) = cE * (aeval z G * ((δ * X ^ k) %ₘ Nz z).coeff 15) := by
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hd : Nz z ∣ δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) -
      C (aeval z G) * (δ * X ^ k) := by
    rw [show δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) - C (aeval z G) * (δ * X ^ k) =
      ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * (δ * X ^ k) by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd _ G) _
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, modByMonic_congr (Nz_monic _) hd,
    ← smul_eq_C_mul, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem mem_range_aeval {z e : E2} (hz : z.im ≠ 0) : ∃ G : B32[X], aeval z G = e := by
  have hgen : IntermediateField.adjoin B32 {z} = ⊤ := (isGen_B32_iff _).2 hz
  have he : e ∈ Algebra.adjoin B32 {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨G, rfl⟩ := he
  exact ⟨G, rfl⟩

theorem cE_ne_zero : cE ≠ 0 := by rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)


theorem genc_inj (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) : Function.Injective (genc b o bo) := by
  intro γ γ' h
  have hz := zeta'_im ha
  have hR : ∀ t : Fin 161, γ ⟨t, by omega⟩ = γ' ⟨t, by omega⟩ := fun t ↦ by
    refine sub_eq_zero.1 (tau_nondeg b fun e ↦ ?_)
    have h1 := genc_r b o bo γ (Pi.single t e)
    have h2 := genc_r b o bo γ' (Pi.single t e)
    rw [h, h2, rfun_single, rfun_single] at h1
    rw [sub_mul, map_sub, h1, sub_self]
  have hQ : gam0 γ = gam0 γ' := by
    rw [← sub_eq_zero]
    refine eq_zero_of_top (Nz_monic (zeta' bo)) (natDegree_Nz _) (degree_gam0_sub γ γ') fun k ↦ ?_
    have hG : ∀ G : B32[X], tau b (cE * (aeval (zeta' bo) G *
        (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15)) = 0 := fun G ↦ by
      have h1 := genc_q b o bo γ
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      have h2 := genc_q b o bo γ'
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      rw [h, h2, lamQ_mk, lamQ_mk] at h1
      rw [← lamT_aeval_mul, ← lamT_sub, map_sub, h1, sub_self]
    have h2 : cE * (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15 = 0 :=
      tau_nondeg b fun e ↦ by
        obtain ⟨G, hGe⟩ := mem_range_aeval (e := e) hz
        rw [← hGe]
        convert hG G using 2
        ring
    exact (mul_eq_zero.1 h2).resolve_left cE_ne_zero
  funext k
  by_cases hk : (k : ℕ) < 161
  · have := hR ⟨k, hk⟩; simpa using this
  · have := gam0_inj hQ ⟨k - 161, by omega⟩
    have e : (⟨161 + (k - 161), by omega⟩ : Fin (176 + 1)) = k := Fin.ext (by simp; omega)
    simpa only [e] using this

theorem foldMod_monic (bo : OutD) (_ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).Monic := by
  rw [← comp_eq_aeval]
  exact (minpoly.monic (IsIntegral.of_finite B32 _)).comp W4B_monic
    (by rw [show splitD.sg = W4B from rfl, W4B, natDegree_vanB]; norm_num)

theorem foldMod_natDegree (bo : OutD) (ha : admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).natDegree = 64 := by
  rw [← comp_eq_aeval, natDegree_comp, P17a.natDegree_minpoly_of_gen ((isGen_B32_iff _).2 (zeta'_im ha)),
    show splitD.sg = W4B from rfl, W4B, natDegree_vanB]
  norm_num

theorem finrank_foldMod (bo : OutD) (ha : admD bo) :
    Module.finrank B32 (FoldMod splitD (zeta' bo)) = 64 := by
  show Module.finrank B32 (AdjoinRoot (aeval splitD.sg (minpoly B32 (zeta' bo)))) = 64
  rw [(AdjoinRoot.powerBasis' (foldMod_monic bo ha)).finrank, AdjoinRoot.powerBasis'_dim,
    foldMod_natDegree bo ha]

theorem finrank_mod (o : (shortD b).Coins) : Module.finrank B32 ((shortD b).Mod o) = 644 := by
  rw [← (Module.AEval.of B32 (Fin 161 → E2) fun l ↦ (o l).1.1).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_B32]


theorem card_hom_le (o : (shortD b).Coins) (bo : OutD) (ha : admD bo) :
    Fintype.card (((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row128) → B32) →ₗ[B32]
      Fin 1 → B32) ≤ Fintype.card (Fin (176 + 1) → E2) := by
  have : Module.Finite B32 ((shortD b).Mod o) := Module.Finite.of_finite
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := B32), Module.finrank_linearMap, Module.finrank_prod,
    Module.finrank_prod, finrank_mod, finrank_foldMod bo ha, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_B32, Fintype.card_fun, card_E2]
  have e0 : Fintype.card (∅ : Finset Row128) = 0 := by simp
  rw [e0, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]

open Classical in

theorem card_bad_le_of_inj {A C : Type} [Fintype A] [Fintype C] (enc : A → C)
    (hinj : Function.Injective enc) (hc : Fintype.card C ≤ Fintype.card A) (bad : C → Prop) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) :
    ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (Fintype.card A : ℝ≥0∞) := by
  classical
  have h1 : (Finset.univ.filter fun a ↦ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha) hinj.injOn
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ bad (enc a)).card = 0 by omega, Nat.cast_zero]; exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  have key : ((Finset.univ.filter fun a ↦ bad (enc a)).card : ℝ) ≤ ε * (Fintype.card A : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * Fintype.card A := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card A), ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key



theorem liftV_injective : Function.Injective (liftV b) := by
  intro χ χ' h
  simp only [liftV, Prod.mk.injEq] at h
  have h1 := Polynomial.map_injective _ (algebraMap B32 E2).injective h.1
  have h2 : χ.2 = χ'.2 := by
    rw [← coordTuple_liftT b χ.2, ← coordTuple_liftT b χ'.2, h.2]
  exact Prod.ext h1 h2

theorem liftV_zero : liftV b 0 = (0, 0) := by
  simp only [liftV, Prod.fst_zero, Prod.snd_zero, Polynomial.map_zero, Prod.mk.injEq, true_and]
  funext r
  simp [liftT]

theorem liftV_smul (f : B32[X]) (φ : Vec B32 Row128) :
    liftV b (f • φ) = (f.map (algebraMap B32 E2) * (liftV b φ).1,
      fun u ↦ f.map (algebraMap B32 E2) * (liftV b φ).2 u) := by
  simp only [liftV, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.map_mul, Prod.mk.injEq,
    true_and]
  funext r
  simp only [liftT, Pi.smul_apply, smul_eq_mul, Polynomial.map_mul, mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring

theorem fitsAt_of_fits (g : Wd E2 (2 ^ 22) (0 + 5)) (φ : Vec B32 Row128) (hm : φ.1.Monic)
    (hn : nrm 591 φ ≤ 3) (x : Fin (2 ^ 22)) (hx : Fits (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) φ x) :
    FitsAt (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g (liftV b φ).1 (liftV b φ).2 x := by
  have hn' : max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 591) ≤ 3 := hn
  have hb : φ.1.natDegree ≤ 3 ∧ ∀ u, (φ.2 u).natDegree ≤ 591 + 3 := ⟨(le_max_left _ _).trans hn', fun u ↦ by
    have := (Finset.le_sup (f := fun i ↦ (φ.2 i).natDegree - 591) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  have := (Lvm6.Whir.PQ.p16 b g {x} φ.1 φ.2 591 3 hm (fun y hy u ↦ by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx u) hb).1.2 x (Finset.mem_singleton_self x)
  exact this

set_option maxRecDepth 8000 in
theorem agrees_of_agreeSet (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (176 + 1) → E2) (rv : List E2) (p : Fin (2 ^ 22))
    (hp : p ∈ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ)) :
    Agrees rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
      (fun i ↦ ((shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo)
      (genc b (coinD b s) bo γ) (respG rv) p := by
  rw [agreeSet, mem_filter] at hp
  have h := hp.2
  rw [qwD, RespD, domE_eq_domB 22 (by norm_num), eval_map,
    eval₂_at_apply] at h
  intro a
  have ha0 : a = 0 := Subsingleton.elim _ _
  subst ha0
  apply Subtype.val_injective
  have e1 : (respG rv 0 : B32[X]) = respB rv := rfl
  rw [e1]
  exact h



attribute [local instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin

set_option maxRecDepth 8000 in

theorem gammaGood_of_found (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (176 + 1) → E2)
    (hg : ∃ φs, GoodPhi b g (coinD b s) (ansD b s v) φs)
    (hF : Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
      ((shortD b).psi (coinD b s)) (ansD b s v) (psD b bo) (vD bo) hg.choose
      (genc b (coinD b s) bo γ)) :
    GammaGood (N2 b) g s v bo γ := by
  intro rv S hS hc
  have hS' : S ⊆ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ) :=
    hS
  obtain ⟨φ, hφ, ⟨hn, hm⟩, hd, hne, hmul⟩ := hF (respG rv) S
    (fun p _ q _ h ↦ domB_injective 22 (by norm_num) h) hc
    (fun p hp ↦ agrees_of_agreeSet b g s v bo γ rv p (hS' hp))
  have hφs : hg.choose = some φ := Option.mem_def.1 hφ
  have hcand := hg.choose_spec.1 φ hφ
  have hnm : nmD b g s v = some (liftV b φ) := by
    rw [nmD, dif_pos hg, hφs]
    simp only [Option.filter, Option.map]
    rw [if_pos (by simpa using hn)]
  refine ⟨(liftV b φ).1, (liftV b φ).2, hnm, ?_, ⟨φ, rfl, hd⟩, ?_, ?_⟩
  · classical
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (le_trans (Nat.le_add_left _ _) hm)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, fun hfit ↦ hx.2 (fitsAt_of_fits b g φ hcand.1.1 hn x hfit)⟩
  · obtain ⟨χ, hχ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨liftV b χ, ?_, fun h ↦ h0 (liftV_injective b (h.trans (liftV_zero b).symm))⟩
    show liftV b χ ∈ kerD b g s v bo γ S
    exact ⟨χ, hχ, rfl⟩
  · intro χ hχ
    have hχ' : χ ∈ kerD b g s v bo γ S := hχ
    obtain ⟨χ', hχ', rfl⟩ := hχ'
    obtain ⟨f, rfl⟩ := hmul χ' hχ'
    exact ⟨f.map (algebraMap B32 E2), liftV_smul b f φ⟩

open Classical in

theorem card_le_of_injOn {A C : Type} [Fintype A] [Fintype C] (P : A → Prop) (enc : A → C)
    (hinj : Set.InjOn enc {a | P a}) (bad : C → Prop) {ε : ℝ} (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ}
    (hc : Fintype.card C ≤ M) :
    ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  have h1 : (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha.2)
      (fun a ha a' ha' h ↦ hinj (by simp at ha; exact ha.1) (by simp at ha'; exact ha'.1) h)
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : ((Finset.univ.filter fun a ↦ P a ∧ bad (enc a)).card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key



theorem coinD_fst {s : Fin (321 + 1) → E2} (hs : smpOKD s = true) (l : Fin 161) :
    ((coinD b s l).1 : E2) = s (ixi l) := by
  have hall : ∀ l : Fin 161, (s (ixi l)).im ≠ 0 := by
    unfold smpOKD at hs; exact of_decide_eq_true hs
  show ((if h : (s (ixi l)).im ≠ 0 then (⟨s (ixi l), mem_GensD.2 h⟩ : (GensD : Finset E2)) else gen0 :
    (GensD : Finset E2)) : E2) = s (ixi l)
  rw [dif_pos (hall l)]


theorem coinD_injOn : Set.InjOn (coinD b) {s | smpOKD s = true} := by
  intro s hs s' hs' h
  funext k
  have hl : (k : ℕ) / 2 < 161 := by omega
  have h1 := congrArg (fun c ↦ ((c ⟨k / 2, hl⟩).1 : E2)) h
  have h2 := congrArg (fun c ↦ (c ⟨k / 2, hl⟩).2) h
  rw [coinD_fst b hs, coinD_fst b hs'] at h1
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e : ixi ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixi]; omega)
    rwa [e] at h1
  · have e : ixa ⟨k / 2, hl⟩ = k := Fin.ext (by simp [ixa]; omega)
    rw [← e]; exact h2

theorem card_coins_le : Fintype.card (shortD b).Coins ≤ Fintype.card E2 ^ (321 + 1) := by
  rw [Fintype.card_pi]
  have : ∀ l : Fin 161, Fintype.card (((shortD b).A l : Finset E2) × E2) ≤ Fintype.card E2 ^ 2 :=
    fun l ↦ by
      rw [Fintype.card_prod, Fintype.card_coe, sq]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc ∏ l : Fin 161, Fintype.card (((shortD b).A l : Finset E2) × E2)
      ≤ ∏ _l : Fin 161, Fintype.card E2 ^ 2 := Finset.prod_le_prod' fun l _ ↦ this l
    _ = Fintype.card E2 ^ (321 + 1) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]


theorem card_le_of_injOn' {A C : Type} [Fintype A] [Fintype C] (T : Finset A) (enc : A → C)
    (hinj : Set.InjOn enc T) (bad : C → Prop) (hbad : ∀ a ∈ T, bad (enc a)) {ε : ℝ}
    (hε : PolyMultLevels.Pr bad ≤ ε) {M : ℕ} (hc : Fintype.card C ≤ M) :
    (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ε * (M : ℝ≥0∞) := by
  classical
  have h1 : T.card ≤ (Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp; exact hbad a ha) hinj
  have hε0 : 0 ≤ ε := le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have : (Finset.univ.filter bad).card = 0 := by
      have := Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show T.card = 0 by omega, Nat.cast_zero]
    exact zero_le
  have hPr : ((Finset.univ.filter bad).card : ℝ) ≤ ε * Fintype.card C := by
    have := hε
    rw [PolyMultLevels.Pr, div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key : (T.card : ℝ) ≤ ε * (M : ℝ) :=
    calc _ ≤ ((Finset.univ.filter bad).card : ℝ) := by exact_mod_cast h1
      _ ≤ ε * Fintype.card C := hPr
      _ ≤ ε * M := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key


theorem of_mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : p a :=
  ((@Finset.mem_filter α p inst s a).1 h).2

open Classical in

theorem smpGood_of (g : Wd E2 (2 ^ 22) (0 + 5)) (s : Fin (321 + 1) → E2)
    (hgood : ∀ v : (shortD b).Mod (coinD b s), ∃ φs, GoodPhi b g (coinD b s) v φs) :
    SmpGood (N2 b) g s := by
  intro v bo ha
  have hg := hgood (ansD b s v)
  have hP := hg.choose_spec.2 (FoldMod splitD (zeta' bo)) (P18.bf_gap splitD (zeta'_im ha)) (psD b bo) (vD bo)
  have hc : Fintype.card (((shortD b).Mod (coinD b s) × FoldMod splitD (zeta' bo)) ×
      ((∅ : Finset Row128) → B32) →ₗ[B32] Fin 1 → B32) ≤ Fintype.card E2 ^ (176 + 1) :=
    (card_hom_le b (coinD b s) bo ha).trans (by rw [Fintype.card_fun, Fintype.card_fin])
  refine (card_le_of_injOn' _ (fun γ ↦ genc b (coinD b s) bo γ) (fun γ _ γ' _ h ↦ genc_inj b _ bo ha h) _
    (fun γ hγ hF ↦ (of_mem_filter' hγ) (gammaGood_of_found b g s v bo γ hg hF)) hP hc).trans
    (le_of_eq ?_)
  push_cast
  rfl

open Classical in

theorem names_D (g : Wd E2 (2 ^ 22) (0 + 5)) :
    PolyMultLevels.Pr (fun o : (shortD b).Coins ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs) ≤
      dy rowD.t₁ :=
  Wide.p2_names b ∅ g

theorem smpOK_N2 : (N2 b).smpOK = smpOKD := rfl

open Classical in

theorem smpCount_V2 : SmpCount (N2 b) := by
  intro g
  refine (card_le_of_injOn' _ (coinD b)
    (fun s hs s' hs' h ↦ coinD_injOn b (smpOK_N2 b ▸ (of_mem_filter' hs).1) (smpOK_N2 b ▸ (of_mem_filter' hs').1) h)
    (fun o ↦ ¬ ∀ v : (shortD b).Mod o, ∃ φs, GoodPhi b g o v φs)
    (fun s hs h ↦ (of_mem_filter' hs).2 (smpGood_of b g s h)) (names_D b g) (card_coins_le b)).trans
    (le_of_eq ?_)
  push_cast
  rfl

end Lvm6.Whir.PQ.TermP2

end
section
namespace Lvm6.Whir.PQ.TermP1
open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ.CNPD
open LeanVM.Protocol.Compile
open scoped ENNReal
set_option maxRecDepth 32000
set_option maxHeartbeats 600000
variable (b : Module.Basis (Fin 4) B32 E2)
theorem pvD_eq (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (wd0 : ℕ)
    (Wc : LeanVM.Protocol.Compile.Word) (hcs : cs[1]? = some (22, wd0, Wc)) (s : Fin (303 + 1) → E2)
    (v : List E2) (bo : OutD) (γ : Fin (167 + 1) → E2) (ps : Fin 9 → Fin (2 ^ 22)) (rows : List (List K))
    (r : Fin 9) (hrow : rows.getD r.val [] = Wc (ps r).val) :
    pvD b s v bo γ ps rows r = qwD b (Lvm6.Subfield32.Deployed.wordE false 1 (0 + 5) 22 cs) s v bo γ (ps r) := by
  refine Eq.trans ?_ (qwD_col b _ s v bo γ (ps r)).symm
  unfold pvD
  congr 1
  funext u _
  simp only [Lvm6.Subfield32.Deployed.wordE, hcs, Lvm6.Subfield32.Deployed.rowAt, hrow,
    Nat.mod_eq_of_lt (ps r).isLt]

set_option maxRecDepth 8000 in

theorem hcom_V2 : ∀ cs wd0 Wc, cs.length = (V2 b).i + 1 → cs[(V2 b).i]? = some (22, wd0, Wc) →
    ∀ s v bo γ ps rows (r : Fin (V2 b).t), rows.length = (V2 b).t → rows.getD r.val [] = Wc (ps r).val →
      (V2 b).pv s v bo γ ps rows r = (V2 b).N.qw ((V2 b).word cs) s v bo γ (ps r) :=
  fun cs wd0 Wc _ hcs s v bo γ ps rows r _ hrow ↦ pvD_eq b cs wd0 Wc hcs s v bo γ ps rows r hrow


theorem hdom_V2 : ∀ j, (V2 b).N.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j) := fun _ ↦ rfl

theorem hc_V2 : 0 < Lvm6.Params17BS.mchgDrawC (V2 b).i := by show 0 < Lvm6.Params17BS.mchgDrawC 1; decide
theorem hch_V2 : Lvm6.Params17BS.mchgDrawC (V2 b).i * 22 ≤ 128 := by
  show Lvm6.Params17BS.mchgDrawC 1 * 22 ≤ 128; decide
theorem ht_V2 : (V2 b).t ≤ ((V2 b).kq + 1) * Lvm6.Params17BS.mchgDrawC (V2 b).i := by
  show 9 ≤ (1 + 1) * Lvm6.Params17BS.mchgDrawC 1; decide
theorem hpos_V2 : (V2 b).pos = posE2 22 (Lvm6.Params17BS.mchgDrawC (V2 b).i) ((V2 b).kq + 1) (V2 b).t
    (hc_V2 b) (ht_V2 b) := rfl
theorem hA_V2 : 2 ≤ (V2 b).N.Θ := by show 2 ≤ 1288; norm_num
theorem hTγ_V2 : (V2 b).Tγ ≤ 2 ^ 64 := by show (2 : ℕ) ^ 60 ≤ 2 ^ 64; norm_num
theorem hTq_V2 : (V2 b).Tq ≤ 2 ^ 64 := by show 2220641374847 ≤ 2 ^ 64; norm_num

open Lvm6.Whir (mchgX) in

def FinHX : Prop :=
  ∀ x, eTermθ (2220641374847) 9 (2 ^ 22) 1288 x ≤
    eTermθ (2220641374847) 9 (2 ^ 22) 1288 0 + mchgX (Function.update (fun _ => (0, 0)) 1 (x, 0))
open Lvm6.Whir (mchgX mchgEps1 mchgW1 treeA treeW treeH thrP) in

theorem finHX_holds : FinHX := by
  intro x
  have eA : treeA 1 = 1288 := by decide
  have eW : treeW 1 = 9 := by decide
  have eH : treeH 1 = 22 := by decide
  have eT : Lvm6.Params17BS.mchgQT.getD 1 0 = 2220641374847 := by decide
  have key : ∀ x, eTermθ (2220641374847) 9 (2 ^ 22) 1288 x = mchgEps1 1 * mchgW1 1 x := by
    intro x
    have hne : ((treeA 1 - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Lvm6.Whir.treeA_cast_ne_zero (by norm_num)
    unfold eTermθ mchgEps1 mchgW1
    rw [eA] at hne ⊢
    rw [eW, eH, eT, mul_assoc, ← mul_pow]
    congr 2
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]
  refine le_of_eq ?_
  rw [key, key, Lvm6.Whir.mchgW1_zero (by norm_num), Lvm6.Whir.mchgX_update (by norm_num),
    Lvm6.Whir.mchgP2_zero, tsub_self, mul_zero, add_zero]
  conv_lhs => rw [← add_tsub_cancel_of_le (Lvm6.Whir.one_le_mchgW1 (i := 1) (by norm_num) x)]
  ring


open Lvm6.Whir (treeA treeW) in

theorem finOK_V2 (hinner : Unfolded.InnerASpec (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) Lvm6.Params17BS.εIB_enn (V2 b) 22)
    (hinnerU : Unfolded.InnerASpecU (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) Lvm6.Params17BS.εIB_enn (V2 b) 22) (hX : FinHX) :
    Unfolded.FinOKPQ (h := 22) (WI := Lvm6.Subfield32.Deployed.WtE) (@Unfolded.projected) Lvm6.Params17BS.εIB_enn (V2 b) := by
  have hγ := Wide.gam_esc_le 167
  have hq := RFA.p1_1
  have eA2 : treeA 1 = 1288 := by decide
  have eW2 : treeW 1 = 9 := by decide
  have hM1 := Lvm6.Whir.hM1_at (i := 1) (by norm_num)
  rw [eA2, eW2] at hM1
  exact {
    hTγ := hTγ_V2 b
    hTq := hTq_V2 b
    hsmp := smpCount_V2 b
    heγ := lt_of_le_of_lt hγ Lvm6.Params17BS.εIB_lt_one
    heγT := hγ
    hinner := hinner
    hinnerU := hinnerU
    hc := hc_V2 b
    hch := hch_V2 b
    ht := ht_V2 b
    hpos_eq := hpos_V2 b
    hA := hA_V2 b
    heq := lt_of_le_of_lt hq Lvm6.Params17BS.εIB_lt_one
    heqT := hq
    hX := hX
    hM1 := hM1
    hcom := hcom_V2 b
    hdom := hdom_V2 b }


end Lvm6.Whir.PQ.TermP1

end
