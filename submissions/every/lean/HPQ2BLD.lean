/-
  EV-HPQ2 Submodule 2E: `HPQ2BLD` — `XIR` Eden builder infrastructure (`Int`, `BLD` `tau_fmt`/
  `QwClosed`, `BLDMap`, `BLDConv`, `E2Kit`, `MQ`/`MQP`, `ScanDsl`, `BLDKer`..`BLDAlg`, `BLDConvL/M`,
  `BLDZero`, `BLDW`, `Write`, `Decode`/`ProofsBLDb`, `Rep`, `MS`, `MF`..`MF7`, `BuildOK`,
  `BLDMatIface`, `ML1`..`ML3`, `MatSF`, `BLDFinalSF`) ported to `every` (`M = 22`) Level 2 `H-PQ2`
  (`m = 9`, `Θ = 1024`, `d = 511`, `dD = 512`, `nr = 384`, `n = 2^17`, `16` lanes = `Row64`,
  `ℓ = 80`, `γ = 96`, `g = 256` `K`-words, `mem6 = 2^31`, `wB6 2`, `bDep`).
-/
import HPQ2Inner
import Lvm6XTop
import Lvm6XDescFold

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

-- ===== RunFinPQ and SysOKPQ at every L2 (chalE2 + Lvm6.K.kReads) =====
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open RecursionFast Lvm.X Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile

variable {WI : WtIface E2}

/-- A level-2 run (`chalE2.grp` + `Lvm6.K.kReads`). -/
def RunFinPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (w : WI.Wt (0 + ℓ)) (σ : E2) (s : Fin (ks + 1) → E2)
    (v : List E2) (l : List Ev) (b : V.β) (γv : List E2) (rv : List K) : Prop :=
  ∃ l₁ l₃ l₄ l₅, l = l₁ ++ (l₃ ++ (l₄ ++ l₅)) ∧ (V.inner w σ s v).after l₁ = some (.ret b) ∧
    (chalE2.grp V.gγ V.N.kg).after l₃ = some (.ret γv) ∧
    (Lvm6.K.kReads V.N.nr).after l₄ = some (.ret rv)

/-- The level-2 system is laid out (`In2PQ` of `V.N.ker` on a `Θ`-subset `S` of `agreeSet`). -/
def SysOKPQ {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks) (lay : X2Lay) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (s : Fin (ks + 1) → E2) (v : List E2) (l : List Ev) :
    Prop :=
  ∀ w σ bo γv rv, RunFinPQ V w σ s v l bo γv rv →
    V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv))).card →
    ∃ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv)) ∧
      S.card = V.N.Θ ∧ In2PQ V lay s₀ (V.word (cs.take (V.i + 1))) S
        (V.N.ker (V.word (cs.take (V.i + 1))) s v bo (gv γv) S)

end Lvm6.Whir.PQ
end

-- ===== module Int (every L2 deployed solver wrapper) =====
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Int
open Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ.X13 Lvm.X RecursionFast

def layD : X2Lay := layPQ2_17
def sBD : ℕ := sBPQ2_17
def x2PD : XIR := x2PQ2_17

theorem x2Price : cost x2PD 0 ≤ 300000000000 ∧ sizeIR x2PD ≤ 60000 := pricePQ2_17

theorem x2StepF_D (I : Array RecursionFast.Word) (nO : ℕ) :
    X2StepF I x2PD layD.L2 514 nO layD.lo (TermP1.V2 bFmt) (In2PQ (TermP1.V2 bFmt) layD) :=
  x2StepF_x2P I layD 514 nO sBD (TermP1.V2 bFmt) rfl (by change 511 + 3 ≤ 514; decide) layoutPQ2_17

end Lvm6.Whir.PQ.Int
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.BLD

open LeanVM.Parameters Module Lvm6.PQFields Lvm6.Subfield32

/-- **FORMAT §0's `BASIS[32 + i] = x·BASIS[i]`** on the machine words. -/
theorem coordinates_x : ∀ i : Fin 32, Lvm.FK.x * (⟨(coordinates[i.val]!).toUInt64⟩ : Lvm.FK) =
    ⟨(coordinates[32 + i.val]!).toUInt64⟩ := by
  decide +kernel

theorem ofBits_eq_toBF64 (c : ℕ) : K.ofBits c = Lvm.FK.toBF64 ⟨c.toUInt64⟩ := rfl

/-- `point (2^(32+i)) = x·point (2^i)`. -/
theorem point_two_pow_32 (i : ℕ) (hi : i < 32) : point (2 ^ (32 + i)) = xK * point (2 ^ i) := by
  have e1 : point (2 ^ i) = K.ofBits (coordinates[i]!) := by
    rw [point, coordinates_exact ⟨i, by omega⟩]
  have e2 : point (2 ^ (32 + i)) = K.ofBits (coordinates[32 + i]!) := by
    rw [point, coordinates_exact ⟨32 + i, by omega⟩]
  rw [e1, e2, ofBits_eq_toBF64, ofBits_eq_toBF64, xK, ← Lvm.FK.toBF64_mul]
  exact congrArg Lvm.FK.toBF64 (coordinates_x ⟨i, hi⟩).symm

/-- **`point (2^32·h + l) = point l + x·point h`** for `l < 2^32`, `h < 2^32`. -/
theorem point_split : ∀ n ≤ 32, ∀ h < 2 ^ n, ∀ l < 2 ^ 32, point (2 ^ 32 * h + l) = point l + xK * point h := by
  intro n
  induction n with
  | zero =>
    intro _ h hh l _
    obtain rfl : h = 0 := by simpa using hh
    simp
  | succ n ih =>
    intro hn h hh l hl
    by_cases hlt : h < 2 ^ n
    · exact ih (by omega) h hlt l hl
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hu : u < 2 ^ n := by rw [pow_succ] at hh; omega
    have hb : 2 ^ 32 * u + l < 2 ^ (32 + n) := by
      rw [pow_add]
      have : 2 ^ 32 * (u + 1) ≤ 2 ^ 32 * 2 ^ n := Nat.mul_le_mul_left _ hu
      rw [mul_add, mul_one] at this
      omega
    have e : 2 ^ 32 * (2 ^ n + u) + l = 2 ^ (32 + n) + (2 ^ 32 * u + l) := by rw [pow_add]; ring
    rw [e, LeanVM.Protocol.Whir.two_pow_add_eq_xor hb, point_xor, ih (by omega) u hu l hl,
      LeanVM.Protocol.Whir.two_pow_add_eq_xor hu, point_xor, point_two_pow_32 n (by omega)]
    ring

/-- `point ∘ decode` is the identity on words: every `k ∈ K` is `point` of its code. -/
theorem point_decode (k : K) : point (decode k.toBitVec.toNat) = k := by
  rw [point, encode_decode]
  show BF64.ofBitVec (BitVec.ofNat 64 k.toBitVec.toNat) = k
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem decode_lt (k : K) : decode k.toBitVec.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) k.toBitVec.isLt

/-- `point v ∈ B32` for `v < 2^32`, as an element of `B32`. -/
noncomputable def ptK (v : ℕ) (hv : v < 2 ^ 32) : B32 := ⟨algebraMap K E2 (point v), point_mem_B32 hv⟩

/-- The four raw halves of `e`: `lo32, hi32` of `contract(re)`, then of `contract(im)`. -/
def codeHalf (e : E2) (t : Fin 4) : ℕ :=
  (if (t : ℕ) < 2 then decode e.re.toBitVec.toNat else decode e.im.toBitVec.toNat) / 2 ^ (32 * ((t : ℕ) % 2)) %
    2 ^ 32

theorem codeHalf_lt (e : E2) (t : Fin 4) : codeHalf e t < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-- **All four `bFmt` coordinates are expanded raw halves** (FORMAT §0): coordinate `t` of `e` is
`point (codeHalf e t)`. -/
theorem bFmt_coord_code (e : E2) (t : Fin 4) :
    ((bFmt.coord t e : B32) : E2) = algebraMap K E2 (point (codeHalf e t)) := by
  set c := decode e.re.toBitVec.toNat
  set c' := decode e.im.toBitVec.toNat
  have hc := decode_lt e.re
  have hc' := decode_lt e.im
  have hre : point (2 ^ 32 * (c / 2 ^ 32) + c % 2 ^ 32) = e.re := by
    rw [Nat.div_add_mod]; exact point_decode e.re
  have him : point (2 ^ 32 * (c' / 2 ^ 32) + c' % 2 ^ 32) = e.im := by
    rw [Nat.div_add_mod]; exact point_decode e.im
  have l1 : c % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h1 : c / 2 ^ 32 < 2 ^ 32 := by omega
  have l2 : c' % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : c' / 2 ^ 32 < 2 ^ 32 := by omega
  rw [point_split 32 le_rfl _ h1 _ l1] at hre
  rw [point_split 32 le_rfl _ h2 _ l2] at him
  have key : e = ((ptK _ l1 : B32) : E2) + ((ptK _ h1 : B32) : E2) * xE + ((ptK _ l2 : B32) : E2) * omega +
      ((ptK _ h2 : B32) : E2) * (xE * omega) := by
    conv_lhs => rw [eq_re_add_im e, ← hre, ← him]
    simp only [ptK, xE, map_add, map_mul]
    ring
  have := bFmt_repr ![ptK _ l1, ptK _ h1, ptK _ l2, ptK _ h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at this
  rw [Basis.coord_apply]
  conv_lhs => rw [key, this]
  have hm : c / 2 ^ 32 % 2 ^ 32 = c / 2 ^ 32 := Nat.mod_eq_of_lt h1
  have hm' : c' / 2 ^ 32 % 2 ^ 32 = c' / 2 ^ 32 := Nat.mod_eq_of_lt h2
  have q0 : codeHalf e 0 = c % 2 ^ 32 := by simp [codeHalf, c]
  have q1 : codeHalf e 1 = c / 2 ^ 32 := by
    show (if ((1 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((1 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_pos (by decide), show 32 * (((1 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm
  have q2 : codeHalf e 2 = c' % 2 ^ 32 := by simp [codeHalf, c']
  have q3 : codeHalf e 3 = c' / 2 ^ 32 := by
    show (if ((3 : Fin 4) : ℕ) < 2 then c else c') / 2 ^ (32 * (((3 : Fin 4) : ℕ) % 2)) % 2 ^ 32 = _
    rw [if_neg (by decide), show 32 * (((3 : Fin 4) : ℕ) % 2) = 32 from rfl]
    exact hm'
  fin_cases t
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q0).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q1).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q2).symm
  · exact (congrArg (fun n ↦ algebraMap K E2 (point n)) q3).symm

/-- **`τ = bFmt.coord 0` is `pq2.rs`'s `tau`**: `expand(lo32(contract(e.c0)))`. -/
theorem tau_fmt (e : E2) :
    ((bFmt.coord 0 e : B32) : E2) = algebraMap K E2 (point (decode e.re.toBitVec.toNat % 2 ^ 32)) := by
  rw [bFmt_coord_code]
  simp [codeHalf]

end Lvm6.Whir.PQ.BLD
end

-- ===== QwClosed =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1
open LeanVM.Protocol.Compile (Ev)
noncomputable def xiC (s : Fin (159 + 1) → E2) (t : Fin 80) : E2 :=
  if (s (ixi t)).im ≠ 0 then s (ixi t) else omega


def alC (s : Fin (159 + 1) → E2) (t : Fin 80) : E2 := s (ixa t)


def SE (G : (Fin (0 + 4) → Bool) → E2) (α : E2) : E2 := ∑ u, α ^ CNPD.laneN u * G u



noncomputable def LrE (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (G : (Fin (0 + 4) → Bool) → E2) : E2 :=
  ∑ i : Row64, ((b.repr (G i.1) i.2 : B32) : E2) * CNPD.y1 b bo i

noncomputable def VpolE (bo : OutD) : E2[X] :=
  ∑ u : Fin 16, C (bo.V.getD u 0) * (novelB u).map (algebraMap B32 E2)


noncomputable def WpolE (bo : OutD) (γ : Fin (95 + 1) → E2) : E2[X] := (gam0 γ * VpolE bo) %ₘ Nz (zeta' bo)


noncomputable def NhatE (bo : OutD) (x : E2) : E2 := ((WhB 4).map (algebraMap B32 E2)).eval x + bo.ζ


noncomputable def GE (b : Module.Basis (Fin 4) B32 E2) (G : (Fin (0 + 4) → Bool) → E2) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : E2) : E2 :=
  (∑ t : Fin 80, γ ⟨t, by omega⟩ * (SE G (alC s t) + v.getD t 0) / (x + xiC s t)) +
    ((gam0 γ).eval x * LrE b bo G + (WpolE bo γ).eval x) / NhatE bo x


def QwClosed : Prop :=
  ∀ (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2)
    (x : Fin (2 ^ 17)), admD bo →
    qwD bFmt g s v bo γ x =
      ((bFmt.coord 0 (GE bFmt (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2)




end Lvm6.Whir.PQ.BLD
namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1 ProjQuotientTest


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem top_eq {N p D : E2[X]} {x : E2} (hN : N.Monic) (hd : N.natDegree = 16) (hx : N.eval x ≠ 0)
    (hpd : N ∣ (C x - X) * p - D) (g0 : E2[X]) :
    ((g0 * p) %ₘ N).coeff 15 = ((g0 * D) %ₘ N).eval x / N.eval x := by
  set R := (g0 * p) %ₘ N with hR
  set A := (g0 * D) %ₘ N with hA
  have e1 := modByMonic_add_div (g0 * p) N
  have e2 := modByMonic_add_div (g0 * D) N
  have hdvd : N ∣ (C x - X) * R - A := by
    have : (C x - X) * R - A = g0 * ((C x - X) * p - D) - N * ((C x - X) * ((g0 * p) /ₘ N) - (g0 * D) /ₘ N) := by
      linear_combination (C x - X) * e1 - e2
    rw [this]
    exact (dvd_mul_of_dvd_right hpd g0).sub (dvd_mul_right N _)
  obtain ⟨c, hc⟩ := hdvd
  have hRd : R.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * p) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : R = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hAd : A.natDegree ≤ 15 := by
    have := degree_modByMonic_lt (g0 * D) hN
    rw [degree_eq_natDegree hN.ne_zero, hd] at this
    by_cases h0 : A = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hL : ((C x - X) * R - A).natDegree ≤ 16 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by omega))
    have : (C x - X : E2[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  have hcC : c = C (c.coeff 0) := by
    by_cases hc0 : c = 0
    · rw [hc0]; simp
    · have := natDegree_mul hN.ne_zero hc0
      rw [← hc, hd] at this
      exact eq_C_of_natDegree_eq_zero (by omega)
  have h16 : ((C x - X) * R - A).coeff 16 = (N * c).coeff 16 := by rw [hc]
  have hev : ((C x - X) * R - A).eval x = (N * c).eval x := by rw [hc]
  rw [hcC, coeff_mul_C, show (16 : ℕ) = N.natDegree from hd.symm, hN.coeff_natDegree, one_mul] at h16
  rw [hcC, eval_mul, eval_C] at hev
  rw [eval_sub, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, zero_sub] at hev
  have hR16 : R.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hA16 : A.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hd, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, hR16, hA16] at h16
  rw [eq_div_iff hx]
  rw [← h16] at hev
  linear_combination hev




theorem Nz_dvd_gen (z : E2) : Nz z ∣ (aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2) := by
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this


noncomputable def Vrep (o : OutD) : B32[X] :=
  ∑ u : Fin 16, aeval W4B (CNPD.polyOf (zeta' o) (o.V.getD u 0)) * novelB u

theorem basisNovel_coe (u : Fin 16) : ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u := by
  rw [basisNovel, Module.Basis.mk_apply]

variable (b : Module.Basis (Fin 4) B32 E2)


theorem defect_fold (bo : OutD) (u : Row64 → B32) :
    defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)) =
      Ideal.Quotient.mk _ (∑ i, C (u i) * CNPD.MuD b bo i - Vrep bo) := by
  let f := Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))})
  change (∑ i, C (u i) • f (CNPD.MuD b bo i)) - (1 : B32[X]) • f (Vrep bo) =
    f ((∑ i, C (u i) * CNPD.MuD b bo i) - Vrep bo)
  rw [one_smul, map_sub, map_sum]
  exact congrArg (fun z ↦ z - f (Vrep bo)) (sum_congr rfl fun _ _ ↦ rfl)



theorem quo_fold_rep (bo : OutD) (ha : admD bo) (a : B32) (u : Row64 → B32) (p : B32[X])
    (hp : Ideal.Quotient.mk _ p = quo (psD b bo) (vD bo) a u) :
    Nz (zeta' bo) ∣ (C (algebraMap B32 E2 a) - X) * p.map (algebraMap B32 E2) -
      (∑ i, C (u i) * CNPD.MuD b bo i - Vrep bo).map (algebraMap B32 E2) := by
  have hg : ∀ v : FoldMod splitD (zeta' bo), (C a - X : B32[X]) • v = 0 → v = 0 :=
    ((P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)).lin' a
  have hsm := smul_inv hg (defect (psD b bo) (vD bo) (1, fun i ↦ C (u i)))
  change (C a - X : B32[X]) • quo (psD b bo) (vD bo) a u = _ at hsm
  have e : (C a - X : B32[X]) • (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) p) =
      Ideal.Quotient.mk _ ((C a - X) * p) := rfl
  rw [← hp, e, defect_fold, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hsm
  have h2 := (Nz_dvd_gen (zeta' bo)).trans (Polynomial.map_dvd (algebraMap B32 E2) hsm)
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X] at h2


theorem Nz_eval (z : E2) (a : B32) :
    (Nz z).eval (algebraMap B32 E2 a) = algebraMap B32 E2 (W4B.eval a) - z := by
  rw [Nz, eval_sub, eval_C, eval_map, eval₂_at_apply]

theorem Nz_eval_ne {bo : OutD} (ha : admD bo) (a : B32) : (Nz (zeta' bo)).eval (algebraMap B32 E2 a) ≠ 0 := by
  rw [Nz_eval]
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 (W4B.eval a)).im = 0 := im_of_mem_B32 (W4B.eval a).2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub,
    neg_eq_zero] at him
  exact zeta'_im ha him

theorem MuD_cong (bo : OutD) (ha : admD bo) (i : Row64) :
    Nz (zeta' bo) ∣ (CNPD.MuD b bo i).map (algebraMap B32 E2) - C (CNPD.y1 b bo i) := by
  have := Nz_dvd (zeta' bo) (CNPD.polyOf (zeta' bo) (CNPD.y1 b bo i))
  rwa [Lvm6.Whir.PQ.Inner17.polyOf_spec (zeta'_im ha)] at this

theorem D_cong (bo : OutD) (ha : admD bo) (u : Row64 → B32) :
    Nz (zeta' bo) ∣ (∑ i, C (u i) * CNPD.MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * CNPD.y1 b bo i) - VpolE bo) := by
  have key : (∑ i, C (u i) * CNPD.MuD b bo i - Vrep bo).map (algebraMap B32 E2) -
      (C (∑ i, (u i : E2) * CNPD.y1 b bo i) - VpolE bo) =
      ∑ i, C (u i : E2) * ((CNPD.MuD b bo i).map (algebraMap B32 E2) - C (CNPD.y1 b bo i)) -
        ∑ w : Fin 16, (novelB w).map (algebraMap B32 E2) *
          ((aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD w 0))).map (algebraMap B32 E2) - C (bo.V.getD w 0)) := by
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Vrep,
      basisNovel_coe, VpolE, map_sum, C_mul, mul_sub, sum_sub_distrib]
    have e0 : ∀ w : Fin 16, (aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD w 0))).map (algebraMap B32 E2) *
        (novelB w).map (algebraMap B32 E2) = (novelB w).map (algebraMap B32 E2) *
        (aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD w 0))).map (algebraMap B32 E2) := fun w ↦ mul_comm _ _
    have e : ∀ w : Fin 16, (novelB w).map (algebraMap B32 E2) * C (bo.V.getD w 0) =
        C (bo.V.getD w 0) * (novelB w).map (algebraMap B32 E2) := fun w ↦ mul_comm _ _
    have e2 : ∀ i, algebraMap B32 E2 (u i) = (u i : E2) := fun _ ↦ rfl
    simp only [e0, e, e2]
    abel
  rw [key]
  refine (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (MuD_cong b bo ha i) _).sub
    (dvd_sum fun w _ ↦ dvd_mul_of_dvd_right ?_ _)
  have := Nz_dvd (zeta' bo) (CNPD.polyOf (zeta' bo) (bo.V.getD w 0))
  rwa [Lvm6.Whir.PQ.Inner17.polyOf_spec (zeta'_im ha)] at this


theorem degree_gam0 (γ : Fin (95 + 1) → E2) : (gam0 γ).degree < 16 := by
  have h := degree_gam0_sub γ 0
  have h0 : gam0 0 = 0 := by simp [gam0]
  rwa [h0, sub_zero] at h

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem A_eq (bo : OutD) (γ : Fin (95 + 1) → E2) (Lr : E2) (Dm : E2[X])
    (h : Nz (zeta' bo) ∣ Dm - (C Lr - VpolE bo)) :
    (gam0 γ * Dm) %ₘ Nz (zeta' bo) = C Lr * gam0 γ - WpolE bo γ := by
  have h' : Nz (zeta' bo) ∣ gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) := by
    have e : gam0 γ * Dm - (C Lr * gam0 γ - gam0 γ * VpolE bo) = gam0 γ * (Dm - (C Lr - VpolE bo)) := by ring
    rw [e]; exact dvd_mul_of_dvd_right h _
  rw [modByMonic_congr (Nz_monic _) h', sub_modByMonic, WpolE]
  congr 1
  refine (modByMonic_eq_self_iff (Nz_monic _)).2 ?_
  rw [degree_eq_natDegree (Nz_monic _).ne_zero, natDegree_Nz]
  exact (degree_mul_le _ _).trans_lt (by
    have := degree_gam0 γ
    refine (add_le_add_left (degree_C_le (a := Lr)) _).trans_lt ?_
    rw [add_comm, add_zero]; exact_mod_cast this)


theorem fold_val (bo : OutD) (ha : admD bo) (γ : Fin (95 + 1) → E2) (a : B32) (u : Row64 → B32) :
    lamQ (zeta' bo) (gam0 γ) (quo (psD b bo) (vD bo) a u) =
      cE * ((C (∑ i, (u i : E2) * CNPD.y1 b bo i) * gam0 γ - WpolE bo γ).eval (algebraMap B32 E2 a) /
        (Nz (zeta' bo)).eval (algebraMap B32 E2 a)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (quo (psD b bo) (vD bo) a u)
  rw [← hp, lamQ_mk]
  simp only [lamT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [top_eq (Nz_monic _) (natDegree_Nz _) (Nz_eval_ne ha a) (quo_fold_rep b bo ha a u p hp),
    A_eq bo γ _ _ (D_cong b bo ha u)]


theorem coinD_xi (s : Fin (159 + 1) → E2) (t : Fin 80) : ((coinD b s t).1 : E2) = xiC s t := by
  by_cases h : (s (ixi t)).im ≠ 0 <;> simp [coinD, xiC, h, gen0]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem xiC_im (s : Fin (159 + 1) → E2) (t : Fin 80) : (xiC s t).im ≠ 0 := by
  unfold xiC
  split_ifs with h
  · exact h
  · rw [omega_im]; exact one_ne_zero

theorem ring_inverse_pi {n : ℕ} (h : Fin n → E2) (hh : ∀ t, h t ≠ 0) (t : Fin n) :
    Ring.inverse h t = (h t)⁻¹ := by
  have hu : IsUnit h := Pi.isUnit_iff.2 fun t ↦ (hh t).isUnit
  have := congrFun (Ring.inverse_mul_cancel h hu) t
  simp only [Pi.mul_apply, Pi.one_apply] at this
  exact eq_inv_of_mul_eq_one_left this

theorem sub_xiC_ne (s : Fin (159 + 1) → E2) (a : B32) (t : Fin 80) : algebraMap B32 E2 a - xiC s t ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  have h0 : (algebraMap B32 E2 a).im = 0 := im_of_mem_B32 a.2
  rw [QuadraticAlgebra.im_sub, h0, QuadraticAlgebra.im_zero, zero_sub, neg_eq_zero] at him
  exact xiC_im s t him


theorem sample_val (s : Fin (159 + 1) → E2) (v : List E2) (γ : Fin (95 + 1) → E2) (a : B32) (u : Row64 → B32) :
    rfun γ ((Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (coinD b s l).1.1).symm
      (quo ((CNPD.shortD b).psi (coinD b s)) (ansD b s v) a u)) =
    ∑ t : Fin 80, γ ⟨t, by omega⟩ *
      ((∑ i, (u i : E2) * (b i.2 * alC s t ^ CNPD.laneN i.1) - v.getD t 0) / (algebraMap B32 E2 a - xiC s t)) := by
  have hg : Gap B32 (Module.AEval B32 (Fin 80 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((CNPD.shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  rw [show (CNPD.shortD b).psi (coinD b s) = fun i ↦ Module.AEval.of B32 (Fin 80 → E2) (fun l ↦ (coinD b s l).1.1)
      (fun l ↦ b i.2 * (coinD b s l).2 ^ CNPD.laneN i.1) from rfl, ansD, quo_alg hg, LinearEquiv.symm_apply_apply]
  simp only [rfun, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun t _ ↦ congrArg (γ _ * ·) ?_
  have hne : ∀ t, ((algebraMap B32 (Fin 80 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t ≠ 0 := fun t ↦ by
    rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi]; exact sub_xiC_ne s a t
  rw [Pi.mul_apply, ring_inverse_pi _ hne t, div_eq_mul_inv, Pi.sub_apply,
    show ((algebraMap B32 (Fin 80 → E2) a) - fun l ↦ ((coinD b s l).1 : E2)) t = algebraMap B32 E2 a - xiC s t by
      rw [Pi.sub_apply, Pi.algebraMap_apply, coinD_xi], Finset.sum_apply]
  refine congrArg (· * _) (congrArg (· - _) (sum_congr rfl fun i _ ↦ ?_))
  rw [Pi.smul_apply]; rfl


theorem S_eq (g : Wd E2 (2 ^ 17) (0 + 4)) (x : Fin (2 ^ 17)) (α : E2) :
    ∑ i : Row64, ((rereadU b g x i : B32) : E2) * (b i.2 * α ^ CNPD.laneN i.1) = SE (fun u ↦ g u x) α := by
  rw [SE, Fintype.sum_prod_type]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  conv_rhs => rw [leaf_eq_sum b g ℓ x, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Subfield.smul_def, smul_eq_mul, show rereadU b g x (ℓ, j) = rereadW b g (ℓ, j) x from rfl]
  generalize ((rereadW b g (ℓ, j) x : B32) : E2) = c
  generalize b j = d
  generalize α ^ CNPD.laneN ℓ = e
  ring

theorem Lr_eq (g : Wd E2 (2 ^ 17) (0 + 4)) (x : Fin (2 ^ 17)) (bo : OutD) :
    ∑ i : Row64, ((rereadU b g x i : B32) : E2) * CNPD.y1 b bo i = LrE b bo (fun u ↦ g u x) := by
  rfl

theorem qwD_closed (g : Wd E2 (2 ^ 17) (0 + 4)) (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (x : Fin (2 ^ 17)) (ha : admD bo) :
    qwD b g s v bo γ x =
      ((b.coord 0 (GE b (fun u ↦ g u x) s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x))) : B32) : E2) := by
  have hg1 : Gap B32 (Module.AEval B32 (Fin 80 → E2) fun l ↦ (coinD b s l).1.1) 2 :=
    gap_pi fun t ↦ by
      rw [P17a.natDegree_minpoly_of_gen ((CNPD.shortD b).gen t _ (coinD b s t).1.2)]; norm_num
  have hg2 : Gap B32 (FoldMod splitD (zeta' bo)) 2 := (P18.bf_gap splitD (zeta'_im ha)).mono (by norm_num)
  unfold qwD
  refine congrArg (fun e : B32 ↦ (e : E2)) ?_
  rw [ProjQuotientTest.word, quo_pair hg1 hg2]
  simp only [genc, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearEquiv.coe_coe]
  rw [sample_val, fold_val b bo ha]
  refine congrArg (b.coord 0) ?_
  set xB := domB 17 (by norm_num) x with hxB
  rw [GE, show algebraMap K E2 (Lvm6.Subfield32.point x) = algebraMap B32 E2 xB from rfl]
  simp only [S_eq b g x]
  rw [Lr_eq b g x bo]
  have hN := Nz_eval_ne ha xB
  rw [Nz_eval, zeta'] at hN ⊢
  have hc : algebraMap B32 E2 (cB 4) = cE := rfl
  have hc0 := cE_ne_zero
  rw [NhatE, eval_map, eval₂_at_apply, WhB, eval_mul, eval_C, map_mul, map_inv₀, hc, eval_sub, eval_mul, eval_C]
  simp only [CharTwo.sub_eq_add] at hN ⊢
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ ↦ (mul_div_assoc _ _ _).symm) ?_
  have hN' : cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ ≠ 0 := by
    intro h0
    apply hN
    have : algebraMap B32 E2 (eval xB W4B) + cE * bo.ζ = cE * (cE⁻¹ * algebraMap B32 E2 (eval xB (vanB 4)) + bo.ζ) := by
      rw [W4B]; field_simp
    rw [this, h0, mul_zero]
  rw [W4B] at hN ⊢
  field_simp



theorem qwClosed : QwClosed := fun g s v bo γ x ha ↦ qwD_closed bFmt g s v bo γ x ha


/-- **16-lane collapse of `LrE`**: since `y1 b bo (u, t) = eqAt (bo.rs.take 4) (laneN u) * b t`,
summing over `Row64 = (Fin 4 → Bool) × Fin 4` collapses by `b.sum_repr` to 16 `E2` lanes! -/
theorem LrE_eq_lanes (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (G : (Fin (0 + 4) → Bool) → E2) :
    LrE b bo G = ∑ u : Fin (0 + 4) → Bool, eqAt (bo.rs.take 4) (CNPD.laneN u) * G u := by
  rw [LrE, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have hrep : ∑ t : Fin 4, ((b.repr (G u) t : B32) : E2) * b t = G u := by
    simpa [Subfield.smul_def, smul_eq_mul] using b.sum_repr (G u)
  calc ∑ t : Fin 4, ((b.repr (G u) t : B32) : E2) * CNPD.y1 b bo (u, t)
      = eqAt (bo.rs.take 4) (CNPD.laneN u) * ∑ t : Fin 4, ((b.repr (G u) t : B32) : E2) * b t := by
          rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_; simp only [CNPD.y1]; ring
    _ = eqAt (bo.rs.take 4) (CNPD.laneN u) * G u := by rw [hrep]

end Lvm6.Whir.PQ.BLD
end

-- ===== module BLDMap (mem6 = 2^31) =====
section
namespace Lvm6.Whir.PQ.BLD
def scB : ℕ := 1900000000
def xsB : ℕ := scB
def scS : ℕ := scB + 2048
def scM : ℕ := scB + 10000000
def scEnd : ℕ := 2100000000
def mXK : ℕ := scM
def mW : ℕ := scM + 2048
def mStage : ℕ := scM + 4096
def mSF : ℕ := scM + 300000
theorem map_ok : xsB + 1024 ≤ scS ∧ scS < mXK ∧ mXK + 1024 ≤ mW ∧ mW + 1024 ≤ mStage ∧
    mStage + 2 * (96 * 513) ≤ mSF ∧ mSF < scEnd ∧ scEnd ≤ 2 ^ 31 := by decide +kernel
end Lvm6.Whir.PQ.BLD
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module BLDConv =====
section

/-!
# CN-BLD item 4, phase C: the staging's `E2` values to the matrix words

For row `r < 96`, column `j < 441`, the staging value `e` at `mStage + 2(441 r + j)` becomes the four words
`point (codeHalf e t)` at `mA + 441 (4r + t) + j` (`t < 4`): decode `re` and `im` (the inverse shear circuit), take
the low and high `32` bits, encode (the shear circuit).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-! ## Registers -/

/-- . -/ def cvS : ℕ := 144
/-- . -/ def cvD : ℕ := 145
/-- . -/ def cvA : ℕ := 146
/-- . -/ def cvW : ℕ := 150
/-- . -/ def cvW2 : ℕ := 151
/-- . -/ def cvV : ℕ := 152
/-- . -/ def cvM : ℕ := 153
/-- . -/ def cv32 : ℕ := 154
/-- . -/ def c257 : ℕ := 157
/-- . -/ def c514 : ℕ := 158
/-- . -/ def c771 : ℕ := 159
/-- . -/ def c2 : ℕ := 155
/-- . -/ def cvZ : ℕ := 147
/-- . -/ def cvC1 : ℕ := 140
/-- . -/ def cvN1 : ℕ := 141
/-- . -/ def cvC2 : ℕ := 142
/-- . -/ def cvN2 : ℕ := 143

/-- Decode in place. -/ def decW (r : ℕ) : XIR := basisCode r gates.reverse
/-- Encode in place. -/ def encW (r : ℕ) : XIR := basisCode r gates

theorem gatesR_bounded : ∀ g ∈ gates.reverse, g.Good ∧ g.bit < 64 :=
  fun g hg ↦ gates_bounded g (List.mem_reverse.1 hg)

/-! ## Word facts -/

theorem and_mask_toWord {a : ℕ} (ha : a < 2 ^ 64) :
    XOp.and.eval (toWord a) (toWord (2 ^ 32 - 1)) = toWord (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, toNat_toWord (by norm_num), Nat.and_two_pow_sub_one_eq_mod,
    toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]

theorem lok_basis' (r : ℕ) (hr : r < regs) : ∀ gs, LoK (basisCode r gs)
  | [] => by simp [basisCode, LoK]
  | g :: gs => ⟨fun p hp => by
      simp only [shearCode, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [regs] at hr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prim.dst, regs] <;> omega,
    lok_basis' r hr gs⟩

/-! ## Encode and store -/

/-- `encW cvV ; store p cvV` writes `point h` at `x`. -/
theorem encStore_sem (I : Array Word) (s : St) (hM : Inv s.M) {p x h : ℕ} (hp : p ≠ cvV) (hp7 : p ≠ 7)
    (hp8 : p ≠ 8) (hpr : p < regs) (hpT : p ≠ cTmp) (hV : rd s.M cvV = toWord h) (hh : h < 2 ^ 64)
    (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64) (hxs : x < s.M.size) :
    rdK (semXIR I (.seq (encW cvV) (.store p cvV)) s).M x = point h ∧
      (∀ i, i ≠ x → regs ≤ i → rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i = rd s.M i) ∧
      (∀ i < regs, i ≠ cvV → i ≠ 7 → i ≠ 8 → i ≠ cTmp →
        rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i = rd s.M i) ∧
      Inv (semXIR I (.seq (encW cvV) (.store p cvV)) s).M := by
  rw [semXIR_seq]
  set s1 := semXIR I (encW cvV) s with hs1
  have hwf : WF (encW cvV) := basis_wf cvV (by decide) gates
  have hM1 : Inv s1.M := inv_sem I hwf hM
  have hv1 : rd s1.M cvV = toWord (encode h) := by
    rw [hs1, encW, basis_sem cvV (by decide) (by decide) gates gates_bounded I s hM, hV, toNat_toWord hh]; rfl
  have hp1 : rd s1.M p = toWord x := by
    rw [hs1, encW, basis_get cvV p (by decide) hpr hp hp7 hp8 gates I s hM, hP]
  have hsz : x < s1.M.size := by rw [hs1, size_sem]; exact hxs
  obtain ⟨st1, st2, st3⟩ := store_sem I s1 hM1 (v := cvV) hpT (by decide) hp1 hx hx2 hsz
  refine ⟨?_, fun i hi hir ↦ ?_, fun i hi h1 h2 h3 h4 ↦ ?_, st3⟩
  · rw [rdK_toWord (st1.trans hv1)]; rfl
  · rw [st2 i hi (by simp only [cTmp, regs] at *; omega), hs1]
    exact hframeK I _ s (lok_basis' cvV (by decide) gates) i hir
  · rw [st2 i (by omega) h4, hs1, encW, basis_get cvV i (by decide) hi h1 h2 h3 gates I s hM]

/-! ## One half: shift, mask, encode, store -/

/-- `cvV := (cvW >> kr) & mask; cvA := cvD + orr; encode cvV; M[cvA] := cvV`. -/
def halfC (kr orr : ℕ) : XIR :=
  .seq (.blk [.op .shr cvV cvW kr, .op .and cvV cvV cvM, .op .add cvA cvD orr])
    (.seq (encW cvV) (.store cvA cvV))

theorem halfC_wf (kr orr : ℕ) : WF (halfC kr orr) :=
  ⟨by simp [WF, Prim.dst, cvV, cvA], basis_wf cvV (by decide) gates, by simp [WF, cvA, cTmp]⟩

theorem halfC_sem (I : Array Word) (s : St) (hM : Inv s.M) {kr orr w k d o : ℕ} (hor : orr ≠ cvV)
    (hW : rd s.M cvW = toWord w) (hw : w < 2 ^ 64) (hK : rd s.M kr = toWord k) (hk : k < 64)
    (hMk : rd s.M cvM = toWord (2 ^ 32 - 1)) (hD : rd s.M cvD = toWord d) (hO : rd s.M orr = toWord o)
    (hx : regs ≤ d + o) (hx2 : d + o < 2 ^ 64) (hxs : d + o < s.M.size) :
    rdK (semXIR I (halfC kr orr) s).M (d + o) = point (w / 2 ^ k % 2 ^ 32) ∧
      (∀ i, i ≠ cvV → i ≠ cvA → i ≠ 7 → i ≠ 8 → i ≠ cTmp → i ≠ d + o →
        rd (semXIR I (halfC kr orr) s).M i = rd s.M i) ∧
      Inv (semXIR I (halfC kr orr) s).M := by
  rw [halfC, semXIR_seq]
  set s1 := semXIR I (.blk [.op .shr cvV cvW kr, .op .and cvV cvV cvM, .op .add cvA cvD orr]) s with hs1
  have hz : 256 ≤ s.M.size := hM.1
  have hM1 : Inv s1.M := inv_sem I (halfC_wf kr orr).1 hM
  have hsz : s1.M.size = s.M.size := by rw [hs1, semBlk]; simp [runPrims, Prim.run, List.foldl]
  have hv : rd s1.M cvV = toWord (w / 2 ^ k % 2 ^ 32) := by
    rw [hs1, semBlk]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, cvV, cvA, cvW, cvM, cvD]; omega)) only
      [runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hW, hK, rd_set_ne hor.symm, hMk]
    rw [shr_toWord hw hk, and_mask_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hw)]
  have ha : rd s1.M cvA = toWord (d + o) := by
    rw [hs1, semBlk]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, cvV, cvA, cvW, cvM, cvD]; omega)) only
      [runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, rd_set_ne hor.symm, hD, hO, add_toWord]
  have hf1 : ∀ i, i ≠ cvV → i ≠ cvA → rd s1.M i = rd s.M i := fun i h1 h2 ↦ by
    rw [hs1, semBlk]
    refine rd_runPrims_of_not_writes (fun p hp ↦ ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega
  obtain ⟨e1, e2, e3, e4⟩ := encStore_sem I s1 hM1 (p := cvA) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv (by
      exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) ha hx hx2 (hsz ▸ hxs)
  refine ⟨e1, fun i h1 h2 h3 h4 h5 h6 ↦ ?_, e4⟩
  rcases Nat.lt_or_ge i regs with hi | hi
  · rw [e3 i hi h1 h3 h4 h5, hf1 i h1 h2]
  · rw [e2 i h6 hi, hf1 i h1 h2]

/-! ## Frames -/

/-- `M'` agrees with `M` outside `S`. -/
def Fr (M M' : Mem) (S : ℕ → Prop) : Prop := ∀ i, ¬ S i → rd M' i = rd M i

theorem Fr.trans {M1 M2 M3 : Mem} {S T : ℕ → Prop} (h1 : Fr M1 M2 S) (h2 : Fr M2 M3 T) :
    Fr M1 M3 (fun i ↦ S i ∨ T i) := fun i hi ↦ by
  rw [h2 i (fun h ↦ hi (Or.inr h)), h1 i (fun h ↦ hi (Or.inl h))]

theorem Fr.mono {M M' : Mem} {S T : ℕ → Prop} (h : Fr M M' S) (hST : ∀ i, S i → T i) : Fr M M' T :=
  fun i hi ↦ h i (fun h' ↦ hi (hST i h'))

/-! ## Load and decode -/

theorem decode_lt' (w : Word) : decode w.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) w.isLt

/-- `cvW := M[M[pr]]; decode cvW`. -/
def ldDec (pr : ℕ) : XIR := .seq (.load cvW pr) (decW cvW)

theorem ldDec_wf (pr : ℕ) : WF (ldDec pr) := ⟨by simp [WF, cvW], basis_wf cvW (by decide) _⟩

theorem ldDec_sem (I : Array Word) (s : St) (hM : Inv s.M) {pr a : ℕ} (hP : rd s.M pr = toWord a)
    (ha : a < 2 ^ 64) :
    rd (semXIR I (ldDec pr) s).M cvW = toWord (decode (rd s.M a).toNat) ∧
      Fr s.M (semXIR I (ldDec pr) s).M (fun i ↦ i = cvW ∨ i = 7 ∨ i = 8) ∧
      Inv (semXIR I (ldDec pr) s).M := by
  rw [ldDec, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := cvW) (by decide) (by decide) hP ha
  refine ⟨?_, fun i hi ↦ ?_, inv_sem I (basis_wf cvW (by decide) _) l3⟩
  · rw [decW, basis_sem cvW (by decide) (by decide) _ gatesR_bounded I _ l3, l1]; rfl
  · simp only [not_or] at hi
    rcases Nat.lt_or_ge i regs with h | h
    · rw [decW, basis_get cvW i (by decide) h hi.1 hi.2.1 hi.2.2 _ I _ l3, l2 i hi.1]
    · rw [decW, hframeK I _ _ (lok_basis' cvW (by decide) _) i h, l2 i hi.1]

/-! ## One staging entry -/

end Lvm6.Whir.PQ.BLD
end
-- ===== module E2Kit =====
section
-- CN-E2K (H-PQ2 level-2 builder, item 1): the `E2 = Quad K g = GF(2^128)` kit on pairs of `K`
-- registers, in CN-BLD's calling convention (`BLDMap.lean`). New file; imports the dev tree read-only.

/-!
# `E2` arithmetic macros (`List Prim`)

An `E2` value `re + im·ω` (`ω² = 1 + g·ω`, `g = x` the generator of `K`) lives in registers
`r, r + 1` and is read by the dev tree's `Lvm6.X.rdE2 M r = ⟨rdK M r, rdK M (r + 1)⟩`.

## Calling convention (CN-BLD, `BLDMap.lean`)

Operands and results lie in `[24, 255]` (`d + 1 < 256`). A routine writes only the registers
`5 … 23` (the `K` kit: `mulKC` `5 … 8`, `invKC` `5 … 11`; this kit's scratch `12 … 15`) and
`d, d + 1`. `mulE2C`, `invE2C` read every input before they write `d` or `d + 1`, so any aliasing
of the output with the inputs is allowed (`d = a`, `d = b`, `a = b`, overlaps). `addE2C` and
`mulE2KC` are two-statement-per-coordinate forms and need `d ≠ a + 1` (and `d ≠ b + 1`,
resp. `k ∉ {d}`); `d = a`, `d = b` are allowed.

| routine | statements (`length`) | steps as one `.blk` (`2n − 1`) |
|---|---|---|
| `addE2C d a b` | 2 | 3 |
| `mulE2KC d a k` (`E2 × K`) | 14 | 27 |
| `mulE2C d a b` (Karatsuba: 3 products, 1 by `g`) | 35 | 69 |
| `sqE2C d a` (`(a₀² + a₁²) + g a₁² ω`) | 23 | 45 |
| `invE2C d a` (`conj · N⁻¹`, one `K` inverse; `0 ↦ 0`) | 555 | 1109 |

## Statements (for each routine `X`)

* `X_spec`: `Inv M → rdE2 (runPrims (X …) M) d = …` (`invE2C_spec`: `(rdE2 M a)⁻¹`, the field's
  inverse, `0⁻¹ = 0`, i.e. `Ring.inverse`);
* `X_frame`: `i < 5 ∨ 24 ≤ i`, `i ∉ {d, d + 1}` → `rd` unchanged; `X_inv`: `Inv` is preserved;
  `X_dst`: every statement's destination is `≥ 5` (so `≥ 4`, `WF`), `< 24` or in `{d, d + 1}`;
* `len_X`: the statement count, checked by `decide +kernel` on a closed instance (`lens_checked`).

The general layer: `KOp` (a `K` operation: `xor`, `cst`, `mov`, `mulKC`, `invKC`), `kCode`, and
`kSim`: a `KOp` list runs on the memory as the pure `kRun` on register files.
-/

set_option autoImplicit false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X LeanVM.Parameters

namespace E2K

/-! ## `K` operations and their pure semantics -/

/-- A `K` operation on cells. -/
inductive KOp where
  /-- `M[d] := M[a] + M[b]`. -/
  | xor (d a b : ℕ)
  /-- `M[d] := w`. -/
  | cst (d : ℕ) (w : Word)
  /-- `M[d] := M[a]`. -/
  | mov (d a : ℕ)
  /-- `M[d] := M[a] · M[b]` (`mulKC`). -/
  | mul (d a b : ℕ)
  /-- `M[d] := M[a]⁻¹` (`invKC`, `0⁻¹ = 0`). -/
  | inv (d a : ℕ)

namespace KOp

/-- The machine block of an operation. -/
def code : KOp → List Prim
  | xor d a b => [.op .xor d a b]
  | cst d w => [.const d w]
  | mov d a => [.op .or d a a]
  | mul d a b => mulKC d a b
  | inv d a => invKC d a

/-- The destination cell. -/
def dst : KOp → ℕ
  | xor d _ _ => d
  | cst d _ => d
  | mov d _ => d
  | mul d _ _ => d
  | inv d _ => d

/-- Every address is at least `12` (above the field scratch). -/
def Lo : KOp → Prop
  | xor d a b => 12 ≤ d ∧ 12 ≤ a ∧ 12 ≤ b
  | cst d _ => 12 ≤ d
  | mov d a => 12 ≤ d ∧ 12 ≤ a
  | mul d a b => 12 ≤ d ∧ 12 ≤ a ∧ 12 ≤ b
  | inv d a => 12 ≤ d ∧ 12 ≤ a

/-- One operation on a register file with values in `R` (`K` with `c = wK` on the machine). -/
def step {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) (f : ℕ → R) : KOp → ℕ → R
  | xor d a b => Function.update f d (f a + f b)
  | cst d w => Function.update f d (c w)
  | mov d a => Function.update f d (f a)
  | mul d a b => Function.update f d (f a * f b)
  | inv d a => Function.update f d (f a)⁻¹

/-- The statement count of an operation. -/
def len : KOp → ℕ
  | mul .. => 7
  | inv .. => 517
  | _ => 1

theorem len_code : ∀ o : KOp, o.code.length = o.len
  | xor .. => rfl
  | cst .. => rfl
  | mov .. => rfl
  | mul .. => rfl
  | inv d a => len_invKC d a

theorem code_dst : ∀ (o : KOp), ∀ p ∈ o.code, p.dst = o.dst ∨ (5 ≤ p.dst ∧ p.dst < 12)
  | xor .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | cst .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mov .., p, hp => by simp only [code, List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mul d a b, p, hp => by have := mulKC_dst d a b p hp; simp only [dst]; omega
  | inv d a, p, hp => invKC_dst d a p hp

end KOp

/-- The block of a list of operations. -/
def kCode : List KOp → List Prim
  | [] => []
  | o :: os => o.code ++ kCode os

/-- The pure run. -/
def kRun {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) : List KOp → (ℕ → R) → ℕ → R
  | [], f => f
  | o :: os, f => kRun c os (o.step c f)

/-- The statement count. -/
def kLen : List KOp → ℕ
  | [] => 0
  | o :: os => o.len + kLen os

/-- **A list of operations as `XIR`**: one straight-line block. -/
def kIR (os : List KOp) : XIR := .blk (kCode os)

theorem kCode_append (os qs : List KOp) : kCode (os ++ qs) = kCode os ++ kCode qs := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, kCode, ih, List.append_assoc]

theorem kRun_append (os qs : List KOp) (f : ℕ → K) : kRun wK (os ++ qs) f = kRun wK qs (kRun wK os f) := by
  induction os generalizing f with
  | nil => rfl
  | cons o os ih => exact ih _

theorem kLen_append (os qs : List KOp) : kLen (os ++ qs) = kLen os + kLen qs := by
  induction os with
  | nil => simp [kLen]
  | cons o os ih => simp only [List.cons_append, kLen, ih]; omega

theorem len_kCode : ∀ os : List KOp, (kCode os).length = kLen os
  | [] => rfl
  | o :: os => by rw [kCode, List.length_append, KOp.len_code, len_kCode os, kLen]

theorem kCode_dst : ∀ (os : List KOp), ∀ p ∈ kCode os,
    (∃ o ∈ os, p.dst = o.dst) ∨ (5 ≤ p.dst ∧ p.dst < 12)
  | [], p, hp => by simp [kCode] at hp
  | o :: os, p, hp => by
    rcases List.mem_append.1 hp with h | h
    · rcases KOp.code_dst o p h with h' | h'
      · exact Or.inl ⟨o, List.mem_cons_self, h'⟩
      · exact Or.inr h'
    · rcases kCode_dst os p h with ⟨o', ho', h'⟩ | h'
      · exact Or.inl ⟨o', List.mem_cons_of_mem _ ho', h'⟩
      · exact Or.inr h'

/-! ## The `K` routines at any address below the memory size (heap cells included) -/

/-- `mulKC_run` with `d < M.size` in place of `d < regs`. -/
theorem mulKC_run' {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < M.size)
    (ha : 9 ≤ a) (hb : 9 ≤ b) :
    rd (runPrims (mulKC d a b) M) d = mulKW (rd M a) (rd M b) := by
  obtain ⟨hs, h0, h2, h3⟩ := inv_consts hM
  simp only [mulKC, redC, List.cons_append, List.nil_append, runPrims_cons, runPrims_nil,
    Prim.run, cRed, mulKW, redW]
  simp (disch := first | decide | ((try simp only [size_set]); omega)) only [rd_set_self, rd_set_ne, h2,
    eval_clmul, eval_clmulh, eval_xor]

/-- `mulKC_spec` with `d < M.size`. -/
theorem mulKC_spec' {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < M.size)
    (ha : 9 ≤ a) (hb : 9 ≤ b) : rdK (runPrims (mulKC d a b) M) d = rdK M a * rdK M b := by
  rw [rdK, mulKC_run' hM hd hd' ha hb, mulKW_spec]; rfl

/-- `invKC_spec` with `d < M.size`. -/
theorem invKC_spec' {M : Mem} (hM : Inv M) {d a : ℕ} (hd : 12 ≤ d) (hd' : d < M.size) :
    rdK (runPrims (invKC d a) M) d = (rdK M a)⁻¹ := by
  have hs : 11 < M.size := by have := hM.1; simp only [regs] at this; omega
  set x := rdK M a
  have h0 : ChainSt (runPrims [.op .or 9 a a, .op .or 10 9 9] M) x x (rdK M 11) := by
    refine ⟨inv_runPrims (by simp [Prim.dst]) hM, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | ((try simp only [size_set]); omega)) only [runPrims_cons,
        runPrims_nil, Prim.run, rdK, x, rd_set_self, rd_set_ne, eval_or, BitVec.or_self]
  have h1 := (stepC_chain h0 1).1
  have h2 := (stepC_chain h1 1).1
  have h3 := (stepC_chain (copy_chain h2) 3).2
  have h4 := (stepC_chain h3 1).1
  have h5 := (stepC_chain (copy_chain h4) 7).2
  have h6 := (stepC_chain h5 1).1
  have h7 := (stepC_chain (copy_chain h6) 15).2
  have h8 := (stepC_chain h7 1).1
  have h9 := (stepC_chain (copy_chain h8) 31).2
  have h10 := (stepC_chain h9 1).1
  delta invKC
  simp only [runPrims_append]
  rw [mulKC_spec' h10.1 (by omega) (by simp only [size_runPrims]; exact hd') (by omega) (by omega),
    inv_eq_chainK, h10.2.2.1]
  rfl

/-! ## The simulation -/

theorem op_sim (o : KOp) {M : Mem} (hM : Inv M) (hL : o.Lo) (hd : o.dst < M.size) {f : ℕ → K}
    (hf : ∀ r, 12 ≤ r → rdK M r = f r) :
    Inv (runPrims o.code M) ∧ ∀ r, 12 ≤ r → rdK (runPrims o.code M) r = o.step wK f r := by
  have hI : Inv (runPrims o.code M) := inv_runPrims (fun p hp => by
    have := KOp.code_dst o p hp
    cases o <;> simp only [KOp.Lo, KOp.dst] at hL this <;> omega) hM
  refine ⟨hI, fun r hr => ?_⟩
  cases o with
  | xor d a b =>
    obtain ⟨h1, h2, h3⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl, eval_xor, wK_xor]; exact congrArg₂ _ (hf a h2) (hf b h3)
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | cst d w =>
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl]
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | mov d a =>
    obtain ⟨h1, h2⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, runPrims_cons, runPrims_nil, Prim.run, rdK,
      Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [rd_set_self hd, if_pos rfl, eval_or, BitVec.or_self]; exact hf a h2
    · rw [rd_set_ne (Ne.symm e), if_neg e]; exact hf r hr
  | mul d a b =>
    obtain ⟨h1, h2, h3⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [if_pos rfl, mulKC_spec' hM (by omega) hd (by omega) (by omega), hf a h2, hf b h3]
    · rw [if_neg e, rdK, mulKC_frame d a b (by omega) e]; exact hf r hr
  | inv d a =>
    obtain ⟨h1, h2⟩ := hL
    simp only [KOp.code, KOp.step, KOp.dst, Function.update_apply] at hd ⊢
    by_cases e : r = d
    · subst e; rw [if_pos rfl, invKC_spec' hM h1 hd, hf a h2]
    · rw [if_neg e, rdK, invKC_frame d a (by omega) e]; exact hf r hr

/-- **The simulation**: the block of `os` computes `kRun os` on the cells from `12`. -/
theorem kSim : ∀ (os : List KOp) {M : Mem} (f : ℕ → K), Inv M → (∀ o ∈ os, o.Lo ∧ o.dst < M.size) →
    (∀ r, 12 ≤ r → rdK M r = f r) →
    Inv (runPrims (kCode os) M) ∧ ∀ r, 12 ≤ r → rdK (runPrims (kCode os) M) r = kRun wK os f r
  | [], _, _, hM, _, hf => ⟨hM, hf⟩
  | o :: os, M, f, hM, hok, hf => by
    obtain ⟨h1, h2⟩ := op_sim o hM (hok o List.mem_cons_self).1 (hok o List.mem_cons_self).2 hf
    rw [kCode, runPrims_append]
    exact kSim os (o.step wK f) h1 (fun o' ho' => by
      rw [size_runPrims]; exact hok o' (List.mem_cons_of_mem _ ho')) h2

/-- **The frame**: a cell outside the field scratch `5 … 11` that no operation names is unchanged. -/
theorem kFrame (os : List KOp) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 12 ≤ i) (h : ∀ o ∈ os, o.dst ≠ i) :
    rd (runPrims (kCode os) M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by
    rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
    · rw [e]; exact h o ho
    · omega) M

theorem wf_kIR (os : List KOp) (h : ∀ o ∈ os, o.Lo) : WF (kIR os) := fun p hp => by
  rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
  · have := h o ho; rw [e]; cases o <;> simp only [KOp.Lo, KOp.dst] at this ⊢ <;> omega
  · omega

theorem sem_kIR (I : Array Word) (os : List KOp) (s : St) :
    semXIR I (kIR os) s = ⟨runPrims (kCode os) s.M, s.o⟩ := rfl

theorem steps_kIR (I : Array Word) (os : List KOp) (s : St) :
    steps I (kIR os) s = blkSteps (kLen os) := by rw [kIR, steps, len_kCode]

theorem cost_kIR (os : List KOp) (t : ℕ) : cost (kIR os) t = blkSteps (kLen os) := by
  rw [kIR, cost, len_kCode]

theorem size_kIR (os : List KOp) : sizeIR (kIR os) = blkSteps (kLen os) := by
  rw [kIR, sizeIR, len_kCode]

/-- **Termination**: the compiled block runs in exactly `steps` steps. -/
theorem runs_kIR (I : Array Word) (os : List KOp) (h : ∀ o ∈ os, o.Lo) (s : St) (hM : Inv s.M) :
    XStmt.Runs I (compile (kIR os)) s.M s.o (steps I (kIR os) s) (semXIR I (kIR os) s).M
      (semXIR I (kIR os) s).o :=
  compile_correct (kIR os) s (wf_kIR os h) hM

/-! ## `E2` identities -/

private theorem K_two : (2 : K) = 0 := CharP.cast_eq_zero K 2

theorem wK_two : wK 2 = g := rfl

/-- The norm `a₀(a₀ + g a₁) + a₁²` of `a₀ + a₁ω`. -/
def nrm (a₀ a₁ : K) : K := a₀ * (g * a₁ + a₀) + a₁ * a₁

theorem mul_conj (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2) * ⟨g * a₁ + a₀, a₁⟩ = ⟨nrm a₀ a₁, 0⟩ := by
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul, nrm]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁ + g * a₁ * a₁) * K_two

/-- **`E2`'s inverse**: `(a₀ + a₁ω)⁻¹ = ((a₀ + g a₁) + a₁ ω) · N⁻¹` (both sides `0` at `0`). -/
theorem inv_formula (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2)⁻¹ = ⟨(g * a₁ + a₀) * (nrm a₀ a₁)⁻¹, a₁ * (nrm a₀ a₁)⁻¹⟩ := by
  by_cases hz : (⟨a₀, a₁⟩ : E2) = 0
  · have h0 : a₀ = 0 := congrArg QuadraticAlgebra.re hz
    have h1 : a₁ = 0 := congrArg QuadraticAlgebra.im hz
    rw [hz, inv_zero]; subst h0; subst h1
    apply QuadraticAlgebra.ext <;> simp
  · have hN : nrm a₀ a₁ ≠ 0 := by
      intro hN
      have h := mul_conj a₀ a₁
      rw [hN] at h
      have hc : (⟨g * a₁ + a₀, a₁⟩ : E2) = 0 :=
        (mul_eq_zero.1 (h.trans (QuadraticAlgebra.ext rfl rfl))).resolve_left hz
      have h1 : a₁ = 0 := congrArg QuadraticAlgebra.im hc
      have h0 : g * a₁ + a₀ = 0 := congrArg QuadraticAlgebra.re hc
      rw [h1, mul_zero, zero_add] at h0
      exact hz (by rw [h0, h1]; rfl)
    apply inv_eq_of_mul_eq_one_right
    have h := mul_conj a₀ a₁
    apply QuadraticAlgebra.ext
    · rw [Lvm.Quad.re_mul]; dsimp only
      have := congrArg QuadraticAlgebra.re h
      rw [Lvm.Quad.re_mul] at this; dsimp only at this
      rw [show a₀ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) + a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * (g * a₁ + a₀) + a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring, this, mul_inv_cancel₀ hN]; rfl
    · rw [Lvm.Quad.im_mul]; dsimp only
      have := congrArg QuadraticAlgebra.im h
      rw [Lvm.Quad.im_mul] at this; dsimp only at this
      rw [show a₀ * (a₁ * (nrm a₀ a₁)⁻¹) + a₁ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) +
          g * a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * a₁ + a₁ * (g * a₁ + a₀) + g * a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring, this, zero_mul]; rfl

theorem sq_formula (a₀ a₁ : K) :
    (⟨a₀, a₁⟩ : E2) ^ 2 = ⟨a₀ * a₀ + a₁ * a₁, g * (a₁ * a₁)⟩ := by
  rw [sq]
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁) * K_two

theorem mulK_formula (a₀ a₁ k : K) :
    (⟨a₀, a₁⟩ : E2) * algebraMap K E2 k = ⟨a₀ * k, a₁ * k⟩ := by
  apply QuadraticAlgebra.ext
  · rw [← Lvm.Quad.C_eq_algebraMap, Lvm.Quad.re_mul_C]
  · rw [← Lvm.Quad.C_eq_algebraMap, Lvm.Quad.im_mul_C]

/-! ## The macros (operations; scratch `12 … 15`) -/

/-- `d := a + b`. -/
def addOps (d a b : ℕ) : List KOp := [.xor d a b, .xor (d + 1) (a + 1) (b + 1)]

/-- `d := a · k`, `k` a `K` register. -/
def mulKOps (d a k : ℕ) : List KOp := [.mul d a k, .mul (d + 1) (a + 1) k]

/-- `d := a · b` (Karatsuba: `m₀ = a₀b₀`, `m₁ = a₁b₁`, `m₂ = (a₀ + a₁)(b₀ + b₁)`,
`d = (m₀ + m₁) + (m₂ + m₀ + m₁ + g m₁) ω`). -/
def mulOps (d a b : ℕ) : List KOp :=
  [.mul 12 a b, .mul 13 (a + 1) (b + 1), .xor 14 a (a + 1), .xor 15 b (b + 1),
    .mul 14 14 15, .cst 15 2, .mul 15 15 13, .xor d 12 13,
    .xor 14 14 12, .xor 14 14 13, .xor (d + 1) 14 15]

/-- `d := a²` (`(a₀² + a₁²) + g a₁² ω`). -/
def sqOps (d a : ℕ) : List KOp :=
  [.mul 12 a a, .mul 13 (a + 1) (a + 1), .cst 14 2, .xor d 12 13, .mul (d + 1) 14 13]

/-- `d := a⁻¹` (`((a₀ + g a₁) + a₁ ω) · N⁻¹`, `N = a₀(a₀ + g a₁) + a₁²`; `0 ↦ 0`). -/
def invOps (d a : ℕ) : List KOp :=
  [.cst 12 2, .mul 13 12 (a + 1), .xor 13 13 a, .mul 14 a 13,
    .mul 15 (a + 1) (a + 1), .xor 14 14 15, .inv 15 14,
    .mul (d + 1) (a + 1) 15, .mul d 13 15]

end E2K

open E2K

/-- **`E2` sum** `M[d … d+1] := M[a … a+1] + M[b … b+1]` (2 statements). -/
def addE2C (d a b : ℕ) : List Prim := kCode (addOps d a b)
/-- **`E2 × K`** `M[d … d+1] := M[a … a+1] · M[k]` (14 statements). -/
def mulE2KC (d a k : ℕ) : List Prim := kCode (mulKOps d a k)
/-- **`E2` product** `M[d … d+1] := M[a … a+1] · M[b … b+1]` (35 statements). -/
def mulE2C (d a b : ℕ) : List Prim := kCode (mulOps d a b)
/-- **`E2` square** `M[d … d+1] := M[a … a+1]²` (23 statements). -/
def sqE2C (d a : ℕ) : List Prim := kCode (sqOps d a)
/-- **`E2` inverse** `M[d … d+1] := M[a … a+1]⁻¹`, `0 ↦ 0` (555 statements). -/
def invE2C (d a : ℕ) : List Prim := kCode (invOps d a)

namespace E2K

/-! ## Pure coordinates (over any `R`: no `K` arithmetic is unfolded) -/

section Pure

variable {R : Type*} [Add R] [Mul R] [Inv R] (c : Word → R) (f : ℕ → R)

theorem addOps_run {d a b : ℕ} (ha : d ≠ a + 1) (hb : d ≠ b + 1) :
    kRun c (addOps d a b) f d = f a + f b ∧
      kRun c (addOps d a b) f (d + 1) = f (a + 1) + f (b + 1) := by
  constructor <;> simp (disch := omega) only [addOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem mulKOps_run {d a k : ℕ} (ha : d ≠ a + 1) (hk : d ≠ k) :
    kRun c (mulKOps d a k) f d = f a * f k ∧
      kRun c (mulKOps d a k) f (d + 1) = f (a + 1) * f k := by
  constructor <;> simp (disch := omega) only [mulKOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem mulOps_run {d a b : ℕ} (ha : 16 ≤ a) (hb : 16 ≤ b) (hd : 16 ≤ d) :
    kRun c (mulOps d a b) f d = f a * f b + f (a + 1) * f (b + 1) ∧
      kRun c (mulOps d a b) f (d + 1) =
        (f a + f (a + 1)) * (f b + f (b + 1)) + f a * f b + f (a + 1) * f (b + 1) +
          c 2 * (f (a + 1) * f (b + 1)) := by
  constructor <;> simp (disch := first | decide | omega) only [mulOps, kRun, KOp.step, ↓Function.update_self,
    ↓Function.update_of_ne]

theorem sqOps_run {d a : ℕ} (ha : 16 ≤ a) (hd : 16 ≤ d) :
    kRun c (sqOps d a) f d = f a * f a + f (a + 1) * f (a + 1) ∧
      kRun c (sqOps d a) f (d + 1) = c 2 * (f (a + 1) * f (a + 1)) := by
  constructor <;> simp (disch := omega) only [sqOps, kRun, KOp.step, Function.update_self,
    Function.update_of_ne]

theorem invOps_run {d a : ℕ} (ha : 16 ≤ a) (hd : 16 ≤ d) :
    kRun c (invOps d a) f d = (c 2 * f (a + 1) + f a) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹ ∧
      kRun c (invOps d a) f (d + 1) = f (a + 1) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹ := by
  constructor <;> simp (disch := first | decide | omega) only [invOps, kRun, KOp.step, ↓Function.update_self,
    ↓Function.update_of_ne]

end Pure

/-! ## On the machine -/

/-- Operand range of the convention: `24 ≤ r`, `r + 1 < 256`. -/
abbrev Opnd (r : ℕ) : Prop := 24 ≤ r ∧ r + 1 < regs

theorem kSim' (os : List KOp) {M : Mem} (hM : Inv M) (hok : ∀ o ∈ os, o.Lo ∧ o.dst < M.size) :
    Inv (runPrims (kCode os) M) ∧
      ∀ r, 12 ≤ r → rdK (runPrims (kCode os) M) r = kRun wK os (rdK M) r :=
  kSim os (rdK M) hM hok fun _ _ => rfl

theorem size_ge {M : Mem} (hM : Inv M) : regs ≤ M.size := hM.1

/-- The pure value at `d`, `d + 1` is the `E2` value read on the machine. -/
theorem rdE2_sim {M : Mem} (os : List KOp) (hM : Inv M) (hok : ∀ o ∈ os, o.Lo ∧ o.dst < M.size)
    {d : ℕ} (hd : 12 ≤ d) :
    Lvm6.X.rdE2 (runPrims (kCode os) M) d = ⟨kRun wK os (rdK M) d, kRun wK os (rdK M) (d + 1)⟩ := by
  have h := (kSim' os hM hok).2
  show (⟨_, _⟩ : E2) = _
  rw [h d hd, h (d + 1) (by omega)]

end E2K

open E2K

variable {M : Mem}

section Specs

/-- **`E2` sum.** -/
theorem addE2C_spec (hM : Inv M) {d a b : ℕ} (hd : Opnd d) (ha : Opnd a) (hb : Opnd b)
    (had : d ≠ a + 1) (hbd : d ≠ b + 1) :
    Lvm6.X.rdE2 (runPrims (addE2C d a b) M) d = Lvm6.X.rdE2 M a + Lvm6.X.rdE2 M b := by
  have hs := size_ge hM
  rw [addE2C, rdE2_sim _ hM (by
    simp only [addOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := addOps_run wK (rdK M) had hbd
  rw [h0, h1]; rfl

/-- **`E2 × K`**: `rdE2 M a · k` with `k = rdK M k` embedded in `E2`. -/
theorem mulE2KC_spec (hM : Inv M) {d a k : ℕ} (hd : Opnd d) (ha : Opnd a) (hk : 24 ≤ k)
    (had : d ≠ a + 1) (hkd : d ≠ k) :
    Lvm6.X.rdE2 (runPrims (mulE2KC d a k) M) d = Lvm6.X.rdE2 M a * algebraMap K E2 (rdK M k) := by
  have hs := size_ge hM
  rw [mulE2KC, rdE2_sim _ hM (by
    simp only [mulKOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := mulKOps_run wK (rdK M) had hkd
  rw [h0, h1, Lvm6.X.rdE2, mulK_formula]

/-- **`E2` product** (any aliasing of `d` with `a`, `b`). -/
theorem mulE2C_spec (hM : Inv M) {d a b : ℕ} (hd : Opnd d) (ha : Opnd a) (hb : Opnd b) :
    Lvm6.X.rdE2 (runPrims (mulE2C d a b) M) d = Lvm6.X.rdE2 M a * Lvm6.X.rdE2 M b := by
  have hs := size_ge hM
  rw [mulE2C, rdE2_sim _ hM (by
    simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := mulOps_run wK (rdK M) (by omega) (by omega) (by omega) (d := d) (a := a) (b := b)
  rw [h0, h1, Lvm6.X.rdE2, Lvm6.X.rdE2, Lvm.Quad.karatsuba, wK_two]

/-- **`E2` square** (any aliasing). -/
theorem sqE2C_spec (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (sqE2C d a) M) d = Lvm6.X.rdE2 M a ^ 2 := by
  have hs := size_ge hM
  rw [sqE2C, rdE2_sim _ hM (by
    simp only [sqOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := sqOps_run wK (rdK M) (by omega) (by omega) (d := d) (a := a)
  rw [h0, h1, Lvm6.X.rdE2, sq_formula, wK_two]

/-- **`E2` inverse** (any aliasing; `0 ↦ 0`, the field's `0⁻¹ = 0`). -/
theorem invE2C_spec (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d = (Lvm6.X.rdE2 M a)⁻¹ := by
  have hs := size_ge hM
  rw [invE2C, rdE2_sim _ hM (by
    simp only [invOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      KOp.Lo, KOp.dst]; omega) (by omega)]
  obtain ⟨h0, h1⟩ := invOps_run wK (rdK M) (by omega) (by omega) (d := d) (a := a)
  rw [h0, h1, Lvm6.X.rdE2, inv_formula, wK_two, nrm]

/-- `0⁻¹ = 0` (`Ring.inverse`): `invE2C` agrees with `Ring.inverse` on every input. -/
theorem invE2C_spec_ring (hM : Inv M) {d a : ℕ} (hd : Opnd d) (ha : Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d = Ring.inverse (Lvm6.X.rdE2 M a) := by
  rw [Ring.inverse_eq_inv', invE2C_spec hM hd ha]

end Specs

/-! ## Destinations, frame, invariant -/

section Frame

/-- Destinations of a routine: `5 … 23` or `d, d + 1`. -/
abbrev DstOk (d : ℕ) (ps : List Prim) : Prop :=
  ∀ p ∈ ps, (5 ≤ p.dst ∧ p.dst < 24) ∨ p.dst = d ∨ p.dst = d + 1

theorem dstOk_kCode {d : ℕ} (os : List KOp)
    (h : ∀ o ∈ os, (12 ≤ o.dst ∧ o.dst < 24) ∨ o.dst = d ∨ o.dst = d + 1) : DstOk d (kCode os) :=
  fun p hp => by
    rcases kCode_dst os p hp with ⟨o, ho, e⟩ | e
    · rw [e]; have := h o ho; omega
    · omega

theorem addE2C_dst (d a b : ℕ) : DstOk d (addE2C d a b) := dstOk_kCode (d := d) _ (by
  simp only [addOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem mulE2KC_dst (d a k : ℕ) : DstOk d (mulE2KC d a k) := dstOk_kCode (d := d) _ (by
  simp only [mulKOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem mulE2C_dst (d a b : ℕ) : DstOk d (mulE2C d a b) := dstOk_kCode (d := d) _ (by
  simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem sqE2C_dst (d a : ℕ) : DstOk d (sqE2C d a) := dstOk_kCode (d := d) _ (by
  simp only [sqOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)
theorem invE2C_dst (d a : ℕ) : DstOk d (invE2C d a) := dstOk_kCode (d := d) _ (by
  simp only [invOps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    KOp.dst]; simp)

/-- **The dst bound** `4 ≤ dst` (for `WF`), given `4 ≤ d`. -/
theorem dst_ge4 {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) : ∀ p ∈ ps, 4 ≤ p.dst :=
  fun p hp => by have := h p hp; omega

/-- **The frame** of a routine. -/
theorem frame_of_dstOk {d : ℕ} {ps : List Prim} (h : DstOk d ps) (M : Mem) {i : ℕ}
    (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d) (h1 : i ≠ d + 1) : rd (runPrims ps M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have := h p hp; omega) M

/-- **The invariant** is preserved, given `4 ≤ d`. -/
theorem inv_of_dstOk {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) (hM : Inv M) :
    Inv (runPrims ps M) :=
  inv_runPrims (dst_ge4 h hd) hM

theorem addE2C_frame (d a b : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (addE2C d a b) M) i = rd M i :=
  frame_of_dstOk (addE2C_dst d a b) M hi h0 h1
theorem mulE2KC_frame (d a k : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (mulE2KC d a k) M) i = rd M i :=
  frame_of_dstOk (mulE2KC_dst d a k) M hi h0 h1
theorem mulE2C_frame (d a b : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (mulE2C d a b) M) i = rd M i :=
  frame_of_dstOk (mulE2C_dst d a b) M hi h0 h1
theorem sqE2C_frame (d a : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (sqE2C d a) M) i = rd M i :=
  frame_of_dstOk (sqE2C_dst d a) M hi h0 h1
theorem invE2C_frame (d a : ℕ) (M : Mem) {i : ℕ} (hi : i < 5 ∨ 24 ≤ i) (h0 : i ≠ d)
    (h1 : i ≠ d + 1) : rd (runPrims (invE2C d a) M) i = rd M i :=
  frame_of_dstOk (invE2C_dst d a) M hi h0 h1

theorem addE2C_inv (d a b : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (addE2C d a b) M) :=
  inv_of_dstOk (addE2C_dst d a b) hd hM
theorem mulE2KC_inv (d a k : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (mulE2KC d a k) M) :=
  inv_of_dstOk (mulE2KC_dst d a k) hd hM
theorem mulE2C_inv (d a b : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (mulE2C d a b) M) :=
  inv_of_dstOk (mulE2C_dst d a b) hd hM
theorem sqE2C_inv (d a : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (sqE2C d a) M) :=
  inv_of_dstOk (sqE2C_dst d a) hd hM
theorem invE2C_inv (d a : ℕ) (hd : 4 ≤ d) (hM : Inv M) : Inv (runPrims (invE2C d a) M) :=
  inv_of_dstOk (invE2C_dst d a) hd hM

end Frame

/-! ## Lengths (exact; `decide +kernel` on closed instances) -/

theorem len_addE2C_eq (d a b : ℕ) : (addE2C d a b).length = (addE2C 0 0 0).length := by
  rw [addE2C, addE2C, len_kCode, len_kCode]; rfl
theorem len_mulE2KC_eq (d a k : ℕ) : (mulE2KC d a k).length = (mulE2KC 0 0 0).length := by
  rw [mulE2KC, mulE2KC, len_kCode, len_kCode]; rfl
theorem len_mulE2C_eq (d a b : ℕ) : (mulE2C d a b).length = (mulE2C 0 0 0).length := by
  rw [mulE2C, mulE2C, len_kCode, len_kCode]; rfl
theorem len_sqE2C_eq (d a : ℕ) : (sqE2C d a).length = (sqE2C 0 0).length := by
  rw [sqE2C, sqE2C, len_kCode, len_kCode]; rfl
theorem len_invE2C_eq (d a : ℕ) : (invE2C d a).length = (invE2C 0 0).length := by
  rw [invE2C, invE2C, len_kCode, len_kCode]; rfl

/-- The closed lengths, and the steps / size of each routine as one block. -/
theorem lens_checked :
    (addE2C 0 0 0).length = 2 ∧ (mulE2KC 0 0 0).length = 14 ∧ (mulE2C 0 0 0).length = 35 ∧
      (sqE2C 0 0).length = 23 ∧ (invE2C 0 0).length = 555 ∧
      cost (.blk (mulE2C 0 0 0)) 0 = 69 ∧ sizeIR (.blk (mulE2C 0 0 0)) = 69 ∧
      cost (.blk (invE2C 0 0)) 0 = 1109 ∧ sizeIR (.blk (invE2C 0 0)) = 1109 := by
  decide +kernel

@[simp] theorem len_addE2C (d a b : ℕ) : (addE2C d a b).length = 2 := by
  rw [len_addE2C_eq]; exact lens_checked.1
@[simp] theorem len_mulE2KC (d a k : ℕ) : (mulE2KC d a k).length = 14 := by
  rw [len_mulE2KC_eq]; exact lens_checked.2.1
@[simp] theorem len_mulE2C (d a b : ℕ) : (mulE2C d a b).length = 35 := by
  rw [len_mulE2C_eq]; exact lens_checked.2.2.1
@[simp] theorem len_sqE2C (d a : ℕ) : (sqE2C d a).length = 23 := by
  rw [len_sqE2C_eq]; exact lens_checked.2.2.2.1
@[simp] theorem len_invE2C (d a : ℕ) : (invE2C d a).length = 555 := by
  rw [len_invE2C_eq]; exact lens_checked.2.2.2.2.1

/-- A routine as one block: `cost = steps = sizeIR = 2·length − 1`, and it terminates. -/
theorem blk_runs (I : Array Word) (ps : List Prim) (s : St) :
    XStmt.Runs I (compile (.blk ps)) s.M s.o (blkSteps ps.length) (runPrims ps s.M) s.o :=
  runs_stmts ps s.M s.o

end Lvm6.Whir.PQ.BLD

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module MQ =====
section

/-!
# CN-MATSF: `Q`, a small `E2`/index language compiled to `XIR`, and its simulation

SF is written in `Q`: `E2` cells (registers `24..63`, even, and heap cells of the write zone `Zw`), index
registers `160..175` (words), and read-only input words (every heap cell outside `Zw`). Loads are guarded
(`regs ≤ a < 2^34`, else `0`), stores are guarded by the zone (`Zw a`, `a` even, else nothing), so the
heap outside `Zw` never changes. **`sim`**: the compiled program keeps the relation `Rel` between the
machine memory and the pure state `evalQ`.
Machine registers: temps `176..180`, loop counters `182 + 2d`, `183 + 2d` (depth `d < 5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD

/-! ## Zones -/

/-- The heap write zone: the staging and SF's scratch. -/
def Zw (a : ℕ) : Prop := (1910004096 ≤ a ∧ a < 1910102592) ∨ (1910300000 ≤ a ∧ a < 2100000000)

instance (a : ℕ) : Decidable (Zw a) := by unfold Zw; infer_instance

theorem zw_eq : Zw = fun a ↦ (mStage ≤ a ∧ a < mStage + 2 * (96 * 513)) ∨ (mSF ≤ a ∧ a < scEnd) := rfl

/-- `E2` register cells. -/
def ER (a : ℕ) : Prop := 24 ≤ a ∧ a < 64 ∧ a % 2 = 0
/-- Index registers. -/
def IR (r : ℕ) : Prop := 160 ≤ r ∧ r < 176
/-- The cells the relation constrains (`E2` and index registers, the heap). -/
def Kp (a : ℕ) : Prop := (24 ≤ a ∧ a < 64) ∨ (160 ≤ a ∧ a < 176) ∨ 256 ≤ a

/-- The load guard. -/
def Gd (a : ℕ) : Prop := 256 ≤ a ∧ a < 2 ^ 31

instance (a : ℕ) : Decidable (Gd a) := by unfold Gd; infer_instance

/-! ## The language -/

/-- **`Q` statements.** -/
inductive Q where
  | mulE (d a b : ℕ)
  | addE (d a b : ℕ)
  | invE (d a : ℕ)
  | movE (d a : ℕ)
  | cstE (d : ℕ) (w0 w1 : Word)
  | ptE (d r : ℕ)
  | ldE (d r : ℕ)
  | ldK (d r : ℕ)
  | ldI (d r : ℕ)
  | stE (r d : ℕ)
  | setI (d : ℕ) (w : Word)
  | opI (o : XOp) (d a b : ℕ)
  | imI (r d : ℕ)
  | seq (p q : Q)
  | ite (r : ℕ) (p q : Q)
  | loop (n : ℕ) (b : Q)

/-- The pure state. -/
structure QS where
  /-- `E2` cells. -/
  e : ℕ → E2
  /-- Index registers. -/
  i : ℕ → Word

/-- The word at a heap address. -/
def wv (inp : ℕ → Word) (st : QS) (a : ℕ) : Word :=
  if Zw a then (if a % 2 = 0 then (st.e a).re.toBitVec else (st.e (a - 1)).im.toBitVec) else inp a

/-- An index operand (`0..3` the constants). -/
def iv (st : QS) (a : ℕ) : Word := if a < 4 then kval a else st.i a

/-- A guarded `E2` load. -/
def ldv (inp : ℕ → Word) (st : QS) (a : ℕ) : E2 :=
  if Gd a then ⟨wK (wv inp st a), wK (wv inp st (a + 1))⟩ else 0

/-- A guarded `K` load (`im = 0`). -/
def ldk (inp : ℕ → Word) (st : QS) (a : ℕ) : E2 := if Gd a then ⟨wK (wv inp st a), 0⟩ else 0

/-- A guarded word load. -/
def ldw (inp : ℕ → Word) (st : QS) (a : ℕ) : Word := if Gd a then wv inp st a else 0

/-- **The pure semantics.** -/
def evalQ (inp : ℕ → Word) : Q → QS → QS
  | .mulE d a b, st => { st with e := Function.update st.e d (st.e a * st.e b) }
  | .addE d a b, st => { st with e := Function.update st.e d (st.e a + st.e b) }
  | .invE d a, st => { st with e := Function.update st.e d (st.e a)⁻¹ }
  | .movE d a, st => { st with e := Function.update st.e d (st.e a) }
  | .cstE d w0 w1, st => { st with e := Function.update st.e d ⟨wK w0, wK w1⟩ }
  | .ptE d r, st => { st with e := Function.update st.e d ⟨Lvm6.Subfield32.point (st.i r).toNat, 0⟩ }
  | .ldE d r, st => { st with e := Function.update st.e d (ldv inp st (st.i r).toNat) }
  | .ldK d r, st => { st with e := Function.update st.e d (ldk inp st (st.i r).toNat) }
  | .ldI d r, st => { st with i := Function.update st.i d (ldw inp st (st.i r).toNat) }
  | .stE r d, st => if Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0 then
      { st with e := Function.update st.e (st.i r).toNat (st.e d) } else st
  | .setI d w, st => { st with i := Function.update st.i d w }
  | .opI o d a b, st => { st with i := Function.update st.i d (o.eval (iv st a) (iv st b)) }
  | .imI r d, st => { st with i := Function.update st.i r (st.e d).im.toBitVec }
  | .seq p q, st => evalQ inp q (evalQ inp p st)
  | .ite r p q, st => if st.i r = 0 then evalQ inp q st else evalQ inp p st
  | .loop n b, st => (evalQ inp b)^[n] st

/-- The load guard's flag `180`. -/
def gPs (r : ℕ) : List Prim :=
  [.const 177 (toWord (2 ^ 31)), .op .ltu 180 r 177, .op .ltu 178 r cBase, .op .xor 178 178 cOne,
    .op .and 180 180 178]

/-- The store guard's flag `180`. -/
def zPs (r : ℕ) : List Prim :=
  [.const 177 (toWord 1910004096), .op .ltu 180 r 177, .const 177 (toWord 1910102592), .op .ltu 178 r 177,
    .op .xor 180 180 cOne, .op .and 180 180 178,
    .const 177 (toWord 1910300000), .op .ltu 178 r 177, .const 177 (toWord 2100000000), .op .ltu 179 r 177,
    .op .xor 178 178 cOne, .op .and 178 178 179, .op .or 180 180 178,
    .op .and 178 r cOne, .op .xor 178 178 cOne, .op .and 180 180 178]

/-- **The compiler** (at loop depth `d`). -/
def comp : ℕ → Q → XIR
  | _, .mulE d a b => .blk (mulE2C d a b)
  | _, .addE d a b => .blk (addE2C d a b)
  | _, .invE d a => .blk (invE2C d a)
  | _, .movE d a => .blk [.op .or d a a, .op .or (d + 1) (a + 1) (a + 1)]
  | _, .cstE d w0 w1 => .blk [.const d w0, .const (d + 1) w1]
  | _, .ptE d r => .seq (Lvm6.Subfield32.Machine.copyPoint d r) (.blk [.const (d + 1) 0])
  | _, .ldE d r => .seq (.blk (gPs r)) (.ite 180
      (.seq (.load d r) (.seq (.blk [.op .add 176 r cOne]) (.load (d + 1) 176)))
      (.blk [.const d 0, .const (d + 1) 0]))
  | _, .ldK d r => .seq (.blk (gPs r)) (.ite 180 (.seq (.load d r) (.blk [.const (d + 1) 0]))
      (.blk [.const d 0, .const (d + 1) 0]))
  | _, .ldI d r => .seq (.blk (gPs r)) (.ite 180 (.load d r) (.blk [.const d 0]))
  | _, .stE r d => .seq (.blk (zPs r)) (.ite 180
      (.seq (.store r d) (.seq (.blk [.op .add 176 r cOne]) (.store 176 (d + 1)))) (.blk []))
  | _, .setI d w => .blk [.const d w]
  | _, .opI o d a b => .blk [.op o d a b]
  | _, .imI r d => .blk [.op .or r (d + 1) (d + 1)]
  | k, .seq p q => .seq (comp k p) (comp k q)
  | k, .ite r p q => .ite r (comp k p) (comp k q)
  | k, .loop n b => .seq (.blk [.const (183 + 2 * k) (toWord n)])
      (.loopK (182 + 2 * k) (183 + 2 * k) (toWord n) (comp (k + 1) b))

/-- **Register discipline.** -/
def WFQ : ℕ → Q → Prop
  | _, .mulE d a b => ER d ∧ ER a ∧ ER b
  | _, .addE d a b => ER d ∧ ER a ∧ ER b
  | _, .invE d a => ER d ∧ ER a
  | _, .movE d a => ER d ∧ ER a
  | _, .cstE d _ _ => ER d
  | _, .ptE d r => ER d ∧ IR r
  | _, .ldE d r => ER d ∧ IR r
  | _, .ldK d r => ER d ∧ IR r
  | _, .ldI d r => IR d ∧ IR r
  | _, .stE r d => IR r ∧ ER d
  | _, .setI d _ => IR d
  | _, .opI _ d a b => IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4)
  | _, .imI r d => IR r ∧ ER d
  | k, .seq p q => WFQ k p ∧ WFQ k q
  | k, .ite r p q => IR r ∧ WFQ k p ∧ WFQ k q
  | k, .loop n b => k < 5 ∧ n < 2 ^ 64 ∧ WFQ (k + 1) b

/-! ## The relation -/

/-- **The relation** between a memory and a pure state, for the input words `inp`. -/
structure Rel (inp : ℕ → Word) (M : Mem) (st : QS) : Prop where
  inv : Inv M
  sz : 2 ^ 31 ≤ M.size
  er : ∀ a, ER a → rdE2 M a = st.e a
  ez : ∀ a, Zw a → a % 2 = 0 → rdE2 M a = st.e a
  ir : ∀ r, IR r → rd M r = st.i r
  hp : ∀ a, 256 ≤ a → ¬ Zw a → rd M a = inp a

theorem wK_toBitVec (w : Word) : (wK w).toBitVec = w := BF64.toBitVec_ofBitVec w

theorem rd_of_rdK {M : Mem} {a : ℕ} {x : K} (h : rdK M a = x) : rd M a = x.toBitVec := by
  rw [← h, rdK, wK_toBitVec]

theorem zw_odd {a : ℕ} (h : Zw a) (ho : ¬ a % 2 = 0) : Zw (a - 1) ∧ (a - 1) % 2 = 0 := by
  unfold Zw at *; omega

theorem zw_lt {a : ℕ} (h : Zw a) : 256 ≤ a ∧ a + 1 < 2 ^ 31 := by unfold Zw at h; omega

theorem Rel.rd_wv {inp : ℕ → Word} {M : Mem} {st : QS} (h : Rel inp M st) {a : ℕ} (ha : 256 ≤ a) :
    rd M a = wv inp st a := by
  unfold wv
  split_ifs with hz he
  · exact rd_of_rdK (congrArg QuadraticAlgebra.re (h.ez a hz he))
  · obtain ⟨h1, h2⟩ := zw_odd hz he
    have := congrArg QuadraticAlgebra.im (h.ez _ h1 h2)
    unfold rdE2 at this
    rw [show a - 1 + 1 = a by omega] at this
    exact rd_of_rdK this
  · exact h.hp a ha hz

theorem rdE2_eq {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold rdE2 rdK; rw [h0, h1]

/-- **Frame**: only cells outside `Kp` changed. -/
theorem Rel.frame {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) (hI : Inv M')
    (hs : M'.size = M.size) (hf : ∀ a, Kp a → rd M' a = rd M a) : Rel inp M' st where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    rw [rdE2_eq (hf a (by unfold ER at ha; unfold Kp; omega)) (hf _ (by unfold ER at ha; unfold Kp; omega))]
    exact h.er a ha
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    rw [rdE2_eq (hf a (by unfold Kp; omega)) (hf _ (by unfold Kp; omega))]
    exact h.ez a ha he
  ir r hr := by rw [hf r (by unfold IR at hr; unfold Kp; omega)]; exact h.ir r hr
  hp a ha hz := by rw [hf a (by unfold Kp; omega)]; exact h.hp a ha hz

/-- **An `E2` register written.** -/
theorem Rel.setE {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : ER d) {x : E2}
    (hI : Inv M') (hs : M'.size = M.size) (hx : rdE2 M' d = x)
    (hf : ∀ a, Kp a → a ≠ d → a ≠ d + 1 → rd M' a = rd M a) :
    Rel inp M' { st with e := Function.update st.e d x } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    by_cases e : a = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      unfold ER at ha hd
      rw [rdE2_eq (hf a (by unfold Kp; omega) e (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
      exact h.er a (by unfold ER; omega)
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    unfold ER at hd
    rw [Function.update_of_ne (by omega)]
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
    exact h.ez a ha he
  ir r hr := by
    try dsimp only
    unfold IR at hr; unfold ER at hd
    rw [hf r (by unfold Kp; omega) (by omega) (by omega)]; exact h.ir r (by unfold IR; omega)
  hp a ha hz := by
    try dsimp only
    unfold ER at hd
    rw [hf a (by unfold Kp; omega) (by omega) (by omega)]; exact h.hp a ha hz

/-- **An index register written.** -/
theorem Rel.setI {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : IR d) {w : Word}
    (hI : Inv M') (hs : M'.size = M.size) (hx : rd M' d = w)
    (hf : ∀ a, Kp a → a ≠ d → rd M' a = rd M a) :
    Rel inp M' { st with i := Function.update st.i d w } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    unfold ER at ha; unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega))]
    exact h.er a (by unfold ER; omega)
  ez a ha he := by
    try dsimp only
    have := zw_lt ha
    unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega))]
    exact h.ez a ha he
  ir r hr := by
    try dsimp only
    by_cases e : r = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e, hf r (by unfold IR at hr; unfold Kp; omega) e]; exact h.ir r hr
  hp a ha hz := by
    try dsimp only
    unfold IR at hd
    rw [hf a (by unfold Kp; omega) (by omega)]; exact h.hp a ha hz

/-- **A zone cell written.** -/
theorem Rel.setZ {inp : ℕ → Word} {M M' : Mem} {st : QS} (h : Rel inp M st) {d : ℕ} (hd : Zw d)
    (he : d % 2 = 0) {x : E2} (hI : Inv M') (hs : M'.size = M.size) (hx : rdE2 M' d = x)
    (hf : ∀ a, Kp a → a ≠ d → a ≠ d + 1 → rd M' a = rd M a) :
    Rel inp M' { st with e := Function.update st.e d x } where
  inv := hI
  sz := hs ▸ h.sz
  er a ha := by
    try dsimp only
    have := zw_lt hd
    unfold ER at ha
    rw [Function.update_of_ne (by omega)]
    rw [rdE2_eq (hf a (by unfold Kp; omega) (by omega) (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
    exact h.er a (by unfold ER; omega)
  ez a ha he' := by
    try dsimp only
    have := zw_lt ha
    by_cases e : a = d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      rw [rdE2_eq (hf a (by unfold Kp; omega) e (by omega)) (hf _ (by unfold Kp; omega) (by omega) (by omega))]
      exact h.ez a ha he'
  ir r hr := by
    try dsimp only
    have := zw_lt hd
    unfold IR at hr
    rw [hf r (by unfold Kp; omega) (by omega) (by omega)]; exact h.ir r (by unfold IR; omega)
  hp a ha hz := by
    try dsimp only
    have h1 : a ≠ d := fun e ↦ hz (e ▸ hd)
    have h2 : a ≠ d + 1 := fun e ↦ hz (by subst e; unfold Zw at hd ⊢; omega)
    rw [hf a (by unfold Kp; omega) h1 h2]; exact h.hp a ha hz

/-! ## Word facts -/

theorem ltu_eval (w v : Word) : XOp.ltu.eval w v = if w.toNat < v.toNat then 1 else 0 := by
  simp only [XOp.eval, BitVec.lt_def]

theorem toWord_toNat (w : Word) : toWord w.toNat = w := by
  simp [toWord]

theorem and_one_eval (w : Word) : XOp.and.eval w 1 = if w.toNat % 2 = 0 then 0 else 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, BitVec.toNat_and]
  have h1 : (1 : Word).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  split_ifs with h <;> simp [h]
  omega

theorem w01_xor (p : Prop) [Decidable p] : ((if p then (1 : Word) else 0) ^^^ 1) = if ¬ p then 1 else 0 := by
  by_cases h : p <;> simp only [h, if_true, if_false, not_true, not_false_eq_true] <;> decide

theorem w01_and (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Word) else 0) &&& (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp only [h, h', if_true, if_false, and_true, and_false,
    true_and, false_and] <;> decide

theorem w01_or (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Word) else 0) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp only [h, h', if_true, if_false, or_true, or_false,
    true_or, false_or] <;> decide

theorem and_one_eval' (w : Word) : XOp.and.eval w 1 = if ¬ w.toNat % 2 = 0 then 1 else 0 := by
  rw [and_one_eval]; by_cases h : w.toNat % 2 = 0 <;> simp [h]

theorem w_and_one (w : Word) : (w &&& 1) = if ¬ w.toNat % 2 = 0 then 1 else 0 := and_one_eval' w

theorem eval_and' (a b : Word) : XOp.and.eval a b = a &&& b := rfl

theorem kval_lt {M : Mem} (hM : Inv M) {a : ℕ} (ha : a < 4) : rd M a = kval a := hM.2 a ha

theorem Rel.iv {inp : ℕ → Word} {M : Mem} {st : QS} (h : Rel inp M st) {a : ℕ} (ha : IR a ∨ a < 4) :
    rd M a = iv st a := by
  unfold MQ.iv
  split_ifs with h4
  · exact h.inv.2 a h4
  · exact h.ir a (ha.resolve_right h4)

/-- The guard flags. -/
theorem gPs_run {M : Mem} (hM : Inv M) {r : ℕ} (hr : 160 ≤ r ∧ r < 176) :
    rd (runPrims (gPs r) M) 180 = (if Gd (rd M r).toNat then 1 else 0) ∧
      (∀ a, a ≠ 177 → a ≠ 178 → a ≠ 180 → rd (runPrims (gPs r) M) a = rd M a) ∧
      Inv (runPrims (gPs r) M) ∧ (runPrims (gPs r) M).size = M.size := by
  have hs : 256 ≤ M.size := hM.1
  have h0 : rd M cOne = 1 := hM.2 0 (by decide)
  have h1 : rd M cBase = 256 := hM.2 1 (by decide)
  refine ⟨?_, fun a h1 h2 h3 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [gPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [gPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) hM, size_runPrims _ _⟩
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [gPs, runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, h0, h1, ltu_eval, eval_xor, eval_and', w01_xor, w01_and]
  have e1 : (toWord (2 ^ 31)).toNat = 2 ^ 31 := rfl
  have e2 : (256 : Word).toNat = 256 := rfl
  rw [e1, e2]
  unfold Gd
  split_ifs <;> first | rfl | (exfalso; omega)

theorem zPs_run {M : Mem} (hM : Inv M) {r : ℕ} (hr : 160 ≤ r ∧ r < 176) :
    rd (runPrims (zPs r) M) 180 = (if Zw (rd M r).toNat ∧ (rd M r).toNat % 2 = 0 then 1 else 0) ∧
      (∀ a, a ≠ 177 → a ≠ 178 → a ≠ 179 → a ≠ 180 → rd (runPrims (zPs r) M) a = rd M a) ∧
      Inv (runPrims (zPs r) M) ∧ (runPrims (zPs r) M).size = M.size := by
  have hs : 256 ≤ M.size := hM.1
  have h0 : rd M cOne = 1 := hM.2 0 (by decide)
  refine ⟨?_, fun a h1 h2 h3 h4 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [zPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [zPs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) hM, size_runPrims _ _⟩
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [zPs, runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, h0, ltu_eval, and_one_eval', eval_xor, eval_and',
    eval_or, w_and_one, w01_xor, w01_and, w01_or]
  have e1 : (toWord 1910004096).toNat = 1910004096 := rfl
  have e2 : (toWord 1910102592).toNat = 1910102592 := rfl
  have e3 : (toWord 1910300000).toNat = 1910300000 := rfl
  have e4 : (toWord 2100000000).toNat = 2100000000 := rfl
  rw [e1, e2, e3, e4]
  unfold Zw
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ## The simulation, case by case -/

section Cases

variable {inp : ℕ → Word} {M : Mem} {st : QS}

theorem opnd_of {x : ℕ} (hx : ER x) : E2K.Opnd x := by unfold ER at hx; unfold E2K.Opnd regs; omega

theorem kp_of {x : ℕ} (hx : Kp x) : x < 5 ∨ 24 ≤ x := by unfold Kp at hx; omega

theorem sim_mulE (h : Rel inp M st) {d a b : ℕ} (hw : ER d ∧ ER a ∧ ER b) :
    Rel inp (runPrims (mulE2C d a b) M) (evalQ inp (.mulE d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  refine h.setE hd (mulE2C_inv d a b (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ mulE2C_frame d a b M (kp_of hx) h1 h2
  rw [mulE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb), h.er a ha, h.er b hb]

theorem sim_addE (h : Rel inp M st) {d a b : ℕ} (hw : ER d ∧ ER a ∧ ER b) :
    Rel inp (runPrims (addE2C d a b) M) (evalQ inp (.addE d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  refine h.setE hd (addE2C_inv d a b (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ addE2C_frame d a b M (kp_of hx) h1 h2
  rw [addE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb) (by unfold ER at hd ha; omega)
    (by unfold ER at hd hb; omega), h.er a ha, h.er b hb]

theorem sim_invE (h : Rel inp M st) {d a : ℕ} (hw : ER d ∧ ER a) :
    Rel inp (runPrims (invE2C d a) M) (evalQ inp (.invE d a) st) := by
  obtain ⟨hd, ha⟩ := hw
  refine h.setE hd (invE2C_inv d a (by unfold ER at hd; omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ invE2C_frame d a M (kp_of hx) h1 h2
  rw [invE2C_spec h.inv (opnd_of hd) (opnd_of ha), h.er a ha]

theorem sim_movE (h : Rel inp M st) {d a : ℕ} (hw : ER d ∧ ER a) :
    Rel inp (runPrims [.op .or d a a, .op .or (d + 1) (a + 1) (a + 1)] M) (evalQ inp (.movE d a) st) := by
  obtain ⟨hd, ha⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  unfold ER at hd ha
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  rw [← h.er a (by unfold ER; omega)]
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, eval_or, BitVec.or_self]

theorem sim_cstE (h : Rel inp M st) {d : ℕ} {w0 w1 : Word} (hd : ER d) :
    Rel inp (runPrims [.const d w0, .const (d + 1) w1] M) (evalQ inp (.cstE d w0 w1) st) := by
  have hs : 256 ≤ M.size := h.inv.1
  unfold ER at hd
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne]

theorem sim_setI (h : Rel inp M st) {d : ℕ} {w : Word} (hd : IR d) :
    Rel inp (runPrims [.const d w] M) (evalQ inp (.setI d w) st) := by
  have hs : 256 ≤ M.size := h.inv.1
  unfold IR at hd
  refine h.setI (by unfold IR; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self]

theorem sim_opI (h : Rel inp M st) {o : XOp} {d a b : ℕ} (hw : IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4)) :
    Rel inp (runPrims [.op o d a b] M) (evalQ inp (.opI o d a b) st) := by
  obtain ⟨hd, ha, hb⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  have hd' := hd
  unfold IR at hd'
  refine h.setI hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self]
  rw [h.iv ha, h.iv hb]

theorem sim_imI (h : Rel inp M st) {r d : ℕ} (hw : IR r ∧ ER d) :
    Rel inp (runPrims [.op .or r (d + 1) (d + 1)] M) (evalQ inp (.imI r d) st) := by
  obtain ⟨hr, hd⟩ := hw
  have hs : 256 ≤ M.size := h.inv.1
  have hr' := hr
  unfold IR at hr'
  refine h.setI hr (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, eval_or, BitVec.or_self]
  exact rd_of_rdK (congrArg QuadraticAlgebra.im (h.er d hd))


theorem eval_add' (a b : Word) : XOp.add.eval a b = a + b := rfl

theorem hc1 : cOne = 0 := rfl

theorem w10 : ((1 : Word) = 0) ↔ False := by decide

theorem wK_zero' : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl

theorem toNat_succ {w : Word} {a : ℕ} (hw : w.toNat = a) (ha : a + 1 < 2 ^ 64) : (w + 1).toNat = a + 1 := by
  rw [BitVec.toNat_add, hw]; exact Nat.mod_eq_of_lt ha

theorem sem_seq (I : Array Word) (p q : XIR) (s : St) :
    semXIR I (.seq p q) s = semXIR I q (semXIR I p s) := rfl

theorem sem_blk_eq (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

theorem sim_ptE (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ptE d r)) s).M (evalQ inp (.ptE d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have h8 : 8 < d := by omega
  have hdr : d < regs := by unfold regs; omega
  have c1 := Lvm6.Subfield32.Machine.copyPoint_eq d r h8 hdr I s h.inv
  have c2 := fun q hq hqd ↦ Lvm6.Subfield32.Machine.copyPoint_frame d r q h8 hdr hq hqd I s h.inv
  have c3 := inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf d r h8) h.inv
  have c4 := size_sem I (Lvm6.Subfield32.Machine.copyPoint d r) s
  rw [comp, sem_seq, sem_blk_eq]
  generalize (semXIR I (Lvm6.Subfield32.Machine.copyPoint d r) s) = s1 at c1 c2 c3 c4
  have hs : 256 ≤ s1.M.size := c3.1
  dsimp only
  refine h.setE hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) c3) (by rw [size_runPrims, c4]) ?_
    fun x hx h1 h2 ↦ by
      rw [runPrims_cons, runPrims_nil, Prim.run, rd_set_ne (Ne.symm h2)]
      exact c2 x (by unfold Kp at hx; omega) h1
  unfold rdE2 rdK
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil, Prim.run, rd_set_self, rd_set_ne, c1]
  rw [h.ir r hr]; rfl

/-- The `ite` of a compiled guard. -/
theorem sem_ite (I : Array Word) (c : ℕ) (p q : XIR) (s : St) :
    semXIR I (.ite c p q) s = if rd s.M c = 0 then semXIR I q s else semXIR I p s := rfl

theorem sim_ldE (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldE d r)) s).M (evalQ inp (.ldE d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  have hz : rd M1 0 = 1 := h1.inv.2 0 (by decide)
  simp only [evalQ, ldv]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    have hsucc : (st.i r + 1).toNat = (st.i r).toNat + 1 := toNat_succ rfl (by omega)
    simp only [semXIR, runPrims_cons, runPrims_nil, Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega), rd_set_ne (by omega), rd_set_ne (by omega)]
    · unfold rdE2 rdK
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, hc1, eval_add']
      rw [hz, hsucc]
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, h1.rd_wv hg'.1, h1.rd_wv (show 256 ≤ (st.i r).toNat + 1 by omega)]
    · have : x ≠ 176 := by unfold Kp at hx; omega
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    show Rel inp (runPrims [.const d 0, .const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd

theorem sim_ldK (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : ER d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldK d r)) s).M (evalQ inp (.ldK d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  simp only [evalQ, ldk]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    simp only [semXIR, runPrims_cons, runPrims_nil, Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega), rd_set_ne (by omega)]
    · unfold rdE2 rdK
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, h1.rd_wv hg'.1]
      rfl
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    show Rel inp (runPrims [.const d 0, .const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd

theorem sim_ldI (I : Array Word) {s : St} (h : Rel inp s.M st) {d r : ℕ} (hw : IR d ∧ IR r) (k : ℕ) :
    Rel inp (semXIR I (comp k (.ldI d r)) s).M (evalQ inp (.ldI d r) st) := by
  obtain ⟨hd, hr⟩ := hw
  have hd' := hd
  unfold IR at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := gPs_run h.inv hr'
  have h1 : Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (gPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 256 ≤ M1.size := h1.inv.1
  simp only [evalQ, ldw]
  by_cases hg : Gd (st.i r).toNat
  · simp only [hg, if_true, w10, if_false]
    have hg' := hg
    unfold Gd at hg'
    simp only [semXIR]
    refine h1.setI hd ?_ (by simp only [size_set]) ?_ fun x hx h1' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by omega)]
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne, hR, h1.rd_wv hg'.1]
    · simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg, if_true, if_false]
    exact sim_setI h1 hd

theorem sim_stE (I : Array Word) {s : St} (h : Rel inp s.M st) {r d : ℕ} (hw : IR r ∧ ER d) (k : ℕ) :
    Rel inp (semXIR I (comp k (.stE r d)) s).M (evalQ inp (.stE r d) st) := by
  obtain ⟨hr, hd⟩ := hw
  have hd' := hd
  unfold ER at hd'
  have hr' : 160 ≤ r ∧ r < 176 := hr
  obtain ⟨g1, g2, g3, g4⟩ := zPs_run h.inv hr'
  have h1 : Rel inp (runPrims (zPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
      (by unfold Kp at ha; omega) (by unfold Kp at ha; omega)
  rw [h.ir r hr] at g1
  rw [comp, sem_seq, sem_blk_eq]
  generalize runPrims (zPs r) s.M = M1 at g1 g2 g3 g4 h1
  have hR := h1.ir r hr
  rw [sem_ite]
  simp only [g1, hR]
  have hs : 2 ^ 31 ≤ M1.size := h1.sz
  simp only [evalQ]
  by_cases hg : Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0
  · simp only [hg, and_self, if_true, w10, if_false]
    have hz := zw_lt hg.1
    set a := (st.i r).toNat with ha
    have hra : rd M1 r = toWord a := by rw [hR, ha, toWord_toNat]
    have hc4 : cTmp = 4 := rfl
    obtain ⟨q1, q2, q3⟩ := store_sem I ⟨M1, s.o⟩ h1.inv (p := r) (v := d) (x := a)
      (by omega) (by omega) hra (by unfold regs; omega) (by omega) (by show a < M1.size; omega)
    have hs2 : (semXIR I (.store r d) ⟨M1, s.o⟩).M.size = M1.size := size_sem I _ _
    set s2 := semXIR I (.store r d) ⟨M1, s.o⟩
    have hz2 : rd s2.M cOne = 1 := q3.2 0 (by decide)
    have hr2 : rd s2.M r = toWord a := by rw [q2 r (by omega) (by omega)]; exact hra
    set s3 := semXIR I (.blk [.op .add 176 r cOne]) s2
    have hs3 : s3.M.size = M1.size := by rw [size_sem, hs2]
    have hi3 : Inv s3.M := inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) q3
    have hsz2 : 2 ^ 31 ≤ s2.M.size := by rw [hs2]; exact hs
    have h176 : rd s3.M 176 = toWord (a + 1) := by
      show rd (runPrims [.op .add 176 r cOne] s2.M) 176 = _
      simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
        runPrims_nil, Prim.run, rd_set_self, hr2, hz2]
      simp [XOp.eval, toWord, BitVec.ofNat_add]
    have f3 : ∀ x, x ≠ 176 → rd s3.M x = rd s2.M x := fun x hx ↦ by
      show rd (runPrims [.op .add 176 r cOne] s2.M) x = _
      simp (disch := omega) only [runPrims_cons, runPrims_nil, Prim.run, rd_set_ne]
    obtain ⟨p1, p2, p3⟩ := store_sem I s3 hi3 (p := 176) (v := d + 1) (x := a + 1)
      (by omega) (by omega) h176 (by unfold regs; omega) (by omega) (by rw [hs3]; omega)
    show Rel inp (semXIR I (.store 176 (d + 1)) s3).M _
    refine h1.setZ hg.1 hg.2 p3 (by rw [size_sem, hs3]) ?_ fun x hx hx1 hx2 ↦ ?_
    · rw [← h1.er d hd]
      unfold rdE2 rdK
      rw [p1, p2 a (by omega) (by omega), f3 a (by omega), q1, f3 (d + 1) (by omega),
        q2 (d + 1) (by omega) (by omega)]
    · have : x ≠ 176 := by unfold Kp at hx; omega
      have : x ≠ cTmp := by unfold Kp at hx; omega
      rw [p2 x hx2 (by assumption), f3 x (by assumption), q2 x hx1 (by assumption)]
  · simp only [hg, if_false]
    exact h1


/-- **The simulation.** -/
theorem sim (I : Array Word) : ∀ (c : Q) (k : ℕ) (s : St) (st : QS), WFQ k c → Rel inp s.M st →
    Rel inp (semXIR I (comp k c) s).M (evalQ inp c st)
  | .mulE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_mulE h hw
  | .addE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_addE h hw
  | .invE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_invE h hw
  | .movE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_movE h hw
  | .cstE .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_cstE h hw
  | .ptE .., k, _, _, hw, h => sim_ptE I h hw k
  | .ldE .., k, _, _, hw, h => sim_ldE I h hw k
  | .ldK .., k, _, _, hw, h => sim_ldK I h hw k
  | .ldI .., k, _, _, hw, h => sim_ldI I h hw k
  | .stE .., k, _, _, hw, h => sim_stE I h hw k
  | .setI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_setI h hw
  | .opI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_opI h hw
  | .imI .., k, s, _, hw, h => by simp only [comp, sem_blk_eq]; exact sim_imI h hw
  | .seq p q, k, s, st, hw, h => sim I q k _ _ hw.2 (sim I p k s st hw.1 h)
  | .ite r p q, k, s, st, hw, h => by
    rw [comp, sem_ite]
    simp only [evalQ, h.ir r hw.1]
    split_ifs
    · exact sim I q k s st hw.2.2 h
    · exact sim I p k s st hw.2.1 h
  | .loop n b, k, s, st, hw, h => by
    obtain ⟨hk, hn, hb⟩ := hw
    rw [comp, sem_seq, sem_blk_eq]
    have hs : 256 ≤ s.M.size := h.inv.1
    have h1 : Rel inp (runPrims [.const (183 + 2 * k) (toWord n)] s.M) st :=
      h.frame (inv_runPrims (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _)
        fun a ha ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst]; unfold Kp at ha; omega) _
    have hN : rd (runPrims [.const (183 + 2 * k) (toWord n)] s.M) (183 + 2 * k) = toWord n := by
      simp (disch := omega) only [runPrims_cons, runPrims_nil, Prim.run, rd_set_self]
    generalize runPrims [.const (183 + 2 * k) (toWord n)] s.M = M1 at h1 hN
    simp only [evalQ]
    refine loopK_run I (comp (k + 1) b) (fun j s' ↦ Rel inp s'.M ((evalQ inp b)^[j] st)) ⟨M1, s.o⟩
      h1.inv (by omega) (by unfold regs; omega) (by omega) hN hn ?_ ?_
    · exact h1.frame (inv_entryK h1.inv (by omega)) (size_entryK ..) fun a ha ↦
        entryK_frame _ (by unfold Kp at ha; omega) (by unfold Kp cTmp at *; omega)
    · intro j s' _ hP
      rw [Function.iterate_succ_apply']
      have h2 := sim I b (k + 1) s' _ hb hP
      exact h2.frame (inv_decS h2.inv (by omega)) (size_decS ..) fun a ha ↦
        rd_decS (by unfold Kp at ha; omega) _

end Cases

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MQP =====
section

/-!
# CN-MATSF: reasoning about `evalQ`

Syntactic write sets (`wrI`, `wrE`, `hasSt`) with their frame lemmas, the counted loop `forQ` and its
invariant rule, address macros, and the guarded loads on input and zone cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD

/-- Index registers a statement names as a destination. -/
def wrI : Q → ℕ → Bool
  | .ldI d _, r => d == r
  | .setI d _, r => d == r
  | .opI _ d _ _, r => d == r
  | .imI d _, r => d == r
  | .seq p q, r => wrI p r || wrI q r
  | .ite _ p q, r => wrI p r || wrI q r
  | .loop _ b, r => wrI b r
  | _, _ => false

/-- `E2` registers a statement names as a destination. -/
def wrE : Q → ℕ → Bool
  | .mulE d _ _, a => d == a
  | .addE d _ _, a => d == a
  | .invE d _, a => d == a
  | .movE d _, a => d == a
  | .cstE d _ _, a => d == a
  | .ptE d _, a => d == a
  | .ldE d _, a => d == a
  | .ldK d _, a => d == a
  | .seq p q, a => wrE p a || wrE q a
  | .ite _ p q, a => wrE p a || wrE q a
  | .loop _ b, a => wrE b a
  | _, _ => false

/-- Whether a statement stores. -/
def hasSt : Q → Bool
  | .stE .. => true
  | .seq p q => hasSt p || hasSt q
  | .ite _ p q => hasSt p || hasSt q
  | .loop _ b => hasSt b
  | _ => false

variable {inp : ℕ → Word}

/-- A goal about a state, kept unreduced (so `sq` can match it). -/
def At (P : QS → Prop) (y : QS) : Prop := P y

theorem iterate_inv {α : Type} (f : α → α) (P : α → Prop) (h : ∀ x, P x → P (f x)) :
    ∀ n x, P x → P (f^[n] x)
  | 0, _, hx => hx
  | n + 1, x, hx => by rw [Function.iterate_succ_apply']; exact h _ (iterate_inv f P h n x hx)

theorem i_of_wrI {r : ℕ} : ∀ (c : Q) (st : QS), wrI c r = false → (evalQ inp c st).i r = st.i r
  | .mulE .., _, _ | .addE .., _, _ | .invE .., _, _ | .movE .., _, _ | .cstE .., _, _
  | .ptE .., _, _ | .ldE .., _, _ | .ldK .., _, _ => rfl
  | .stE .., st, _ => by simp only [evalQ]; split <;> rfl
  | .ldI d _, _, h | .setI d _, _, h | .opI _ d _ _, _, h | .imI d _, _, h => by
    simp only [wrI, beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q, st, h => by
    simp only [wrI, Bool.or_eq_false_iff] at h
    simp only [evalQ]; rw [i_of_wrI q _ h.2, i_of_wrI p _ h.1]
  | .ite _ p q, st, h => by
    simp only [wrI, Bool.or_eq_false_iff] at h
    simp only [evalQ]; split
    · exact i_of_wrI q _ h.2
    · exact i_of_wrI p _ h.1
  | .loop n b, st, h => by
    simp only [wrI] at h
    simp only [evalQ]
    exact iterate_inv _ (fun x : QS ↦ x.i r = st.i r) (fun x hx ↦ (i_of_wrI b x h).trans hx) n st rfl

theorem e_of_wrE {a : ℕ} : ∀ (c : Q) (st : QS), wrE c a = false → (a < 256 ∨ hasSt c = false) →
    (evalQ inp c st).e a = st.e a
  | .ldI .., _, _, _ | .setI .., _, _, _ | .opI .., _, _, _ | .imI .., _, _, _ => rfl
  | .stE r d, st, _, h => by
    simp only [evalQ]; split
    · rename_i hz
      have := zw_lt hz.1
      rcases h with h | h
      · exact Function.update_of_ne (by omega) _ _
      · simp [hasSt] at h
    · rfl
  | .mulE d _ _, _, h, _ | .addE d _ _, _, h, _ | .invE d _, _, h, _ | .movE d _, _, h, _
  | .cstE d _ _, _, h, _ | .ptE d _, _, h, _ | .ldE d _, _, h, _ | .ldK d _, _, h, _ => by
    simp only [wrE, beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q, st, h, h' => by
    simp only [wrE, Bool.or_eq_false_iff] at h
    simp only [hasSt, Bool.or_eq_false_iff] at h'
    simp only [evalQ]
    rw [e_of_wrE q _ h.2 (h'.imp id And.right), e_of_wrE p _ h.1 (h'.imp id And.left)]
  | .ite _ p q, st, h, h' => by
    simp only [wrE, Bool.or_eq_false_iff] at h
    simp only [hasSt, Bool.or_eq_false_iff] at h'
    simp only [evalQ]; split
    · exact e_of_wrE q _ h.2 (h'.imp id And.right)
    · exact e_of_wrE p _ h.1 (h'.imp id And.left)
  | .loop n b, st, h, h' => by
    simp only [wrE] at h
    simp only [hasSt] at h'
    simp only [evalQ]
    exact iterate_inv _ (fun x : QS ↦ x.e a = st.e a) (fun x hx ↦ (e_of_wrE b x h h').trans hx) n st rfl

/-! ## Words -/

theorem toWord_add (a b : ℕ) : toWord a + toWord b = toWord (a + b) := (BitVec.ofNat_add a b).symm

theorem toWord_mul (a b : ℕ) : toWord a * toWord b = toWord (a * b) := (BitVec.ofNat_mul a b).symm

theorem tn {a : ℕ} (h : a < 2 ^ 64) : (toWord a).toNat = a := Nat.mod_eq_of_lt h

theorem xor_toWord_eq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (toWord a ^^^ toWord b) = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 h)
    rwa [tn ha, tn hb] at this
  · rintro rfl; exact BitVec.xor_self

theorem wK_inj' (x : K) : wK x.toBitVec = x := BF64.toBitVec_injective (wK_toBitVec _)

theorem wK_eq_zero' {w : Word} : wK w = 0 ↔ w = 0 := by
  constructor
  · intro h; rw [← wK_toBitVec w, h]; rfl
  · rintro rfl; rfl

/-! ## The counted loop -/

/-- `r := r + 1` (scratch `174`). -/
def inc (r : ℕ) : Q := .seq (.setI 174 1) (.opI .add r r 174)

/-- `for r < n: b`. -/
def forQ (r n : ℕ) (b : Q) : Q := .seq (.setI r 0) (.loop n (.seq b (inc r)))

/-- An index register set. -/
def setIs (st : QS) (r : ℕ) (w : Word) : QS := { st with i := Function.update st.i r w }

theorem inc_eval (y : QS) {r : ℕ} (h174 : r ≠ 174) (h4 : 4 ≤ r) :
    evalQ inp (inc r) y = setIs (setIs y 174 1) r (y.i r + 1) := by
  simp only [inc, evalQ, iv, setIs, if_neg (show ¬ r < 4 by omega), if_neg (show ¬ (174 : ℕ) < 4 by omega),
    Function.update_self, Function.update_of_ne h174]
  rfl

theorem toWord_succ (j : ℕ) : toWord j + 1 = toWord (j + 1) := toWord_add j 1

/-- **The loop rule**: an invariant `P j` that ignores the scratch `174` and the counter `r`. -/
theorem forQ_spec {r n : ℕ} {b : Q} (hr : wrI b r = false) (h174 : r ≠ 174) (h4 : 4 ≤ r)
    (hn : n < 2 ^ 64) (P : ℕ → QS → Prop)
    (hst : ∀ j st w1 w2, P j st → P j (setIs (setIs st 174 w1) r w2))
    (st : QS) (h0 : P 0 st)
    (hs : ∀ j < n, ∀ st', st'.i r = toWord j → P j st' → At (P (j + 1)) (evalQ inp b st')) :
    P n (evalQ inp (forQ r n b) st) ∧ (evalQ inp (forQ r n b) st).i r = toWord n := by
  simp only [forQ, evalQ]
  suffices H : ∀ j ≤ n, P j ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)) ∧
      ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)).i r = toWord j from H n le_rfl
  intro j hj
  induction j with
  | zero =>
    refine ⟨?_, by simp [setIs]; rfl⟩
    have := hst 0 st (st.i 174) 0 h0
    simp only [setIs, Function.update_eq_self] at this
    exact this
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (evalQ inp (.seq b (inc r)))^[j] (setIs st r 0) = x at h1 h2
    have hb := hs j (by omega) x h2 h1
    have hbi : (evalQ inp b x).i r = toWord j := (i_of_wrI b x hr).trans h2
    simp only [evalQ]
    rw [inc_eval _ h174 h4, hbi, toWord_succ]
    exact ⟨hst (j + 1) _ 1 _ hb, by simp [setIs]⟩

/-! ## Addresses -/

/-- `d := m·r + base` (scratch `174`). -/
def adr (d base m r : ℕ) : Q :=
  .seq (.setI 174 (toWord m)) (.seq (.opI .mul d 174 r) (.seq (.setI 174 (toWord base)) (.opI .add d d 174)))

/-- `d := m₁·r₁ + base + m₂·r₂` (scratch `173`, `174`). -/
def adr2 (d base m1 r1 m2 r2 : ℕ) : Q :=
  .seq (adr d base m1 r1) (.seq (.setI 174 (toWord m2)) (.seq (.opI .mul 173 174 r2) (.opI .add d d 173)))

theorem adr_i {d base m r j : ℕ} (st : QS) (hr : st.i r = toWord j) (hd : 4 ≤ d) (hd' : d ≠ 174)
    (hr4 : 4 ≤ r) (hr' : r ≠ 174) :
    (evalQ inp (adr d base m r) st).i = Function.update (Function.update st.i 174 (toWord base)) d
      (toWord (m * j + base)) := by
  simp only [adr, evalQ, iv]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [Function.update_self, Function.update_of_ne hd', Function.update_of_ne (Ne.symm hd'),
    Function.update_of_ne hr', hr, toWord_mul, toWord_add]
  funext x
  by_cases h1 : x = d
  · subst h1; simp only [Function.update_self]; show toWord m * toWord j + toWord base = _
    rw [toWord_mul, toWord_add]
  · by_cases h2 : x = 174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem adr_e (d base m r : ℕ) (st : QS) : (evalQ inp (adr d base m r) st).e = st.e := rfl


theorem adr_eval {d base m r : ℕ} (st : QS) (hd : 4 ≤ d) (hd' : d ≠ 174) (hr4 : 4 ≤ r) (hr' : r ≠ 174) :
    evalQ inp (adr d base m r) st =
      setIs (setIs st 174 (toWord base)) d (toWord m * st.i r + toWord base) := by
  simp only [adr, evalQ, iv, setIs]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1
  funext x
  by_cases h1 : x = d
  · subst h1
    simp only [Function.update_self, Function.update_of_ne hd']
    rw [Function.update_of_ne hr']; rfl
  · by_cases h2 : x = 174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem adr2_eval {d base m1 r1 m2 r2 : ℕ} (st : QS) (hd : 4 ≤ d) (hd' : d ≠ 174) (hd'' : d ≠ 173)
    (hr4 : 4 ≤ r1) (hr1 : r1 ≠ 174) (hr2 : 4 ≤ r2) (h1 : r2 ≠ 174) (h2 : r2 ≠ d) (h3 : r2 ≠ 173) :
    evalQ inp (adr2 d base m1 r1 m2 r2) st =
      setIs (setIs (setIs st 174 (toWord m2)) 173 (toWord m2 * st.i r2)) d
        (toWord m1 * st.i r1 + toWord base + toWord m2 * st.i r2) := by
  simp only [adr2, evalQ]
  rw [adr_eval st hd hd' hr4 hr1]
  simp only [evalQ, iv, setIs]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne hd', Function.update_of_ne (Ne.symm hd''), Function.update_of_ne hd'',
    Function.update_of_ne h3]
  congr 1
  funext x
  by_cases e1 : x = d
  · subst e1; simp [Function.update_of_ne hd', Function.update_of_ne hd'']; rfl
  · by_cases e2 : x = 173
    · subst e2; simp [Function.update_of_ne (Ne.symm hd''), Function.update_of_ne (show (173 : ℕ) ≠ 174 by decide)]; rfl
    · by_cases e3 : x = 174
      · subst e3; simp [Function.update_of_ne (Ne.symm hd')]
      · simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]

@[simp] theorem setIs_e (st : QS) (r : ℕ) (w : Word) : (setIs st r w).e = st.e := rfl
@[simp] theorem setIs_i (st : QS) (r : ℕ) (w : Word) : (setIs st r w).i = Function.update st.i r w := rfl

/-- An input `E2` value. -/
def inE (inp : ℕ → Word) (a : ℕ) : E2 := ⟨wK (inp a), wK (inp (a + 1))⟩

theorem ldv_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) (h1 : ¬ Zw (a + 1)) : ldv inp st a = inE inp a := by
  simp only [ldv, wv, if_pos hg, if_neg h0, if_neg h1, inE]

theorem ldv_zone {st : QS} {a : ℕ} (hz : Zw a) (he : a % 2 = 0) : ldv inp st a = st.e a := by
  have := zw_lt hz
  have h1 : Zw (a + 1) := by unfold Zw at *; omega
  simp only [ldv, wv, if_pos (show Gd a by unfold Gd; omega), if_pos hz, if_pos he, if_pos h1,
    if_neg (show ¬ (a + 1) % 2 = 0 by omega), show a + 1 - 1 = a by omega, wK_inj']

theorem ldk_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) : ldk inp st a = ⟨wK (inp a), 0⟩ := by
  simp only [ldk, wv, if_pos hg, if_neg h0]

theorem ldw_inp {st : QS} {a : ℕ} (hg : Gd a) (h0 : ¬ Zw a) : ldw inp st a = inp a := by
  simp only [ldw, wv, if_pos hg, if_neg h0]

theorem stE_eval {st : QS} {r d a : ℕ} (hr : (st.i r).toNat = a) (hz : Zw a) (he : a % 2 = 0) :
    evalQ inp (.stE r d) st = { st with e := Function.update st.e a (st.e d) } := by
  simp only [evalQ, hr, hz, he, and_self, if_true]


theorem ev_seq (p q : Q) (st : QS) : evalQ inp (.seq p q) st = evalQ inp q (evalQ inp p st) := rfl
theorem ev_mulE (d a b : ℕ) (st : QS) :
    evalQ inp (.mulE d a b) st = { st with e := Function.update st.e d (st.e a * st.e b) } := rfl
theorem ev_addE (d a b : ℕ) (st : QS) :
    evalQ inp (.addE d a b) st = { st with e := Function.update st.e d (st.e a + st.e b) } := rfl
theorem ev_cstE (d : ℕ) (w0 w1 : Word) (st : QS) :
    evalQ inp (.cstE d w0 w1) st = { st with e := Function.update st.e d ⟨wK w0, wK w1⟩ } := rfl
theorem ev_ldE (d r : ℕ) (st : QS) :
    evalQ inp (.ldE d r) st = { st with e := Function.update st.e d (ldv inp st (st.i r).toNat) } := rfl
theorem ev_ldK (d r : ℕ) (st : QS) :
    evalQ inp (.ldK d r) st = { st with e := Function.update st.e d (ldk inp st (st.i r).toNat) } := rfl
theorem ev_ldI (d r : ℕ) (st : QS) :
    evalQ inp (.ldI d r) st = setIs st d (ldw inp st (st.i r).toNat) := rfl
theorem ev_ite (r : ℕ) (p q : Q) (st : QS) :
    evalQ inp (.ite r p q) st = if st.i r = 0 then evalQ inp q st else evalQ inp p st := rfl


/-! ## Step facts (one statement at a time; the state stays atomic)

Each `F_*` gives the facts `R x … y` of one statement's result `y`; `sq` chains them: a goal `P (evalQ (p; q) x)`
becomes `∀ y, R y → P (evalQ q y)`. -/

theorem sq {P R : QS → Prop} {p q : Q} {x : QS} (h : R (evalQ inp p x)) (k : ∀ y, R y → At P (evalQ inp q y)) :
    At P (evalQ inp (.seq p q) x) := k _ h

theorem sq1 {P R : QS → Prop} {p : Q} {x : QS} (h : R (evalQ inp p x)) (k : ∀ y, R y → P y) :
    At P (evalQ inp p x) := k _ h

/-- The facts of an address computation. -/
def FA (x : QS) (d : ℕ) (w : Word) (y : QS) : Prop :=
  y.e = x.e ∧ y.i d = w ∧ ∀ r', r' ≠ d → r' ≠ 173 → r' ≠ 174 → y.i r' = x.i r'

theorem F_adr (x : QS) {d base m r j : ℕ} (hx : x.i r = toWord j) (hd : 4 ≤ d) (hd' : d ≠ 174) (hr4 : 4 ≤ r)
    (hr' : r ≠ 174) : FA x d (toWord (m * j + base)) (evalQ inp (adr d base m r) x) := by
  rw [adr_eval x hd hd' hr4 hr']
  refine ⟨rfl, ?_, fun r' h1 _ h2 ↦ ?_⟩
  · simp only [setIs_i, Function.update_self, hx, toWord_mul, toWord_add]
  · simp only [setIs_i, Function.update_of_ne h1, Function.update_of_ne h2]

theorem F_adr2 (x : QS) {d base m1 r1 m2 r2 j1 j2 : ℕ} (hx1 : x.i r1 = toWord j1) (hx2 : x.i r2 = toWord j2)
    (hd : 4 ≤ d) (hd' : d ≠ 174) (hd'' : d ≠ 173) (hr4 : 4 ≤ r1) (hr1 : r1 ≠ 174) (hr2 : 4 ≤ r2)
    (h1 : r2 ≠ 174) (h2 : r2 ≠ d) (h3 : r2 ≠ 173) :
    FA x d (toWord (m1 * j1 + base + m2 * j2)) (evalQ inp (adr2 d base m1 r1 m2 r2) x) := by
  rw [adr2_eval x hd hd' hd'' hr4 hr1 hr2 h1 h2 h3]
  refine ⟨rfl, ?_, fun r' e1 e2 e3 ↦ ?_⟩
  · simp only [setIs_i, Function.update_self, hx1, hx2, toWord_mul, toWord_add]
  · simp only [setIs_i, Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]

/-- The facts of an `E2` cell write. -/
def FE (x : QS) (d : ℕ) (v : E2) (y : QS) : Prop := y.i = x.i ∧ y.e d = v ∧ ∀ c, c ≠ d → y.e c = x.e c

theorem F_E {x : QS} {d : ℕ} {v : E2} : FE x d v { x with e := Function.update x.e d v } :=
  ⟨rfl, Function.update_self .., fun _ h ↦ Function.update_of_ne h ..⟩

theorem F_mulE (x : QS) (d a b : ℕ) : FE x d (x.e a * x.e b) (evalQ inp (.mulE d a b) x) := F_E
theorem F_addE (x : QS) (d a b : ℕ) : FE x d (x.e a + x.e b) (evalQ inp (.addE d a b) x) := F_E
theorem F_invE (x : QS) (d a : ℕ) : FE x d (x.e a)⁻¹ (evalQ inp (.invE d a) x) := F_E
theorem F_movE (x : QS) (d a : ℕ) : FE x d (x.e a) (evalQ inp (.movE d a) x) := F_E
theorem F_cstE (x : QS) (d : ℕ) (w0 w1 : Word) : FE x d ⟨wK w0, wK w1⟩ (evalQ inp (.cstE d w0 w1) x) := F_E
theorem F_ptE (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d ⟨Lvm6.Subfield32.point a, 0⟩ (evalQ inp (.ptE d r) x) := by
  show FE x d _ { x with e := Function.update x.e d ⟨Lvm6.Subfield32.point (x.i r).toNat, 0⟩ }
  rw [hx, tn ha]; exact F_E
theorem F_ldE (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d (ldv inp x a) (evalQ inp (.ldE d r) x) := by
  show FE x d _ { x with e := Function.update x.e d (ldv inp x (x.i r).toNat) }
  rw [hx, tn ha]; exact F_E
theorem F_ldK (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FE x d (ldk inp x a) (evalQ inp (.ldK d r) x) := by
  show FE x d _ { x with e := Function.update x.e d (ldk inp x (x.i r).toNat) }
  rw [hx, tn ha]; exact F_E

/-- The facts of an index register write. -/
def FI (x : QS) (d : ℕ) (w : Word) (y : QS) : Prop := y.e = x.e ∧ y.i d = w ∧ ∀ r, r ≠ d → y.i r = x.i r

theorem F_I {x : QS} {d : ℕ} {w : Word} : FI x d w (setIs x d w) :=
  ⟨rfl, Function.update_self .., fun _ h ↦ Function.update_of_ne h ..⟩

theorem F_setI (x : QS) (d : ℕ) (w : Word) : FI x d w (evalQ inp (.setI d w) x) := F_I
theorem F_ldI (x : QS) (d r : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) :
    FI x d (ldw inp x a) (evalQ inp (.ldI d r) x) := by
  show FI x d _ (setIs x d (ldw inp x (x.i r).toNat))
  rw [hx, tn ha]; exact F_I
theorem F_opI (x : QS) (o : XOp) (d a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    FI x d (o.eval (x.i a) (x.i b)) (evalQ inp (.opI o d a b) x) := by
  show FI x d _ (setIs x d (o.eval (iv x a) (iv x b)))
  simp only [iv, if_neg (show ¬ a < 4 by omega), if_neg (show ¬ b < 4 by omega)]
  exact F_I
theorem F_imI (x : QS) (r d : ℕ) : FI x r (x.e d).im.toBitVec (evalQ inp (.imI r d) x) := F_I

theorem F_stE (x : QS) (r d : ℕ) {a : ℕ} (hx : x.i r = toWord a) (ha : a < 2 ^ 64) (hz : Zw a)
    (he : a % 2 = 0) : FE x a (x.e d) (evalQ inp (.stE r d) x) := by
  have : (x.i r).toNat = a := by rw [hx, tn ha]
  rw [stE_eval this hz he]
  exact F_E

/-- A two-way branch on a flag. -/
theorem F_ite {R : QS → Prop} {r : ℕ} {p q : Q} {x : QS} (h1 : x.i r ≠ 0 → R (evalQ inp p x))
    (h2 : x.i r = 0 → R (evalQ inp q x)) : R (evalQ inp (.ite r p q) x) := by
  rw [ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›

end Lvm6.Whir.PQ.BLD.MQ

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module ScanDsl =====
section

/-!
# CN-SCAN: a verified compiler for `E2` expressions with sums, products and lets

`EE` is an `E2` expression language over the heap (cells, points of words), with `Σ`/`Π` over
`range n`, word-guarded `if`, `let` and `τ`. `comp e d` compiles it to `XIR` (no stores) at depth `d`;
`comp_spec`: run from a context `Ctx`, it leaves `eden e d …` in the pair `D d`, writes only `InW d`,
and keeps every heap cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Lvm6.Whir.PQ.BLD.Scan.Dsl

open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)

/-! ## Registers -/

/-- Word temporaries `T k = 40 + k` (`k < 24`). -/ def T (k : ℕ) : ℕ := 40 + k
/-- The column register (`rX` of the scan). -/ def xR : ℕ := 66
/-- `E2` pairs `D d = 72 + 2d` (`d < 40`). -/ def D (d : ℕ) : ℕ := 72 + 2 * d
/-- Loop variables `V d = 152 + d`. -/ def V (d : ℕ) : ℕ := 152 + d
/-- Loop counters `C d = 192 + d`. -/ def C (d : ℕ) : ℕ := 192 + d
/-- The loop count register. -/ def NR : ℕ := 232

/-! ## Word expressions -/

/-- Word expressions: literals, the column, loop variables, heap loads, operations. -/
inductive WE where
  | lit (w : Word)
  | col
  | var (j : ℕ)
  | ld (a : WE)
  | op (o : XOp) (a b : WE)

/-- The temporaries a word expression needs above its own. -/
def WE.dep : WE → ℕ
  | .ld a => a.dep
  | .op _ a b => max a.dep (b.dep + 1)
  | _ => 0

/-- Compile a word expression into `T k`. -/
def wc : WE → ℕ → XIR
  | .lit w, k => .blk [.const (T k) w]
  | .col, k => .blk [.op .or (T k) xR xR]
  | .var j, k => .blk [.op .or (T k) (V j) (V j)]
  | .ld a, k => .seq (wc a k) (.load (T k) (T k))
  | .op o a b, k => .seq (wc a k) (.seq (wc b (k + 1)) (.blk [.op o (T k) (T k) (T (k + 1))]))

/-- The value of a word expression (`hp`: the heap). -/
def wden (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) : WE → Word
  | .lit w => w
  | .col => xw
  | .var j => venv j
  | .ld a => hp (wden venv xw hp a).toNat
  | .op o a b => o.eval (wden venv xw hp a) (wden venv xw hp b)

/-- Loads read the heap (`≥ regs`). -/
def wok (venv : ℕ → Word) (xw : Word) (hp : ℕ → Word) : WE → Prop
  | .ld a => wok venv xw hp a ∧ regs ≤ (wden venv xw hp a).toNat
  | .op _ a b => wok venv xw hp a ∧ wok venv xw hp b
  | _ => True

/-- The loop variables a word expression names lie in `Vs`. -/
def WRf (Vs : ℕ → Prop) : WE → Prop
  | .var j => Vs j
  | .ld a => WRf Vs a
  | .op _ a b => WRf Vs a ∧ WRf Vs b
  | _ => True

theorem regs_eq : regs = 256 := rfl

theorem wc_wf : ∀ (a : WE) (k : ℕ), WF (wc a k)
  | .lit _, k => by simp [wc, WF, Prim.dst, T]; omega
  | .col, k => by simp [wc, WF, Prim.dst, T]; omega
  | .var _, k => by simp [wc, WF, Prim.dst, T]; omega
  | .ld a, k => ⟨wc_wf a k, by show 4 ≤ T k; simp only [T]; omega⟩
  | .op _ a b, k => ⟨wc_wf a k, wc_wf b (k + 1), by simp [WF, Prim.dst, T]; omega⟩

theorem wc_writes : ∀ (a : WE) (k i : ℕ), Writes (wc a k) i → T k ≤ i ∧ i < T (k + a.dep + 1)
  | .lit _, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .col, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .var _, k, i, h => by simp [wc, Writes, Prim.dst, T, WE.dep] at h ⊢; omega
  | .ld a, k, i, h => by
    rcases h with h | h
    · have := wc_writes a k i h; simp only [WE.dep]; exact this
    · simp only [Writes] at h; subst h; simp only [T, WE.dep]; omega
  | .op _ a b, k, i, h => by
    rcases h with h | h | h
    · have := wc_writes a k i h; simp only [WE.dep, T] at this ⊢; omega
    · have := wc_writes b (k + 1) i h; simp only [WE.dep, T] at this ⊢; omega
    · simp [Writes, Prim.dst, T, WE.dep] at h ⊢; omega

theorem wc_lok : ∀ (a : WE) (k : ℕ), k + a.dep < 24 → LoK (wc a k)
  | .lit _, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .col, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .var _, k, h => by simp [wc, LoK, Prim.dst, T, regs]; omega
  | .ld a, k, h => ⟨wc_lok a k (by simpa [WE.dep] using h), by simp only [LoK, T, regs]; omega⟩
  | .op _ a b, k, h => by
    simp only [WE.dep] at h
    exact ⟨wc_lok a k (by omega), wc_lok b (k + 1) (by omega), by simp [LoK, Prim.dst, T, regs]; omega⟩

/-- **Word expressions compute their value** into `T k`. -/
theorem wc_spec (I : Array Word) {venv : ℕ → Word} {xw : Word} {hp : ℕ → Word} {Vs : ℕ → Prop} :
    ∀ (a : WE) (k : ℕ) (s : St), Inv s.M → k + a.dep < 24 → WRf Vs a → wok venv xw hp a →
      (∀ j, Vs j → j < 40 ∧ rd s.M (V j) = venv j) → rd s.M xR = xw → (∀ i, regs ≤ i → rd s.M i = hp i) →
      rd (semXIR I (wc a k) s).M (T k) = wden venv xw hp a
  | .lit w, k, s, hM, hk, _, _, _, _, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    exact rd_set_self (by simp only [T, regs] at *; omega)
  | .col, k, s, hM, hk, _, _, _, hx, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    rw [rd_set_self (by simp only [T, regs] at *; omega), hx]; simp
  | .var j, k, s, hM, hk, hR, _, hV, _, _ => by
    have hs := hM.1
    simp only [wc, semXIR, runPrims, List.foldl, Prim.run, wden]
    rw [rd_set_self (by simp only [T, regs] at *; omega), (hV j hR).2]; simp
  | .ld a, k, s, hM, hk, hR, ho, hV, hx, hh => by
    have hs := hM.1
    have ha := wc_spec I a k s hM (by simpa [WE.dep] using hk) hR ho.1 hV hx hh
    have hI1 : Inv (semXIR I (wc a k) s).M := inv_sem I (wc_wf a k) hM
    have hs1 := hI1.1
    show rd ((semXIR I (wc a k) s).M.setIfInBounds (T k)
      (rd (semXIR I (wc a k) s).M (rd (semXIR I (wc a k) s).M (T k)).toNat)) (T k) = _
    rw [rd_set_self (by simp only [T, regs] at *; omega), ha, hframeK I _ s _ _ ho.2, hh _ ho.2]
    · rfl
    · exact wc_lok a k (by simpa [WE.dep] using hk)
  | .op o a b, k, s, hM, hk, hR, ho, hV, hx, hh => by
    simp only [WE.dep] at hk
    have hs := hM.1
    have ha := wc_spec I a k s hM (by omega) hR.1 ho.1 hV hx hh
    set s1 := semXIR I (wc a k) s
    have hI1 : Inv s1.M := inv_sem I (wc_wf a k) hM
    have hfr1 : ∀ i, i < regs → ¬ (T k ≤ i ∧ i < T (k + a.dep + 1)) → rd s1.M i = rd s.M i :=
      fun i hi hn => frame I _ s (wc_wf a k) hM i hi fun h => hn (wc_writes a k i h)
    have hV1 : ∀ j, Vs j → j < 40 ∧ rd s1.M (V j) = venv j := fun j hj =>
      ⟨(hV j hj).1, by rw [hfr1 _ (by have := (hV j hj).1; simp only [V, regs]; omega)
        (by have := (hV j hj).1; simp only [V, T]; omega)]; exact (hV j hj).2⟩
    have hx1 : rd s1.M xR = xw := by rw [hfr1 _ (by decide) (by simp only [xR, T]; omega)]; exact hx
    have hh1 : ∀ i, regs ≤ i → rd s1.M i = hp i := fun i hi => by
      rw [hframeK I _ s (wc_lok a k (by omega)) i hi]; exact hh i hi
    have hb := wc_spec I b (k + 1) s1 hI1 (by omega) hR.2 ho.2 hV1 hx1 hh1
    set s2 := semXIR I (wc b (k + 1)) s1
    have hI2 : Inv s2.M := inv_sem I (wc_wf b (k + 1)) hI1
    have hs2 := hI2.1
    have ha2 : rd s2.M (T k) = wden venv xw hp a := by
      rw [frame I _ s1 (wc_wf b (k + 1)) hI1 _ (by simp only [T, regs]; omega)
        (fun h => by have := wc_writes b (k + 1) _ h; simp only [T] at this; omega)]
      exact ha
    show rd (runPrims [.op o (T k) (T k) (T (k + 1))] s2.M) (T k) = _
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [T, regs] at *; omega), ha2, hb]
    rfl

/-! ## `E2` expressions -/

/-- `E2` expressions: constants, heap pairs, points of words, let variables, ring operations,
`Σ`/`Π` over `range n` (the variable at the binder's depth), a word-guarded `if`, `let`, `τ`. -/
inductive EE where
  | cst (a b : Word)
  | cell (A : WE)
  | pt (A : WE)
  | lv (j : ℕ)
  | add (a b : EE)
  | mul (a b : EE)
  | inv (a : EE)
  | sum (n : ℕ) (e : EE)
  | prod (n : ℕ) (e : EE)
  | ite (c : WE) (a b : EE)
  | letE (a b : EE)
  | tau (a : EE)

/-- The depth an expression needs above its own. -/
def EE.dep : EE → ℕ
  | .add a b => max a.dep (b.dep + 1)
  | .mul a b => max a.dep (b.dep + 1)
  | .inv a => a.dep
  | .tau a => a.dep
  | .sum _ e => e.dep + 1
  | .prod _ e => e.dep + 1
  | .ite _ a b => max a.dep b.dep
  | .letE a b => max a.dep (b.dep + 1)
  | _ => 0

/-- The largest word-expression depth inside. -/
def EE.wd : EE → ℕ
  | .cell A => A.dep
  | .pt A => A.dep
  | .add a b => max a.wd b.wd
  | .mul a b => max a.wd b.wd
  | .letE a b => max a.wd b.wd
  | .inv a => a.wd
  | .tau a => a.wd
  | .sum _ a => a.wd
  | .prod _ a => a.wd
  | .ite c a b => max c.dep (max a.wd b.wd)
  | _ => 0

/-- The mask `2^32 − 1`. -/ def mask32 : Word := toWord (2 ^ 32 - 1)

/-- `D d := D j`. -/
def movD (d j : ℕ) : List Prim := [.op .or (D d) (D j) (D j), .op .or (D d + 1) (D j + 1) (D j + 1)]

/-- **The compiler**: the value of `e` into `D d`. -/
def comp : EE → ℕ → XIR
  | .cst a b, d => .blk [.const (D d) a, .const (D d + 1) b]
  | .cell A, d => .seq (wc A 0) (.seq (.load (D d) (T 0))
      (.seq (.blk [.op .add (T 0) (T 0) cOne]) (.load (D d + 1) (T 0))))
  | .pt A, d => .seq (wc A 0) (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0]))
  | .lv j, d => .blk (movD d j)
  | .add a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))
  | .mul a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))
  | .inv a, d => .seq (comp a d) (.blk (invE2C (D d) (D d)))
  | .sum n e, d => .seq (.blk [.const (D d) 0, .const (D d + 1) 0, .const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))))
  | .prod n e, d => .seq (.blk [.const (D d) 1, .const (D d + 1) 0, .const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))))
  | .ite c a b, d => .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d))
  | .letE a b, d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (movD d (d + 1))))
  | .tau a, d => .seq (comp a d) (.seq (.blk [.op .or (T 0) (D d) (D d)])
      (.seq (basisCode (T 0) gates.reverse) (.seq (.blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
        (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0])))))

/-- **The value** of an expression at depth `d` (`env`: lets, `venv`: loop variables, `xw`: the
column word, `hp`: the heap). -/
noncomputable def eden : EE → ℕ → (ℕ → E2) → (ℕ → Word) → Word → (ℕ → Word) → E2
  | .cst a b, _, _, _, _, _ => ⟨wK a, wK b⟩
  | .cell A, _, _, venv, xw, hp =>
      ⟨wK (hp (wden venv xw hp A).toNat), wK (hp ((wden venv xw hp A).toNat + 1))⟩
  | .pt A, _, _, venv, xw, hp => ⟨wK (toWord (encode (wden venv xw hp A).toNat)), wK 0⟩
  | .lv j, _, env, _, _, _ => env j
  | .add a b, d, env, venv, xw, hp => eden a d env venv xw hp + eden b (d + 1) env venv xw hp
  | .mul a b, d, env, venv, xw, hp => eden a d env venv xw hp * eden b (d + 1) env venv xw hp
  | .inv a, d, env, venv, xw, hp => (eden a d env venv xw hp)⁻¹
  | .sum n e, d, env, venv, xw, hp =>
      ∑ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e, d, env, venv, xw, hp =>
      ∏ v ∈ range n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b, d, env, venv, xw, hp =>
      if wden venv xw hp c = 0 then eden b d env venv xw hp else eden a d env venv xw hp
  | .letE a b, d, env, venv, xw, hp =>
      eden b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a, d, env, venv, xw, hp =>
      ⟨wK (toWord (encode (decode (eden a d env venv xw hp).re.toBitVec.toNat % 2 ^ 32))), wK 0⟩

/-- **Run-time validity**: heap reads at `≥ regs` (no wrap), loop counts below `2^64`. -/
def eok : EE → ℕ → (ℕ → E2) → (ℕ → Word) → Word → (ℕ → Word) → Prop
  | .cst _ _, _, _, _, _, _ => True
  | .cell A, _, _, venv, xw, hp => wok venv xw hp A ∧ regs ≤ (wden venv xw hp A).toNat ∧
      (wden venv xw hp A).toNat + 1 < 2 ^ 64
  | .pt A, _, _, venv, xw, hp => wok venv xw hp A
  | .lv _, _, _, _, _, _ => True
  | .add a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp
  | .mul a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧ eok b (d + 1) env venv xw hp
  | .inv a, d, env, venv, xw, hp => eok a d env venv xw hp
  | .sum n e, d, env, venv, xw, hp =>
      n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e, d, env, venv, xw, hp =>
      n < 2 ^ 64 ∧ ∀ v < n, eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b, d, env, venv, xw, hp => wok venv xw hp c ∧
      (if wden venv xw hp c = 0 then eok b d env venv xw hp else eok a d env venv xw hp)
  | .letE a b, d, env, venv, xw, hp => eok a d env venv xw hp ∧
      eok b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a, d, env, venv, xw, hp => eok a d env venv xw hp

/-- **Scoping**: let variables in `L`, loop variables in `Vs` (binders extend them at their depth). -/
def Rf : EE → ℕ → (ℕ → Prop) → (ℕ → Prop) → Prop
  | .cst _ _, _, _, _ => True
  | .cell A, _, _, Vs => WRf Vs A
  | .pt A, _, _, Vs => WRf Vs A
  | .lv j, _, L, _ => L j
  | .add a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) L Vs
  | .mul a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) L Vs
  | .inv a, d, L, Vs => Rf a d L Vs
  | .tau a, d, L, Vs => Rf a d L Vs
  | .sum _ e, d, L, Vs => Rf e (d + 1) L (fun j => Vs j ∨ j = d)
  | .prod _ e, d, L, Vs => Rf e (d + 1) L (fun j => Vs j ∨ j = d)
  | .ite c a b, d, L, Vs => WRf Vs c ∧ Rf a d L Vs ∧ Rf b d L Vs
  | .letE a b, d, L, Vs => Rf a d L Vs ∧ Rf b (d + 1) (fun j => L j ∨ j = d) Vs

/-! ## The context and the written registers -/

/-- The registers a compiled expression at depth `d` may write. -/
def InW (d i : ℕ) : Prop :=
  (4 ≤ i ∧ i < 24) ∨ (40 ≤ i ∧ i < 64) ∨ (D d ≤ i ∧ i < 152) ∨ (V d ≤ i ∧ i < 192) ∨
    (C d ≤ i ∧ i < 232) ∨ i = NR

/-- **The context** at depth `d`. -/
structure Ctx (d : ℕ) (L Vs : ℕ → Prop) (env : ℕ → E2) (venv : ℕ → Word) (xw : Word)
    (hp : ℕ → Word) (M : Mem) : Prop where
  inv : Inv M
  lets : ∀ j, L j → j < d ∧ rdE2 M (D j) = env j
  vars : ∀ j, Vs j → j < d ∧ rd M (V j) = venv j
  col : rd M xR = xw
  heap : ∀ i, regs ≤ i → rd M i = hp i

theorem rdE2_congr' {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold Lvm6.X.rdE2 rdK
  rw [h0, h1]

theorem Ctx.frame {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M M' : Mem}
    (h : Ctx d L Vs env venv xw hp M) (hd : d ≤ 39) (hI : Inv M')
    (hr : ∀ i, i < regs → ¬ InW d i → rd M' i = rd M i) (hh : ∀ i, regs ≤ i → rd M' i = rd M i) :
    Ctx d L Vs env venv xw hp M' := by
  refine ⟨hI, fun j hj => ⟨(h.lets j hj).1, ?_⟩, fun j hj => ⟨(h.vars j hj).1, ?_⟩, ?_, fun i hi => ?_⟩
  · have := (h.lets j hj).1
    rw [rdE2_congr' (hr (D j) (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
      (hr (D j + 1) (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))]
    exact (h.lets j hj).2
  · have := (h.vars j hj).1
    rw [hr _ (by simp only [V, regs]; omega) (by simp only [InW, D, V, C, NR]; omega)]
    exact (h.vars j hj).2
  · rw [hr _ (by decide) (by simp only [InW, D, V, C, NR, xR]; omega)]; exact h.col
  · rw [hh i hi]; exact h.heap i hi

theorem Ctx.mono {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) : Ctx (d + 1) L Vs env venv xw hp M :=
  ⟨h.inv, fun j hj => ⟨by have := (h.lets j hj).1; omega, (h.lets j hj).2⟩,
    fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩, h.col, h.heap⟩

theorem Ctx.bindL {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) {a : E2} (ha : rdE2 M (D d) = a) :
    Ctx (d + 1) (fun j => L j ∨ j = d) Vs (Function.update env d a) venv xw hp M := by
  refine ⟨h.inv, fun j hj => ?_, fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩,
    h.col, h.heap⟩
  rcases hj with hj | rfl
  · have := (h.lets j hj).1
    refine ⟨by omega, ?_⟩
    rw [Function.update_of_ne (show j ≠ d by omega)]; exact (h.lets j hj).2
  · exact ⟨by omega, by rw [Function.update_self]; exact ha⟩

theorem Ctx.bindV {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem}
    (h : Ctx d L Vs env venv xw hp M) {w : Word} (hw : rd M (V d) = w) :
    Ctx (d + 1) L (fun j => Vs j ∨ j = d) env (Function.update venv d w) xw hp M := by
  refine ⟨h.inv, fun j hj => ⟨by have := (h.lets j hj).1; omega, (h.lets j hj).2⟩, fun j hj => ?_,
    h.col, h.heap⟩
  rcases hj with hj | rfl
  · have := (h.vars j hj).1
    refine ⟨by omega, ?_⟩
    rw [Function.update_of_ne (show j ≠ d by omega)]; exact (h.vars j hj).2
  · exact ⟨by omega, by rw [Function.update_self]; exact hw⟩

/-- **A program writing only `InW d`** (and no heap) keeps the context. -/
theorem Ctx.run (I : Array Word) {P : XIR} {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d ≤ 39) (hwf : WF P) (hlo : LoK P)
    (hw : ∀ i, Writes P i → InW d i) : Ctx d L Vs env venv xw hp (semXIR I P s).M :=
  h.frame hd (inv_sem I hwf h.inv) (fun i hi hn => Lvm.X.frame I P s hwf h.inv i hi fun hW => hn (hw i hW))
    (fun i hi => hframeK I P s hlo i hi)

/-! ## Static facts of the compiled code -/

theorem lok_basis (r : ℕ) (hr : r < regs) : ∀ gs, LoK (basisCode r gs)
  | [] => by simp [basisCode, LoK]
  | g :: gs => ⟨by simp [LoK, shearCode, Prim.dst, regs] at hr ⊢; omega, lok_basis r hr gs⟩

theorem writes_basis {r i : ℕ} (gs : List Shear) (h : Writes (basisCode r gs) i) :
    i = r ∨ i = 7 ∨ i = 8 := by
  by_contra hn
  simp only [not_or] at hn
  exact basis_no_write r i hn.1 hn.2.1 hn.2.2 gs h

theorem lok_copyPoint (d b : ℕ) (hd : d < regs) : LoK (copyPoint d b) :=
  ⟨by simp [LoK, Prim.dst]; exact hd, lok_basis d hd gates⟩

theorem writes_copyPoint {d b i : ℕ} (h : Writes (copyPoint d b) i) : i = d ∨ i = 7 ∨ i = 8 := by
  rcases h with h | h
  · simp [Writes, Prim.dst] at h; omega
  · exact writes_basis gates h

theorem dstOk_writes {d i : ℕ} {ps : List Prim} (h : DstOk d ps) (hw : Writes (.blk ps) i) :
    (5 ≤ i ∧ i < 24) ∨ i = d ∨ i = d + 1 := by
  obtain ⟨p, hp, rfl⟩ := hw
  exact h p hp

theorem dstOk_lok {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : d + 1 < regs) : LoK (.blk ps) :=
  fun p hp => by have := h p hp; simp only [regs] at *; omega

theorem dstOk_wf {d : ℕ} {ps : List Prim} (h : DstOk d ps) (hd : 4 ≤ d) : WF (.blk ps) :=
  fun p hp => by have := h p hp; omega

theorem InW_mono {d i : ℕ} (h : InW (d + 1) i) : InW d i := by
  simp only [InW, D, V, C, NR] at *; omega

theorem wc_InW {A : WE} {d i : ℕ} (hA : A.dep ≤ 20) (h : Writes (wc A 0) i) : InW d i := by
  have := wc_writes A 0 i h; simp only [InW, T] at *; omega

/-- **What compiled code writes.** -/
theorem comp_writes : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → ∀ i, Writes (comp e d) i → InW d i
  | .cst _ _, d, _, _, i, h => by
    simp [comp, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
  | .cell A, d, hd, hw, i, h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h | h
    · exact wc_InW hw h
    · simp only [Writes] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
    · simp [Writes, Prim.dst, T] at h; simp only [InW]; omega
    · simp only [Writes] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .pt A, d, hd, hw, i, h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h
    · exact wc_InW hw h
    · rcases writes_copyPoint h with h | h | h <;> simp only [InW, D, V, C, NR, EE.dep] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .lv j, d, hd, _, i, h => by
    simp [comp, movD, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega
  | .add a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · rcases dstOk_writes (addE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .mul a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · rcases dstOk_writes (mulE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .inv a, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · rcases dstOk_writes (invE2C_dst _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .sum n e, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · simp only [InW, D, V, C, NR] at *; omega
    · simp only [cTmp] at h; simp only [InW]; omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · exact InW_mono (comp_writes e (d + 1) (by omega) hw i h)
    · rcases dstOk_writes (addE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .prod n e, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · simp only [InW, D, V, C, NR] at *; omega
    · simp only [cTmp] at h; simp only [InW]; omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
    · exact InW_mono (comp_writes e (d + 1) (by omega) hw i h)
    · rcases dstOk_writes (mulE2C_dst _ _ _) h with h | h | h <;> simp only [InW, D, V, C, NR] at * <;> omega
  | .ite c a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact wc_InW (by omega) h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact comp_writes b d (by omega) (by omega) i h
  | .letE a b, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · exact InW_mono (comp_writes b (d + 1) (by omega) (by omega) i h)
    · simp [movD, Writes, Prim.dst] at h; simp only [InW, D, V, C, NR] at *; omega
  | .tau a, d, hd, hw, i, h => by
    simp only [EE.dep, EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · exact comp_writes a d (by omega) (by omega) i h
    · simp [Writes, Prim.dst] at h; simp only [InW, T] at *; omega
    · rcases writes_basis _ h with h | h | h <;> simp only [InW, T] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, T] at *; omega
    · rcases writes_copyPoint h with h | h | h <;> simp only [InW, D, V, C, NR, EE.dep] at * <;> omega
    · simp [Writes, Prim.dst] at h; simp only [InW, D, V, C, NR, EE.dep] at *; omega

theorem body_not_C {e : EE} {d : ℕ} (hd : d + 1 + e.dep ≤ 38) (hw : e.wd ≤ 20) (M : List Prim)
    (hM : DstOk (D d) M) :
    ¬ Writes (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk M))) (C d) := by
  rintro (h | h | h)
  · simp [Writes, Prim.dst, V, C] at h
  · have := comp_writes e (d + 1) hd hw _ h; simp only [InW, D, V, C, NR] at this; omega
  · rcases dstOk_writes hM h with h | h | h <;> simp only [D, C] at h <;> omega

theorem comp_wf : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → WF (comp e d)
  | .cst _ _, d, _, _ => by simp [comp, WF, Prim.dst, D]; omega
  | .cell A, d, _, _ => ⟨wc_wf A 0, by show 4 ≤ D d; simp only [D]; omega,
      by simp [WF, Prim.dst, T], by show 4 ≤ D d + 1; simp only [D]; omega⟩
  | .pt A, d, _, _ => ⟨wc_wf A 0, copyPoint_wf _ _ (by simp only [D]; omega),
      by simp [WF, Prim.dst, D]; omega⟩
  | .lv j, d, _, _ => by simp [comp, movD, WF, Prim.dst, D]; omega
  | .add a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; omega)⟩
  | .mul a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; omega)⟩
  | .inv a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), dstOk_wf (invE2C_dst _ _) (by simp only [D]; omega)⟩
  | .sum n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    refine ⟨by simp [WF, Prim.dst, D, NR]; omega, ⟨by simp only [C, NR, cTmp]; omega,
      by simp only [C, regs]; omega, body_not_C (by omega) hw _ (addE2C_dst _ _ _),
      by simp [WF, Prim.dst, V]; omega, comp_wf e (d + 1) (by omega) hw,
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; omega)⟩⟩
  | .prod n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    refine ⟨by simp [WF, Prim.dst, D, NR]; omega, ⟨by simp only [C, NR, cTmp]; omega,
      by simp only [C, regs]; omega, body_not_C (by omega) hw _ (mulE2C_dst _ _ _),
      by simp [WF, Prim.dst, V]; omega, comp_wf e (d + 1) (by omega) hw,
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; omega)⟩⟩
  | .ite c a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_wf c 0, comp_wf a d (by omega) (by omega), comp_wf b d (by omega) (by omega)⟩
  | .letE a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), comp_wf b (d + 1) (by omega) (by omega),
      by simp [movD, WF, Prim.dst, D]; omega⟩
  | .tau a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_wf a d (by omega) (by omega), by simp [WF, Prim.dst, T],
      basis_wf _ (by simp only [T]; omega) _, by simp [WF, Prim.dst, T],
      copyPoint_wf _ _ (by simp only [D]; omega), by simp [WF, Prim.dst, D]; omega⟩

theorem comp_lok : ∀ (e : EE) (d : ℕ), d + e.dep ≤ 38 → e.wd ≤ 20 → LoK (comp e d)
  | .cst _ _, d, hd, _ => by simp [comp, LoK, Prim.dst, D, regs, EE.dep] at *; omega
  | .cell A, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok A 0 (by omega), by simp only [LoK, D, regs]; omega,
      by simp [LoK, Prim.dst, T, regs], by simp only [LoK, D, regs]; omega⟩
  | .pt A, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok A 0 (by omega), lok_copyPoint _ _ (by simp only [D, regs]; omega),
      by simp [LoK, Prim.dst, D, regs]; omega⟩
  | .lv j, d, hd, _ => by simp [comp, movD, LoK, Prim.dst, D, regs, EE.dep] at *; omega
  | .add a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      dstOk_lok (addE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .mul a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      dstOk_lok (mulE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .inv a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), dstOk_lok (invE2C_dst _ _) (by simp only [D, regs]; omega)⟩
  | .sum n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨by simp [LoK, Prim.dst, D, NR, regs]; omega, by simp only [C, regs]; omega,
      by simp [LoK, Prim.dst, V, regs]; omega, comp_lok e (d + 1) (by omega) hw,
      dstOk_lok (addE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .prod n e, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨by simp [LoK, Prim.dst, D, NR, regs]; omega, by simp only [C, regs]; omega,
      by simp [LoK, Prim.dst, V, regs]; omega, comp_lok e (d + 1) (by omega) hw,
      dstOk_lok (mulE2C_dst _ _ _) (by simp only [D, regs]; omega)⟩
  | .ite c a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨wc_lok c 0 (by omega), comp_lok a d (by omega) (by omega), comp_lok b d (by omega) (by omega)⟩
  | .letE a b, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), comp_lok b (d + 1) (by omega) (by omega),
      by simp [movD, LoK, Prim.dst, D, regs]; omega⟩
  | .tau a, d, hd, hw => by
    simp only [EE.dep, EE.wd] at hd hw
    exact ⟨comp_lok a d (by omega) (by omega), by simp [LoK, Prim.dst, T, regs],
      lok_basis _ (by simp only [T, regs]; omega) _, by simp [LoK, Prim.dst, T, regs],
      lok_copyPoint _ _ (by simp only [D, regs]; omega), by simp [LoK, Prim.dst, D, regs]; omega⟩

/-! ## The compiler is correct -/

theorem rdE2_mk (M : Mem) (r : ℕ) : rdE2 M r = ⟨wK (rd M r), wK (rd M (r + 1))⟩ := rfl

theorem sem_blk (I : Array Word) (ps : List Prim) (t : St) : semXIR I (.blk ps) t = ⟨runPrims ps t.M, t.o⟩ :=
  rfl

theorem sem_seq (I : Array Word) (p q : XIR) (t : St) : semXIR I (.seq p q) t = semXIR I q (semXIR I p t) :=
  rfl

theorem sem_load (I : Array Word) (d a : ℕ) (t : St) :
    semXIR I (.load d a) t = ⟨t.M.setIfInBounds d (rd t.M (rd t.M a).toNat), t.o⟩ := rfl

theorem Ctx.wcV {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {M : Mem} (h : Ctx d L Vs env venv xw hp M)
    (hd : d ≤ 39) : ∀ j, Vs j → j < 40 ∧ rd M (V j) = venv j :=
  fun j hj => ⟨by have := (h.vars j hj).1; omega, (h.vars j hj).2⟩

theorem cOne_val {M : Mem} (hM : Inv M) : rd M cOne = 1 := hM.2 0 (by decide)

theorem toNat_add_one {w : Word} (h : w.toNat + 1 < 2 ^ 64) : (XOp.add.eval w 1).toNat = w.toNat + 1 := by
  show (w + 1).toNat = _
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem and_mask_toNat {n : ℕ} (hn : n < 2 ^ 64) : (XOp.and.eval (toWord n) mask32).toNat = n % 2 ^ 32 := by
  show (toWord n &&& toWord (2 ^ 32 - 1)).toNat = _
  rw [BitVec.toNat_and, toNat_toWord hn, toNat_toWord (by norm_num), Nat.and_two_pow_sub_one_eq_mod]

theorem sub_one_word {m : ℕ} (hm : m + 1 < 2 ^ 64) : XOp.sub.eval (toWord (m + 1)) 1 = toWord m := by
  rw [show (1 : Word) = toWord 1 from rfl, sub_toWord hm (by omega)]; rfl

/-- **The loop of a `Σ`/`Π`.** -/
theorem loop_fold (I : Array Word) {d n : ℕ} {e : EE} {L Vs : ℕ → Prop} {env venv xw hp}
    (hn : n < 2 ^ 64) (hd : d + 1 + e.dep ≤ 38) (hw : e.wd ≤ 20) (f : ℕ → E2)
    (IH : ∀ v < n, ∀ t : St, Ctx (d + 1) L (fun j => Vs j ∨ j = d) env (Function.update venv d (toWord v)) xw hp t.M →
      rdE2 (semXIR I (comp e (d + 1)) t).M (D (d + 1)) = f v)
    (Mc : List Prim) (hMc : DstOk (D d) Mc) (g : E2 → E2 → E2)
    (hg : ∀ M : Mem, Inv M → rdE2 (runPrims Mc M) (D d) = g (rdE2 M (D d)) (rdE2 M (D (d + 1))))
    (F : ℕ → E2) (hF : ∀ m < n, F m = g (F (m + 1)) (f m))
    (s : St) (hs : Ctx d L Vs env venv xw hp s.M) (h0 : rdE2 s.M (D d) = F n) (hN : rd s.M NR = toWord n) :
    let r := semXIR I (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
      (.seq (comp e (d + 1)) (.blk Mc)))) s
    rdE2 r.M (D d) = F 0 ∧ Ctx d L Vs env venv xw hp r.M := by
  intro r
  have hd39 : d ≤ 39 := by omega
  let P : ℕ → St → Prop := fun j t =>
    Ctx d L Vs env venv xw hp t.M ∧ rd t.M (C d) = toWord (n - j) ∧ rdE2 t.M (D d) = F (n - j)
  have hfin : P n r := by
    refine loopK_run I _ P s hs.inv (by simp only [C]; omega) (by simp only [C, regs]; omega)
      (by simp only [NR, C]; omega) hN hn ?_ ?_
    · have hfr : ∀ i, i ≠ C d → i ≠ cTmp → rd (entryK (C d) NR (toWord n) s.M) i = rd s.M i :=
        fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      refine ⟨hs.frame hd39 (inv_entryK hs.inv (by simp only [C]; omega))
        (fun i _ hn' => hfr i (fun h => hn' (by simp only [InW, h, C]; omega))
          (fun h => hn' (by simp only [InW, h, cTmp]; omega)))
        (fun i hi => hfr i (by simp only [C, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)),
        ?_, ?_⟩
      · exact entryK_count hs.inv (by simp only [C]; omega) (by simp only [C, regs]; omega)
          (by simp only [NR, C]; omega) hN
      · show rdE2 (entryK (C d) NR (toWord n) s.M) (D d) = F (n - 0)
        rw [rdE2_congr' (hfr _ (by simp only [D, C]; omega) (by simp only [D, cTmp]; omega))
          (hfr _ (by simp only [D, C]; omega) (by simp only [D, cTmp]; omega)), h0, Nat.sub_zero]
    · intro j t hj ⟨hc, hC, hA⟩
      have hs := hc.inv.1
      set m := n - j - 1 with hm
      have hnj : n - j = m + 1 := by omega
      -- the loop variable
      set t1 := semXIR I (.blk [.op .sub (V d) (C d) cOne]) t
      have hv1 : rd t1.M (V d) = toWord m := by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) (V d) = _
        simp only [runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [V, regs] at *; omega), hC, cOne_val hc.inv, hnj,
          sub_one_word (by omega)]
      have hfr1 : ∀ i, i ≠ V d → rd t1.M i = rd t.M i := fun i hi => by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) i = _
        simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)
      have hw1 : WF (.blk [.op .sub (V d) (C d) cOne]) := by simp [WF, Prim.dst, V]; omega
      have hl1 : LoK (.blk [.op .sub (V d) (C d) cOne]) := by simp [LoK, Prim.dst, V, regs]; omega
      have hc1 : Ctx d L Vs env venv xw hp t1.M := hc.run I hd39 hw1 hl1 (fun i h => by
        obtain ⟨p, hp, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; simp only [InW, Prim.dst, V]; omega)
      -- the body
      set t2 := semXIR I (comp e (d + 1)) t1
      have hval := IH m (by omega) t1 (hc1.bindV hv1)
      have hwf2 := comp_wf e (d + 1) (by omega) hw
      have hfr2 : ∀ i, i < regs → ¬ InW (d + 1) i → rd t2.M i = rd t1.M i := fun i hi hn' =>
        Lvm.X.frame I _ t1 hwf2 hc1.inv i hi fun h => hn' (comp_writes e (d + 1) (by omega) hw i h)
      have hc2 : Ctx d L Vs env venv xw hp t2.M := hc1.run I hd39 hwf2 (comp_lok e (d + 1) (by omega) hw)
        (fun i h => InW_mono (comp_writes e (d + 1) (by omega) hw i h))
      have hA2 : rdE2 t2.M (D d) = F (m + 1) := by
        rw [rdE2_congr' (hfr2 _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
          (hfr2 _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega)),
          rdE2_congr' (hfr1 _ (by simp only [D, V]; omega)) (hfr1 _ (by simp only [D, V]; omega)), hA, hnj]
      have hC2 : rd t2.M (C d) = toWord (m + 1) := by
        rw [hfr2 _ (by simp only [C, regs]; omega) (by simp only [InW, D, V, C, NR]; omega),
          hfr1 _ (by simp only [C, V]; omega), hC, hnj]
      -- the combine
      set t3 := semXIR I (.blk Mc) t2
      have hA3 : rdE2 t3.M (D d) = F m := by
        show rdE2 (runPrims Mc t2.M) (D d) = _
        rw [hg _ hc2.inv, hA2, hval, ← hF m (by omega)]
      have hc3 : Ctx d L Vs env venv xw hp t3.M := hc2.run I hd39 (dstOk_wf hMc (by simp only [D]; omega))
        (dstOk_lok hMc (by simp only [D, regs]; omega))
        (fun i h => by rcases dstOk_writes hMc h with h | h | h <;> simp only [InW, D] at h ⊢ <;> omega)
      have hC3 : rd t3.M (C d) = toWord (m + 1) := by
        rw [show t3.M = runPrims Mc t2.M from rfl,
          frame_of_dstOk hMc _ (by simp only [C]; omega) (by simp only [C, D]; omega)
            (by simp only [C, D]; omega), hC2]
      -- the decrement
      have e3 : semXIR I (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk Mc))) t = t3 :=
        rfl
      rw [e3]
      have hs3 := hc3.inv.1
      refine ⟨hc3.frame hd39 (inv_decS hc3.inv (by simp only [C]; omega))
        (fun i _ hn' => rd_decS (fun h => hn' (by simp only [InW, ← h, C]; omega)) _)
        (fun i hi => rd_decS (by simp only [C, regs] at *; omega) _), ?_, ?_⟩
      · rw [show n - (j + 1) = m by omega]
        exact rd_decS_self hc3.inv (by simp only [C, regs]; omega) hC3 (by omega)
      · rw [show n - (j + 1) = m by omega, rdE2_congr' (rd_decS (by simp only [C, D]; omega) _)
          (rd_decS (by simp only [C, D]; omega) _)]
        exact hA3
  obtain ⟨hc, -, hA⟩ := hfin
  rw [Nat.sub_self] at hA
  exact ⟨hA, hc⟩

theorem e2_zero : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl
theorem e2_one : (⟨wK 1, wK 0⟩ : E2) = 1 := rfl

theorem Ctx.runC (I : Array Word) {e : EE} {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d + e.dep ≤ 38) (hw : e.wd ≤ 20) :
    Ctx d L Vs env venv xw hp (semXIR I (comp e d) s).M :=
  h.run I (by omega) (comp_wf e d hd hw) (comp_lok e d hd hw) (comp_writes e d hd hw)

/-- After `comp b (d + 1)`, the pair `D d` is unchanged. -/
theorem comp_keepD (I : Array Word) {b : EE} {d : ℕ} (hd : d + 1 + b.dep ≤ 38) (hw : b.wd ≤ 20) (t : St)
    (ht : Inv t.M) : rdE2 (semXIR I (comp b (d + 1)) t).M (D d) = rdE2 t.M (D d) := by
  have hfr : ∀ i, i < regs → ¬ InW (d + 1) i → rd (semXIR I (comp b (d + 1)) t).M i = rd t.M i :=
    fun i hi hn' => Lvm.X.frame I _ t (comp_wf b (d + 1) hd hw) ht i hi fun h =>
      hn' (comp_writes b (d + 1) hd hw i h)
  exact rdE2_congr' (hfr _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))
    (hfr _ (by simp only [D, regs]; omega) (by simp only [InW, D, V, C, NR]; omega))

theorem opnd_D {d : ℕ} (hd : d ≤ 39) : E2K.Opnd (D d) := by simp only [E2K.Opnd, D, regs]; omega

theorem rd_load_self (I : Array Word) {d a : ℕ} {t : St} (hd : d < t.M.size) :
    rd (semXIR I (.load d a) t).M d = rd t.M (rd t.M a).toNat := rd_set_self hd

theorem rd_load_ne (I : Array Word) {d a i : ℕ} {t : St} (hi : d ≠ i) :
    rd (semXIR I (.load d a) t).M i = rd t.M i := rd_set_ne hi

theorem size_load (I : Array Word) (d a : ℕ) (t : St) : (semXIR I (.load d a) t).M.size = t.M.size :=
  size_set ..

theorem rd_op_self (I : Array Word) {o : XOp} {d a b : ℕ} {t : St} (hd : d < t.M.size) :
    rd (semXIR I (.blk [.op o d a b]) t).M d = o.eval (rd t.M a) (rd t.M b) := rd_set_self hd

theorem rd_op_ne (I : Array Word) {o : XOp} {d a b i : ℕ} {t : St} (hi : d ≠ i) :
    rd (semXIR I (.blk [.op o d a b]) t).M i = rd t.M i := rd_set_ne hi

theorem movD_spec {M : Mem} (hM : Inv M) {d j : ℕ} (hd : D d + 1 < regs) (hj : D d ≠ D j + 1) :
    rdE2 (runPrims (movD d j) M) (D d) = rdE2 M (D j) := by
  have hs := hM.1
  have h1 : D d < M.size := by omega
  have h2 : D d + 1 < M.size := by omega
  have n1 : D d + 1 ≠ D d := by omega
  rw [rdE2_mk, rdE2_mk]
  simp [movD, runPrims, Prim.run, rd_set, h1, h2, n1, hj]

theorem init_spec (I : Array Word) {d : ℕ} {L Vs : ℕ → Prop} {env venv xw hp} {s : St}
    (h : Ctx d L Vs env venv xw hp s.M) (hd : d ≤ 38) (a : Word) (n : ℕ) :
    let t := semXIR I (.blk [.const (D d) a, .const (D d + 1) 0, .const NR (toWord n)]) s
    Ctx d L Vs env venv xw hp t.M ∧ rdE2 t.M (D d) = ⟨wK a, wK 0⟩ ∧ rd t.M NR = toWord n := by
  intro t
  have hs := h.inv.1
  refine ⟨h.run I (by omega) (by simp [WF, Prim.dst, D, NR]; omega) (by simp [LoK, Prim.dst, D, NR, regs]; omega)
    (fun i hW => by
      obtain ⟨p, hp', rfl⟩ := hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> simp only [Prim.dst, InW, D, V, C, NR] <;> first | omega | simp), ?_, ?_⟩
  · have h1 : D d < s.M.size := by simp only [D, regs] at *; omega
    have h2 : D d + 1 < s.M.size := by simp only [D, regs] at *; omega
    have h3 : NR < s.M.size := by simp only [NR, regs] at *; omega
    have n1 : D d + 1 ≠ D d := by omega
    have n2 : NR ≠ D d := by simp only [NR, D]; omega
    have n3 : NR ≠ D d + 1 := by simp only [NR, D]; omega
    show rdE2 (runPrims _ s.M) (D d) = _
    rw [rdE2_mk]
    simp [runPrims, Prim.run, rd_set, h1, h2, h3, n1, n2, n3]
  · have h3 : NR < s.M.size := by simp only [NR, regs] at *; omega
    show rd (runPrims _ s.M) NR = _
    simp [runPrims, Prim.run, rd_set, h3]

/-- **The compiler is correct**: from a context at depth `d`, `comp e d` leaves `eden e d …` in `D d`. -/
theorem comp_spec (I : Array Word) : ∀ (e : EE) (d : ℕ) (L Vs : ℕ → Prop) (env : ℕ → E2) (venv : ℕ → Word)
    (xw : Word) (hp : ℕ → Word) (s : St), Ctx d L Vs env venv xw hp s.M → Rf e d L Vs →
      eok e d env venv xw hp → d + e.dep ≤ 38 → e.wd ≤ 20 →
      rdE2 (semXIR I (comp e d) s).M (D d) = eden e d env venv xw hp
  | .cst a b, d, L, Vs, env, venv, xw, hp, s, h, _, _, hd, _ => by
    have hs := h.inv.1
    show rdE2 (runPrims [.const (D d) a, .const (D d + 1) b] s.M) (D d) = _
    rw [rdE2_mk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by simp only [D]; omega), rd_set_self (by simp only [size_set, D, regs, EE.dep] at *; omega),
      rd_set_self (by simp only [size_set, D, regs, EE.dep] at *; omega)]
    rfl
  | .cell A, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hoA, hge, hlt⟩ := ho
    have hs := h.inv.1
    have hc1 := h.run I (by omega) (wc_wf A 0) (wc_lok A 0 (by omega)) (fun i hW => wc_InW (d := d) hw hW)
    have hT := wc_spec I A 0 s h.inv (by omega) hR hoA (h.wcV (by omega)) h.col h.heap
    have hs1 := hc1.inv.1
    have h2 : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (D d) =
        hp (wden venv xw hp A).toNat := by
      rw [rd_load_self I (by simp only [D, regs] at *; omega), hT, hc1.heap _ hge]
    have hT2 : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (T 0) = wden venv xw hp A := by
      rw [rd_load_ne I (by simp only [D, T]; omega), hT]
    have h1' : rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M cOne = 1 := by
      rw [rd_load_ne I (by simp only [D, cOne]; omega)]; exact cOne_val hc1.inv
    have hsz2 : regs ≤ (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M.size := by
      rw [size_load]; exact hs1
    have hT3 : (rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (T 0)).toNat =
        (wden venv xw hp A).toNat + 1 := by
      rw [rd_op_self I (by simp only [T, regs] at *; omega), hT2, h1']
      exact toNat_add_one hlt
    have h3 : rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (D d) = hp (wden venv xw hp A).toNat := by
      rw [rd_op_ne I (by simp only [D, T]; omega), h2]
    have hh3 : rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M ((wden venv xw hp A).toNat + 1) =
        hp ((wden venv xw hp A).toNat + 1) := by
      rw [rd_op_ne I (by simp only [T, regs] at *; omega), rd_load_ne I (by simp only [D, regs] at *; omega)]
      exact hc1.heap _ (by omega)
    have hsz3 : regs ≤ (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M.size := by
      show regs ≤ (runPrims _ _).size
      rw [size_runPrims]; exact hsz2
    show rdE2 (semXIR I (.load (D d + 1) (T 0)) (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)))).M (D d) = _
    rw [rdE2_mk, rd_load_ne I (by omega), rd_load_self I (by simp only [D, regs] at *; omega), h3, hT3, hh3]
    rfl
  | .pt A, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have hc1 := h.run I (by omega) (wc_wf A 0) (wc_lok A 0 (by omega)) (fun i hW => wc_InW (d := d) hw hW)
    have hT := wc_spec I A 0 s h.inv (by omega) hR ho (h.wcV (by omega)) h.col h.heap
    have hcp := copyPoint_eq (D d) (T 0) (by simp only [D]; omega) (by simp only [D, regs]; omega) I _ hc1.inv
    have hI2 := inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; omega)) hc1.inv
    have hs2 := hI2.1
    simp only [comp, sem_seq, sem_blk]
    rw [rdE2_mk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega), rd_set_self (by simp only [D, regs] at *; omega), hcp, hT]
    rfl
  | .lv j, d, L, Vs, env, venv, xw, hp, s, h, hR, _, hd, _ => by
    simp only [Rf] at hR
    have hj := (h.lets j hR).1
    simp only [comp, sem_seq, sem_blk]
    rw [movD_spec h.inv (by simp only [D, regs]; omega) (by simp only [D]; omega)]
    exact (h.lets j hR).2
  | .add a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by omega) (by omega)
    have hk := comp_keepD I (b := b) (d := d) (by omega) (by omega) _ hc1.inv
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [addE2C_spec hI2 (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)) (by simp only [D]; omega)
      (by simp only [D]; omega), hk, ha, hb]
    rfl
  | .mul a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by omega) (by omega)
    have hk := comp_keepD I (b := b) (d := d) (by omega) (by omega) _ hc1.inv
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [mulE2C_spec hI2 (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)), hk, ha, hb]
    rfl
  | .inv a, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR ho (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    simp only [comp, sem_seq, sem_blk]
    rw [invE2C_spec hc1.inv (opnd_D (by omega)) (opnd_D (by omega)), ha]
    rfl
  | .sum n e, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hn, ho⟩ := ho
    obtain ⟨hc1, h0, hN⟩ := init_spec I h (by omega) 0 n
    have hl := loop_fold I hn (by omega) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by omega) hw)
      (addE2C (D d) (D d) (D (d + 1))) (addE2C_dst _ _ _) (· + ·)
      (fun M hM => addE2C_spec hM (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega))
        (by simp only [D]; omega) (by simp only [D]; omega))
      (fun m => ∑ v ∈ Ico m n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.sum_eq_sum_Ico_succ_bot hm, add_comm])
      _ hc1 (by rw [h0, Finset.Ico_self, sum_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden, range_eq_Ico])
  | .prod n e, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    obtain ⟨hn, ho⟩ := ho
    obtain ⟨hc1, h0, hN⟩ := init_spec I h (by omega) 1 n
    have hl := loop_fold I hn (by omega) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by omega) hw)
      (mulE2C (D d) (D d) (D (d + 1))) (mulE2C_dst _ _ _) (· * ·)
      (fun M hM => mulE2C_spec hM (opnd_D (by omega)) (opnd_D (by omega)) (opnd_D (by omega)))
      (fun m => ∏ v ∈ Ico m n, eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.prod_eq_prod_Ico_succ_bot hm, mul_comm])
      _ hc1 (by rw [h0, Finset.Ico_self, prod_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden, range_eq_Ico])
  | .ite c a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have hc1 := h.run I (by omega) (wc_wf c 0) (wc_lok c 0 (by omega))
      (fun i hW => wc_InW (d := d) (by omega) hW)
    have hT := wc_spec I c 0 s h.inv (by omega) hR.1 ho.1 (h.wcV (by omega)) h.col h.heap
    rw [show comp (.ite c a b) d = .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d)) from rfl, sem_seq,
      show ∀ t, semXIR I (.ite (T 0) (comp a d) (comp b d)) t =
        if rd t.M (T 0) = 0 then semXIR I (comp b d) t else semXIR I (comp a d) t from fun _ => rfl, hT]
    simp only [eden]
    have ho2 := ho.2
    split_ifs with hz
    · rw [if_pos hz] at ho2
      exact comp_spec I b d L Vs env venv xw hp _ hc1 hR.2.2 ho2 (by omega) (by omega)
    · rw [if_neg hz] at ho2
      exact comp_spec I a d L Vs env venv xw hp _ hc1 hR.2.1 ho2 (by omega) (by omega)
  | .letE a b, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hb := comp_spec I b (d + 1) _ Vs _ venv xw hp _ (hc1.bindL ha) hR.2 ho.2 (by omega) (by omega)
    have hI2 := inv_sem I (comp_wf b (d + 1) (by omega) (by omega)) hc1.inv
    simp only [comp, sem_seq, sem_blk]
    rw [movD_spec hI2 (by simp only [D, regs]; omega) (by simp only [D]; omega), hb]
    rfl
  | .tau a, d, L, Vs, env, venv, xw, hp, s, h, hR, ho, hd, hw => by
    simp only [EE.dep, EE.wd, Rf, eok] at hd hw hR ho
    have ha := comp_spec I a d L Vs env venv xw hp s h hR ho (by omega) (by omega)
    have hc1 := h.runC I (e := a) (by omega) (by omega)
    have hs1 := hc1.inv.1
    -- T0 := re
    have hI2 := inv_sem I (P := .blk [.op .or (T 0) (D d) (D d)]) (by simp [WF, Prim.dst, T]) hc1.inv
    have h2 : rd (semXIR I (.blk [.op .or (T 0) (D d) (D d)]) (semXIR I (comp a d) s)).M (T 0) =
        rd (semXIR I (comp a d) s).M (D d) := by
      rw [rd_op_self I (by simp only [T, regs] at *; omega)]; simp only [eval_or, BitVec.or_self]
    -- decode
    have hg : ∀ g ∈ gates.reverse, g.Good ∧ g.bit < 64 := fun g hg => gates_bounded g (List.mem_reverse.mp hg)
    have h3 := basis_sem (T 0) (by simp only [T]; omega) (by simp only [T]; omega) gates.reverse hg I _ hI2
    rw [h2] at h3
    have hI3 := inv_sem I (basis_wf (T 0) (by simp only [T]; omega) gates.reverse) hI2
    have hs3 := hI3.1
    -- mask
    have hdec : decode (rd (semXIR I (comp a d) s).M (D d)).toNat < 2 ^ 64 :=
      change_bounded (fun g hg' => (hg g hg').1) (rd _ _).isLt
    have h4 : (rd (semXIR I (.blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
        (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s)))).M (T 0)).toNat = decode (rd (semXIR I (comp a d) s).M (D d)).toNat % 2 ^ 32 := by
      have a0 : T 0 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size := by simp only [T, regs] at *; omega
      have a1 : T 1 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size := by simp only [T, regs] at *; omega
      rw [sem_blk]
      simp only [runPrims, List.foldl, Prim.run, rd_set, size_set, a0, a1, and_true, if_true,
        show T 1 ≠ T 0 by simp only [T]; omega, if_false, show T 0 ≠ T 1 by simp only [T]; omega]
      rw [h3]
      exact and_mask_toNat hdec
    have hI4 := inv_sem I (P := .blk [.const (T 1) mask32, .op .and (T 0) (T 0) (T 1)])
      (by simp [WF, Prim.dst, T]) hI3
    have h5 := copyPoint_eq (D d) (T 0) (by simp only [D]; omega) (by simp only [D, regs]; omega) I _ hI4
    have hI5 := inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; omega)) hI4
    have hs5 := hI5.1
    simp only [comp, sem_seq]
    rw [sem_blk, rdE2_mk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega), rd_set_self (by simp only [D, regs] at *; omega), h5, h4]
    simp only [eden, ← ha]
    rw [show (rdE2 (semXIR I (comp a d) s).M (D d)).re = rdK (semXIR I (comp a d) s).M (D d) from rfl, rdK_word]

end Lvm6.Whir.PQ.BLD.Scan.Dsl


end


end

section
-- Matrix

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module BLDKer =====
section

/-!
# CN-BLD core (machine-independent): the `E2`-span of the lifted `𝒩(S)` is a laid-out system

`In2PQ` asks for `span_E2 K = SysSet dom g S nr dD A` with `K = V2.N.ker … S = liftV b '' 𝒩(S)`. Here `𝒩(S)`
(crypto-notes `NS`, `O = ∅`) is the part of `𝒱_S` (`deg D < |S| − d`, `deg P_i < |S|`, `P = D·U` on `S`) where the
defect `∂(D, P) = Σ_i P_i ψ_i − D v` vanishes.

**`span_liftV_NS`**: if the `B32` matrix `A` (`nr` rows, `dD + 1` columns, `|S| = d + dD + 1`) cuts out exactly
the defect's kernel on `𝒱_S` (`hA`: for every `φ ∈ 𝒱_S`, `A·coeff(φ.1) = 0 ↔ ∂φ = 0`), then the `E2`-span of
`liftV b '' 𝒩(S)` is `SysSet` of `A` (entries mapped to `E2`). Generic in the module `M`, the rows `ψ`, the claim
`v`, the basis `b` and the word `g`. The `⊇` direction splits an `E2` solution `D` into its `b`-coordinates
`D_t ∈ B32[X]`; each solves the `B32` system (the rows have `B32` entries and `b` is independent), so with the
interpolants `P_t = Interp_S(D_t·U)` it lies in `𝒩(S)`, and `Σ_t b_t·liftV(D_t, P_t) = (D, P)` (the lanes agree on
the `|S|` points of `S` and have degree `< |S|`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest

variable {M : Type} [AddCommGroup M] [Module B32 M] [Module B32[X] M] [IsScalarTower B32 B32[X] M]

/-- The positions as `B32` points. -/
noncomputable abbrev xB : Fin (2 ^ 17) → B32 := fun p ↦ domB 17 (by norm_num) p

theorem injOn_xB (S : Finset (Fin (2 ^ 17))) : Set.InjOn xB (S : Set (Fin (2 ^ 17))) :=
  fun _ _ _ _ h ↦ domB_injective 17 (by norm_num) h

theorem domE_eq (p : Fin (2 ^ 17)) :
    Lvm6.Subfield32.Deployed.domE 17 (by norm_num) p = ((xB p : B32) : E2) := rfl

/-- `𝒩(S)` membership with `O = ∅`. -/
theorem mem_NS_iff (d : ℕ) (U : Fin (2 ^ 17) → Row64 → B32) (ψ : Row64 → M) (v : M)
    (S : Finset (Fin (2 ^ 17))) (φ : Vec B32 Row64) :
    φ ∈ NS d xB U ∅ ψ v S ↔ φ ∈ VS d xB U S ∧ defect ψ v φ = 0 := by
  simp only [NS, kerOn, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩

/-- `𝒱_S` membership. -/
theorem mem_VS_iff (d : ℕ) (U : Fin (2 ^ 17) → Row64 → B32) (S : Finset (Fin (2 ^ 17))) (φ : Vec B32 Row64) :
    φ ∈ VS d xB U S ↔ φ.1.degree < (S.card - d : ℕ) ∧ (∀ i, (φ.2 i).degree < (d + (S.card - d) : ℕ)) ∧
      ∀ p ∈ S, Fits xB U φ p := Iff.rfl

/-- The lifted lanes evaluate as `D·g` on `S`. -/
theorem eval_liftT (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 17) (0 + 4)) (φ : Vec B32 Row64)
    (p : Fin (2 ^ 17)) (hφ : Fits xB (rereadU b g) φ p) (u : Fin (0 + 4) → Bool) :
    (liftT b φ.2 u).eval ((xB p : B32) : E2) =
      (φ.1.map (algebraMap B32 E2)).eval ((xB p : B32) : E2) * g u p := by
  have e : ∀ q : B32[X], aeval ((xB p : B32) : E2) q = ((q.eval (xB p) : B32) : E2) := fun q ↦
    aeval_algebraMap_apply_eq_algebraMap_eval (xB p) q
  simp only [liftT, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, e]
  conv_rhs => rw [← b.sum_repr (g u p)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hφ (u, t), Subfield.coe_mul, Subfield.smul_def]
  show b t * (_ * ((b.repr (g u p) t : B32) : E2)) = _
  ring

/-- `SysSet` contains `0`. -/
theorem sysSet_zero (dom : Fin (2 ^ 17) ↪ E2) (g : Wd E2 (2 ^ 17) (0 + 4)) (S : Finset (Fin (2 ^ 17)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) :
    (0 : E2[X] × Tup E2 (0 + 4)) ∈ SysSet dom g S nr dD A := by
  refine ⟨by simp, fun i _ ↦ by simp, fun u ↦ ⟨?_, fun x _ ↦ by simp⟩⟩
  simp only [Prod.snd_zero, Pi.zero_apply, degree_zero]
  exact WithBot.bot_lt_coe _

/-- `SysSet` is closed under `+`. -/
theorem sysSet_add (dom : Fin (2 ^ 17) ↪ E2) (g : Wd E2 (2 ^ 17) (0 + 4)) (S : Finset (Fin (2 ^ 17)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) {χ χ' : E2[X] × Tup E2 (0 + 4)} (h : χ ∈ SysSet dom g S nr dD A)
    (h' : χ' ∈ SysSet dom g S nr dD A) : χ + χ' ∈ SysSet dom g S nr dD A := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨(natDegree_add_le _ _).trans (max_le h1 h1'), fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · simp only [Prod.fst_add, coeff_add, mul_add, sum_add_distrib, h2 i hi, h2' i hi, add_zero]
  · exact (degree_add_le _ _).trans_lt (max_lt (h3 u).1 (h3' u).1)
  · simp only [Prod.snd_add, Pi.add_apply, eval_add, Prod.fst_add, (h3 u).2 x hx, (h3' u).2 x hx]
    ring

/-- `SysSet` is closed under `E2`-scaling. -/
theorem sysSet_smul (dom : Fin (2 ^ 17) ↪ E2) (g : Wd E2 (2 ^ 17) (0 + 4)) (S : Finset (Fin (2 ^ 17)))
    (nr dD : ℕ) (A : ℕ → ℕ → E2) (c : E2) {χ : E2[X] × Tup E2 (0 + 4)} (h : χ ∈ SysSet dom g S nr dD A) :
    c • χ ∈ SysSet dom g S nr dD A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(natDegree_smul_le _ _).trans h1, fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · simp only [Prod.smul_fst, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [show ∑ j ∈ range (dD + 1), A i j * (c * χ.1.coeff j) =
        c * ∑ j ∈ range (dD + 1), A i j * χ.1.coeff j by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, h2 i hi, mul_zero]
  · exact (degree_smul_le _ _).trans_lt (h3 u).1
  · simp only [Prod.smul_snd, Pi.smul_apply, eval_smul, Prod.smul_fst, smul_eq_mul, (h3 u).2 x hx]
    ring

/-- **The core**: the `E2`-span of the lifted `𝒩(S)` is the laid-out system of a `B32` matrix that cuts out the
defect's kernel on `𝒱_S`. -/
theorem span_liftV_NS (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 17) (0 + 4)) (ψ : Row64 → M) (v : M)
    (d dD nr : ℕ) (S : Finset (Fin (2 ^ 17))) (hS : S.card = d + (dD + 1)) (A : ℕ → ℕ → B32)
    (hA : ∀ φ ∈ VS d xB (rereadU b g) S,
      ((∀ i < nr, ∑ j ∈ range (dD + 1), A i j * φ.1.coeff j = 0) ↔ defect ψ v φ = 0)) :
    ((Submodule.span E2 (liftV b '' (NS d xB (rereadU b g) ∅ ψ v S : Set (Vec B32 Row64)))) :
        Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) g S nr dD (fun i j ↦ ((A i j : B32) : E2)) := by
  have hj : S.card - d = dD + 1 := by omega
  apply Set.Subset.antisymm
  · intro χ hχ
    refine Submodule.span_induction (p := fun χ _ ↦ χ ∈ SysSet _ g S nr dD _) ?_ ?_ ?_ ?_ hχ
    · rintro _ ⟨φ, hφ, rfl⟩
      rw [SetLike.mem_coe, mem_NS_iff, mem_VS_iff, hj] at hφ
      obtain ⟨⟨hd, hP, hF⟩, hdef⟩ := hφ
      have hrow := (hA φ ((mem_VS_iff _ _ _ _).2 ⟨hj ▸ hd, hj ▸ hP, hF⟩)).2 hdef
      refine ⟨?_, fun i hi ↦ ?_, fun u ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
      · simp only [liftV]
        rw [natDegree_map]
        by_cases h0 : φ.1 = 0
        · simp [h0]
        · have := (natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast hd); omega
      · simp only [liftV, coeff_map]
        have := congrArg (fun z : B32 ↦ (z : E2)) (hrow i hi)
        have h2 : ∑ x ∈ range (dD + 1), ((A i x : B32) : E2) * ((φ.1.coeff x : B32) : E2) = 0 := by
          simpa using this
        exact h2
      · simp only [liftV, liftT]
        refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
        rw [← smul_eq_C_mul]
        refine (degree_smul_le _ _).trans_lt ?_
        rw [degree_map]
        have := hP (u, t)
        rw [show d + (dD + 1) = S.card by omega] at this
        exact this
      · simp only [liftV]
        rw [domE_eq]
        exact eval_liftT b g φ x (hF x hx) u
    · exact sysSet_zero _ g S nr dD _
    · intro _ _ _ _ h h'; exact sysSet_add _ g S nr dD _ h h'
    · intro c _ _ h; exact sysSet_smul _ g S nr dD _ c h
  · rintro ⟨D, P⟩ ⟨hD, hrow, hP⟩
    have hD' : D.natDegree ≤ dD := hD
    set Dt : Fin 4 → B32[X] := fun t ↦ coordPoly b D t with hDt
    set Pt : Fin 4 → Row64 → B32[X] := fun t i ↦
      Lagrange.interpolate S xB (fun p ↦ (Dt t).eval (xB p) * rereadU b g p i) with hPt
    have hVS : ∀ t, ((Dt t, Pt t) : Vec B32 Row64) ∈ VS d xB (rereadU b g) S := fun t ↦ by
      rw [mem_VS_iff, hj]
      refine ⟨?_, fun i ↦ ?_, fun p hp i ↦ ?_⟩
      · have h1 := natDegree_coordPoly_le b D t
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show (Dt t).natDegree < dD + 1 by
          simp only [hDt]; omega))
      · rw [show d + (dD + 1) = S.card by omega]
        exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
      · simp only [hPt]
        rw [Lagrange.eval_interpolate_at_node _ (injOn_xB S) hp]
    have hrowt : ∀ t, ∀ i < nr, ∑ j ∈ range (dD + 1), A i j * (Dt t).coeff j = 0 := by
      intro t i hi
      have h := hrow i hi
      have e : ∑ j ∈ range (dD + 1), ((A i j : B32) : E2) * D.coeff j =
          ∑ t, (∑ j ∈ range (dD + 1), A i j * (Dt t).coeff j) • b t := by
        simp only [hDt, coeff_coordPoly, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← b.sum_repr (D.coeff j), Finset.mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        simp only [Subfield.smul_def, smul_eq_mul, Subfield.coe_mul]
        ring
      rw [e] at h
      exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h t
    have hNS : ∀ t, ((Dt t, Pt t) : Vec B32 Row64) ∈ NS d xB (rereadU b g) ∅ ψ v S := fun t ↦
      (mem_NS_iff _ _ _ _ _ _).2 ⟨hVS t, (hA _ (hVS t)).1 (hrowt t)⟩
    have hsum : ((D, P) : E2[X] × Tup E2 (0 + 4)) = ∑ t, b t • liftV b (Dt t, Pt t) := by
      refine Prod.ext ?_ ?_
      · simp only [liftV, Prod.fst_sum, Prod.smul_fst, smul_eq_C_mul]
        exact (sum_coordPoly b D).symm
      · funext u
        simp only [liftV, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
        have hR : (∑ t, b t • liftT b (Pt t) u).degree < S.card := by
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
          refine (degree_smul_le _ _).trans_lt ?_
          simp only [liftT]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t' _ ↦ ?_)
          rw [← smul_eq_C_mul]
          refine (degree_smul_le _ _).trans_lt ?_
          rw [degree_map]
          exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
        have hinj : Set.InjOn (fun p ↦ Lvm6.Subfield32.Deployed.domE 17 (by norm_num) p) (S : Set _) :=
          fun _ _ _ _ h ↦ (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)).injective h
        refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (S.image fun p ↦
          Lvm6.Subfield32.Deployed.domE 17 (by norm_num) p) ?_ ?_
        · rw [card_image_of_injOn hinj]
          exact (degree_sub_le _ _).trans_lt (max_lt (hP u).1 hR)
        · intro y hy
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
          rw [(hP u).2 p hp, eval_finsetSum, domE_eq]
          simp only [eval_smul, smul_eq_mul]
          have e : ∀ t, (liftT b (Pt t) u).eval ((xB p : B32) : E2) =
              ((Dt t).map (algebraMap B32 E2)).eval ((xB p : B32) : E2) * g u p := fun t ↦
            eval_liftT b g (Dt t, Pt t) p (((mem_VS_iff _ _ _ _).1 (hVS t)).2.2 p hp) u
          simp only [e, ← mul_assoc, ← Finset.sum_mul]
          congr 1
          conv_lhs => rw [← sum_coordPoly b D]
          simp only [eval_finsetSum, eval_mul, eval_C, hDt]
    rw [hsum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hNS t, rfl⟩)

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDDef =====
section

/-!
# CN-BLD: the defect rows (`hA` of `span_liftV_NS` for the deployed final claim)

The defect of `φ = (D, P) ∈ 𝒱_S` at the deployed rows `ψ_i = (ψ_i^smp, [Mu_i])`, claim `(ans, v')` splits:
* **sample part** (factor `l` of `E2^80`, `X ↦ ξ_l`): `Σ_i P_i(ξ_l) λ_i α_l^{a_i} − D(ξ_l) v_l`;
* **fold part** (`FoldMod = B32[X]/(minpoly(ζ')∘W_4)`): `[Σ_i P_i Mu_i − D v']`, which `foldE` maps injectively to
  `E2[X]/(N)`, `N = W_4 − ζ'`, where `Mu_i ≡ y'_i` and `v' ≡ V(X)`.
With `P_i = Interp_S(D·U_i)`, both are `B32`-linear in the coefficients of `D`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

/-! ## `FoldMod ↪ E2[X]/(N)` -/

/-- `N ∣ minpoly(z)∘W_4` (mapped to `E2`). -/
theorem Nz_dvd_fold (z : E2) : Nz z ∣ (aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2) := by
  have := Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval, map_zero, sub_zero] at this

/-- **`foldE`**: `[q] ↦ [q mapped to E2] mod N`. -/
noncomputable def foldE (z : E2) : FoldMod splitD z →ₐ[B32] (E2[X] ⧸ Ideal.span {Nz z}) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ B32 (Ideal.span {Nz z})).comp (mapAlg B32 E2)) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, mapAlg_eq_map, Polynomial.map_mul]
    exact dvd_mul_of_dvd_left (Nz_dvd_fold z) _)

theorem foldE_mk (z : E2) (q : B32[X]) :
    foldE z (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (q.map (algebraMap B32 E2)) := by
  rfl

theorem foldE_surjective {z : E2} (hz : z.im ≠ 0) : Function.Surjective (foldE z) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨a + c, by rw [map_add, ha, hc, map_add]⟩
  | monomial n e =>
    obtain ⟨G, hG⟩ := mem_range_aeval (e := e) hz
    refine ⟨Ideal.Quotient.mk _ (aeval W4B G * X ^ n), ?_⟩
    rw [foldE_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.map_mul, Polynomial.map_pow,
      map_X, ← C_mul_X_pow_eq_monomial, ← hG,
      show (aeval W4B G).map (algebraMap B32 E2) * X ^ n - C (aeval z G) * X ^ n =
        ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * X ^ n by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd z G) _

theorem finrank_quotN (z : E2) : Module.finrank B32 (E2[X] ⧸ Ideal.span {Nz z}) = 64 := by
  show Module.finrank B32 (AdjoinRoot (Nz z)) = 64
  rw [← Module.finrank_mul_finrank B32 E2 (AdjoinRoot (Nz z)), finrank_B32,
    (AdjoinRoot.powerBasis' (Nz_monic z)).finrank, AdjoinRoot.powerBasis'_dim, natDegree_Nz]

theorem foldE_injective (bo : OutD) (ha : admD bo) : Function.Injective (foldE (zeta' bo)) := by
  have : Module.Finite B32 (FoldMod splitD (zeta' bo)) := Module.Finite.of_finite
  have h1 := finrank_foldMod bo ha
  have h2 := finrank_quotN (zeta' bo)
  have : Module.Finite B32 (E2[X] ⧸ Ideal.span {Nz (zeta' bo)}) :=
    Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)
    (f := (foldE (zeta' bo)).toLinearMap)).2 (foldE_surjective (zeta'_im ha))

/-! ## Interpolation on `𝒱_S` -/

variable (b : Module.Basis (Fin 4) B32 E2) (g : Wd E2 (2 ^ 17) (0 + 4))

/-- On `𝒱_S` every lane is the interpolant of `D·U` on `S`. -/
theorem lane_interp {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) {φ : Vec B32 Row64}
    (hφ : φ ∈ VS d xB (rereadU b g) S) (i : Row64) :
    φ.2 i = ∑ p ∈ S, C (φ.1.eval (xB p) * rereadU b g p i) * Lagrange.basis S xB p := by
  rw [mem_VS_iff] at hφ
  have h := Lagrange.eq_interpolate (injOn_xB S) (f := φ.2 i) (by
    have := hφ.2.1 i; rwa [show d + (S.card - d) = S.card by omega] at this)
  rw [h, Lagrange.interpolate_apply]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← hφ.2.2 p hp i]

/-- `D(y) = Σ_{j<n} D_j y^j` for `deg D < n`. -/
theorem aeval_eq_range {n : ℕ} {D : B32[X]} (hD : D.degree < n) (y : E2) :
    aeval y D = ∑ j ∈ range n, algebraMap B32 E2 (D.coeff j) * y ^ j := by
  by_cases h0 : D = 0
  · subst h0; simp
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD)]
  exact sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]

/-! ## The sample part -/

/-- `H_l(p) = Σ_i U_{p,i} λ_i α_l^{a_i}` (`= Σ_u α_l^{⟨u⟩} g_u(p)`). -/
noncomputable def Hs (o : (CNPD.shortD b).Coins) (l : Fin 80) (p : Fin (2 ^ 17)) : E2 :=
  ∑ i : Row64, algebraMap B32 E2 (rereadU b g p i) * ((CNPD.shortD b).lam i * (o l).2 ^ (CNPD.shortD b).a i)

/-- **The sample rows**: column `j` of factor `l`, `Σ_{p∈S} x_p^j L_p(ξ_l) H_l(p) − ξ_l^j v_l`. -/
noncomputable def Rs (o : (CNPD.shortD b).Coins) (vv : Fin 80 → E2) (S : Finset (Fin (2 ^ 17))) (l : Fin 80)
    (j : ℕ) : E2 :=
  ∑ p ∈ S, algebraMap B32 E2 (xB p) ^ j * aeval (o l).1.1 (Lagrange.basis S xB p) * Hs b g o l p -
    (o l).1.1 ^ j * vv l

theorem smp_formula {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) (o : (CNPD.shortD b).Coins)
    (vv : Fin 80 → E2) {φ : Vec B32 Row64} (hφ : φ ∈ VS d xB (rereadU b g) S) (l : Fin 80) :
    (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (o l).1.1).symm
        (∑ i, φ.2 i • (CNPD.shortD b).psi o i - φ.1 • Module.AEval.of B32 (Fin 80 → E2) _ vv) l =
      ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) * Rs b g o vv S l j := by
  have hD : φ.1.degree < (S.card - d : ℕ) := ((mem_VS_iff _ _ _ _).1 hφ).1
  simp only [map_sub, map_sum, Module.AEval.of_symm_smul, Short.psi, LinearEquiv.symm_apply_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, aeval_pi_apply₂]
  have hn : φ.1.natDegree < S.card - d ∨ φ.1 = 0 := by
    by_cases h0 : φ.1 = 0
    · exact Or.inr h0
    · exact Or.inl ((natDegree_lt_iff_degree_lt h0).2 hD)
  have hev : ∀ p, φ.1.eval (xB p) = ∑ j ∈ range (S.card - d), φ.1.coeff j * xB p ^ j := fun p ↦ by
    rcases hn with hn | h0
    · exact eval_eq_sum_range' hn _
    · simp [h0]
  rw [aeval_eq_range hD]
  simp only [lane_interp b g hd hφ, map_sum, map_mul, aeval_C, hev, map_pow]
  simp only [Rs, Hs, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  refine congrArg₂ (fun a c : E2 ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by ring
  · exact sum_congr rfl fun j _ ↦ by ring

/-! ## The fold part -/

theorem aeval_polyOf {z t : E2} (hz : z.im ≠ 0) : aeval z (CNPD.polyOf z t) = t := by
  have h := mem_range_aeval (e := t) hz
  unfold CNPD.polyOf
  rw [dif_pos h]
  exact h.choose_spec

/-- `Y(p) = Σ_i U_{p,i} y'_i`. -/
noncomputable def Hf (bo : OutD) (p : Fin (2 ^ 17)) : E2 :=
  ∑ i : Row64, algebraMap B32 E2 (rereadU b g p i) * CNPD.y1 b bo i

/-- `V(X) = Σ_u V_u X_u` (novel basis, over `E2`). -/
noncomputable def VpolB (bo : OutD) : E2[X] :=
  ∑ u : Fin 16, C (bo.V.getD u 0) * (novelB u).map (algebraMap B32 E2)

/-- **The fold column polynomial** `j`: `Σ_{p∈S} x_p^j Y(p) L_p(X) − X^j V(X)` (to be reduced mod `N`). -/
noncomputable def Rf (bo : OutD) (S : Finset (Fin (2 ^ 17))) (j : ℕ) : E2[X] :=
  ∑ p ∈ S, C (algebraMap B32 E2 (xB p) ^ j * Hf b g bo p) * (Lagrange.basis S xB p).map (algebraMap B32 E2) -
    X ^ j * VpolB bo

theorem smul_mkQ {I : Ideal B32[X]} (P q : B32[X]) :
    P • (Ideal.Quotient.mk I q) = Ideal.Quotient.mk I (P * q) := by
  rw [← smul_eq_mul, ← Ideal.Quotient.mkₐ_eq_mk B32[X], map_smul]

theorem defect_fold_mk (bo : OutD) (φ : Vec B32 Row64) :
    ∑ i, φ.2 i • psD b bo i - φ.1 • vD bo = Ideal.Quotient.mk _ (∑ i, φ.2 i * CNPD.MuD b bo i -
      φ.1 * ∑ u : Fin 16, aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD u 0)) * novelB u) := by
  simp only [psD, vD, map_sub, map_sum, Finset.mul_sum, Finset.smul_sum, smul_mkQ]

theorem fold_poly {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) (bo : OutD) {φ : Vec B32 Row64}
    (hφ : φ ∈ VS d xB (rereadU b g) S) :
    ∑ i, (φ.2 i).map (algebraMap B32 E2) * C (CNPD.y1 b bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo =
      ∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j := by
  have hD : φ.1.degree < (S.card - d : ℕ) := ((mem_VS_iff _ _ _ _).1 hφ).1
  have hev : ∀ p, φ.1.eval (xB p) = ∑ j ∈ range (S.card - d), φ.1.coeff j * xB p ^ j := fun p ↦ by
    by_cases h0 : φ.1 = 0
    · simp [h0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD) _
  have hDm : φ.1.map (algebraMap B32 E2) =
      ∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * X ^ j := by
    by_cases h0 : φ.1 = 0
    · simp [h0]
    · rw [(φ.1.map (algebraMap B32 E2)).as_sum_range' (S.card - d) (by
        rw [natDegree_map]; exact (natDegree_lt_iff_degree_lt h0).2 hD)]
      simp only [coeff_map, C_mul_X_pow_eq_monomial]
  rw [hDm]
  simp only [lane_interp b g hd hφ, Polynomial.map_sum, Polynomial.map_mul, map_C, hev, map_sum, map_mul,
    map_pow, Polynomial.map_pow]
  simp only [Rf, Hf, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, map_sum, map_mul]
  refine congrArg₂ (fun a c : E2[X] ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by rw [C_pow]; ring
  · exact sum_congr rfl fun j _ ↦ by ring

theorem Nz_dvd_CNPD.polyOf {z t : E2} (hz : z.im ≠ 0) :
    Nz z ∣ (aeval W4B (CNPD.polyOf z t)).map (algebraMap B32 E2) - C t := by
  have := Nz_dvd z (CNPD.polyOf z t)
  rwa [aeval_polyOf hz] at this

/-- **The fold part**: under `foldE`, the defect's `FoldMod` component is `[Σ_j D_j·Rf_j] mod N`. -/
theorem fold_formula {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) (bo : OutD) (ha : admD bo)
    {φ : Vec B32 Row64} (hφ : φ ∈ VS d xB (rereadU b g) S) :
    foldE (zeta' bo) (∑ i, φ.2 i • psD b bo i - φ.1 • vD bo) =
      Ideal.Quotient.mk _ (∑ j ∈ range (S.card - d), C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j) := by
  have hz := zeta'_im ha
  rw [defect_fold_mk, foldE_mk, ← fold_poly b g hd bo hφ, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have key : (∑ i, φ.2 i * CNPD.MuD b bo i - φ.1 * ∑ u : Fin 16, aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD u 0)) * novelB u).map (algebraMap B32 E2) -
      (∑ i, (φ.2 i).map (algebraMap B32 E2) * C (CNPD.y1 b bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo) =
      ∑ i, (φ.2 i).map (algebraMap B32 E2) * ((CNPD.MuD b bo i).map (algebraMap B32 E2) - C (CNPD.y1 b bo i)) -
        φ.1.map (algebraMap B32 E2) * ∑ u : Fin 16,
          ((aeval W4B (CNPD.polyOf (zeta' bo) (bo.V.getD u 0))).map (algebraMap B32 E2) *
            (novelB u).map (algebraMap B32 E2) -
          C (bo.V.getD u 0) * (novelB u).map (algebraMap B32 E2)) := by
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, VpolB, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [key]
  refine dvd_sub (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (Nz_dvd_CNPD.polyOf hz) _)
    (dvd_mul_of_dvd_right (dvd_sum fun u _ ↦ ?_) _)
  rw [show ∀ a c e : E2[X], c * a - e * a = a * (c - e) from fun a c e ↦ by ring]
  exact dvd_mul_of_dvd_right (Nz_dvd_CNPD.polyOf hz) _

/-! ## The rows -/

/-- **The fold rows**: coefficient `k < 16` of `Rf_j mod N`. -/
noncomputable def RfK (bo : OutD) (S : Finset (Fin (2 ^ 17))) (k j : ℕ) : E2 :=
  ((Rf b g bo S j) %ₘ Nz (zeta' bo)).coeff k

theorem mk_N_eq_zero_iff (z : E2) {n : ℕ} (a : ℕ → E2) (R : ℕ → E2[X]) :
    Ideal.Quotient.mk (Ideal.span {Nz z}) (∑ j ∈ range n, C (a j) * R j) = 0 ↔
      ∀ k < 16, ∑ j ∈ range n, a j * ((R j) %ₘ Nz z).coeff k = 0 := by
  have e : ∀ k, ((∑ j ∈ range n, C (a j) * R j) %ₘ Nz z).coeff k =
      ∑ j ∈ range n, a j * ((R j) %ₘ Nz z).coeff k := fun k ↦ by
    rw [← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd (Nz_monic z)]
  constructor
  · intro h k _; rw [← e, h, coeff_zero]
  · intro h
    refine Polynomial.ext fun k ↦ ?_
    rw [coeff_zero]
    by_cases hk : k < 16
    · rw [e]; exact h k hk
    · refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (Nz_monic z)).trans_le ?_)
      rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
      exact_mod_cast not_lt.1 hk

/-- **The deployed defect** vanishes iff the sample rows and the fold rows (over `E2`) vanish. -/
theorem defect_zero_iff {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) (s : Fin (159 + 1) → E2)
    (v : List E2) (bo : OutD) (ha : admD bo) {φ : Vec B32 Row64} (hφ : φ ∈ VS d xB (rereadU b g) S) :
    defect (fun i ↦ ((CNPD.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ = 0 ↔
      (∀ l, ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) *
          Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j = 0) ∧
        ∀ k < 16, ∑ j ∈ range (S.card - d), algebraMap B32 E2 (φ.1.coeff j) * RfK b g bo S k j = 0 := by
  have e : defect (fun i ↦ ((CNPD.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ =
      (∑ i, φ.2 i • (CNPD.shortD b).psi (coinD b s) i - φ.1 • ansD b s v, ∑ i, φ.2 i • psD b bo i - φ.1 • vD bo) := by
    refine Prod.ext ?_ ?_ <;> simp [defect, Prod.fst_sum, Prod.snd_sum]
  rw [e, Prod.mk_eq_zero]
  refine and_congr ?_ ?_
  · rw [← (Module.AEval.of B32 (Fin 80 → E2) fun l ↦ (coinD b s l).1.1).symm.map_eq_zero_iff, funext_iff]
    refine forall_congr' fun l ↦ ?_
    rw [Pi.zero_apply, ← smp_formula b g hd (coinD b s) (fun t ↦ v.getD t 0) hφ l]
    rfl
  · rw [← _root_.map_eq_zero_iff (foldE (zeta' bo)) (foldE_injective bo ha), fold_formula b g hd bo ha hφ,
      mk_N_eq_zero_iff]
    rfl

/-- An `E2` element vanishes iff its `b`-coordinates do; coordinates of `B32`-combinations. -/
theorem sum_eq_zero_iff_coord {n : ℕ} (D : ℕ → B32) (R : ℕ → E2) :
    ∑ j ∈ range n, algebraMap B32 E2 (D j) * R j = 0 ↔ ∀ t, ∑ j ∈ range n, b.coord t (R j) * D j = 0 := by
  have e : ∀ t, b.coord t (∑ j ∈ range n, algebraMap B32 E2 (D j) * R j) =
      ∑ j ∈ range n, b.coord t (R j) * D j := fun t ↦ by
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h t; rw [← e, h, map_zero]
  · intro h
    refine b.ext_elem fun t ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    exact (e t).trans (h t)

/-- **The deployed matrix**: rows `4l + t` (`l < 80`) are coordinate `t` of the sample rows, rows
`320 + 4k + t` (`k < 16`) coordinate `t` of the fold rows; the others vanish. -/
noncomputable def Amat (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17)))
    (i j : ℕ) : B32 :=
  if h : i < 320 then b.coord ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S ⟨i / 4, by omega⟩ j)
  else if i < 384 then b.coord ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩ (RfK b g bo S ((i - 320) / 4) j)
  else 0

theorem Amat_smp (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17)))
    (l : Fin 80) (t : Fin 4) (j : ℕ) :
    Amat b g s v bo S (4 * l + t) j = b.coord t (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j) := by
  have h : 4 * (l : ℕ) + t < 320 := by omega
  have e1 : (⟨(4 * l + t) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = t :=
    Fin.ext (show (4 * (l : ℕ) + t) % 4 = t by omega)
  have e2 : (⟨(4 * l + t) / 4, by omega⟩ : Fin 80) = l := Fin.ext (show (4 * (l : ℕ) + t) / 4 = l by omega)
  simp only [Amat, dif_pos h, e1, e2]

theorem Amat_fold (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17)))
    (k : ℕ) (hk : k < 16) (t : Fin 4) (j : ℕ) :
    Amat b g s v bo S (320 + 4 * k + t) j = b.coord t (RfK b g bo S k j) := by
  have h : ¬ 320 + 4 * k + (t : ℕ) < 320 := by omega
  have h' : 320 + 4 * k + (t : ℕ) < 384 := by omega
  have e1 : (⟨(320 + 4 * k + t) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = t :=
    Fin.ext (show (320 + 4 * k + (t : ℕ)) % 4 = t by omega)
  have e2 : (320 + 4 * k + t - 320) / 4 = k := by omega
  simp only [Amat, dif_neg h, if_pos h', e1, e2]

theorem Amat_rows {d : ℕ} {S : Finset (Fin (2 ^ 17))} (hd : d ≤ S.card) (s : Fin (159 + 1) → E2)
    (v : List E2) (bo : OutD) (ha : admD bo) {nr : ℕ} (hnr : 384 ≤ nr) (φ : Vec B32 Row64)
    (hφ : φ ∈ VS d xB (rereadU b g) S) :
    (∀ i < nr, ∑ j ∈ range (S.card - d), Amat b g s v bo S i j * φ.1.coeff j = 0) ↔
      defect (fun i ↦ ((CNPD.shortD b).psi (coinD b s) i, psD b bo i)) (ansD b s v, vD bo) φ = 0 := by
  rw [defect_zero_iff b g hd s v bo ha hφ]
  simp only [sum_eq_zero_iff_coord b]
  constructor
  · intro h
    refine ⟨fun l t ↦ ?_, fun k hk t ↦ ?_⟩
    · have := h (4 * l + t) (by omega)
      simpa only [Amat_smp] using this
    · have := h (320 + 4 * k + (t : ℕ)) (by omega)
      simp only [Amat_fold b g s v bo S k hk] at this
      exact this
  · rintro ⟨h1, h2⟩ i hi
    by_cases c1 : i < 320
    · obtain ⟨l, t, rfl⟩ : ∃ (l : Fin 80) (t : Fin 4), i = 4 * (l : ℕ) + t :=
        ⟨⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩, by simp only []; omega⟩
      simp only [Amat_smp]
      exact h1 l t
    · by_cases c2 : i < 384
      · obtain ⟨k, t, rfl⟩ : ∃ (k : ℕ) (t : Fin 4), i = 320 + 4 * k + (t : ℕ) :=
          ⟨(i - 320) / 4, ⟨i % 4, by omega⟩, by simp only []; omega⟩
        have hk : k < 16 := by omega
        simp only [Amat_fold b g s v bo S k hk]
        exact h2 k hk t
      · simp [Amat, c1, c2]

/-! ## The deployed system -/

set_option maxRecDepth 20000 in
/-- **`span_E2 K = SysSet`** for the deployed `ker` (`|S| = Θ = 1024`, `dD = 256`, any `nr ≥ 384` rows). -/
theorem span_kerD (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2)
    (S : Finset (Fin (2 ^ 17))) (hS : S.card = 1024) (ha : admD bo) {nr : ℕ} (hnr : 384 ≤ nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)) : Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) g S nr 512
        (fun i j ↦ ((Amat b g s v bo S i j : B32) : E2)) := by
  have hd : CNPD.rowPQ2_17.d = 511 := rfl
  have e : S.card - CNPD.rowPQ2_17.d = 512 + 1 := by rw [hS, hd]
  refine span_liftV_NS b g _ _ CNPD.rowPQ2_17.d 512 nr S (by rw [hS, hd]) (Amat b g s v bo S) fun φ hφ ↦ ?_
  have := Amat_rows b g (show CNPD.rowPQ2_17.d ≤ S.card by rw [hS, hd]; norm_num) s v bo ha hnr φ hφ
  rw [e] at this
  exact this

/-- The matrix as `K = BF64` entries (`B32 ⊂ K`). -/
noncomputable def AmatK (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17)))
    (i j : ℕ) : K :=
  ((Amat b g s v bo S i j : B32) : E2).re

theorem algebraMap_AmatK (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17)))
    (i j : ℕ) : algebraMap K E2 (AmatK b g s v bo S i j) = ((Amat b g s v bo S i j : B32) : E2) :=
  (eq_algebraMap_of_im (im_of_mem_B32 (Amat b g s v bo S i j).2)).symm

/-- `span_kerD` with the `K` entries `In2PQ` lays out (`algebraMap BF64 E2 (A i j)`). -/
theorem span_kerD_K (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (γ : Fin (95 + 1) → E2)
    (S : Finset (Fin (2 ^ 17))) (hS : S.card = 1024) (ha : admD bo) {nr : ℕ} (hnr : 384 ≤ nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)) : Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 17 (by norm_num)) g S nr 512
        (fun i j ↦ algebraMap K E2 (AmatK b g s v bo S i j)) := by
  simp only [algebraMap_AmatK]
  exact span_kerD b g s v bo γ S hS ha hnr

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDNum =====
section

/-!
# CN-BLD item 4, numerics: the matrix in the closed forms the machine computes

* `Hs = S_l(p) = Σ_u α_l^{⟨u⟩} g_u(p)` and `Hf = Y(p) = Lr(p) = Σ_u eq(r_1..4; ⟨u⟩) g_u(p)` (basis-free);
* `L_p(ξ) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (ξ − x_q)` and `L_p(X) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (X − x_q)`;
* the fold column `Rf_j mod N = Σ_p x_p^j Y(p) (L_p mod N) − (X^j V) mod N`;
* `AmatK` entries are `point` of the raw halves (`codeHalf`) of the `E2` row values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable (g : Wd E2 (2 ^ 17) (0 + 4))

/-- `H_l(p) = S_l(p)` (basis-free). -/
theorem Hs_eq (b : Module.Basis (Fin 4) B32 E2) (o : (CNPD.shortD b).Coins) (l : Fin 80) (p : Fin (2 ^ 17)) :
    Hs b g o l p = SE (fun u ↦ g u p) (o l).2 := by
  unfold Hs SE
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have e : ∀ t : Fin 4, algebraMap B32 E2 (rereadU b g p (u, t)) * ((CNPD.shortD b).lam (u, t) * (o l).2 ^
      (CNPD.shortD b).a (u, t)) = (o l).2 ^ CNPD.laneN u * (b.repr (g u p) t • b t) := fun t ↦ by
    simp only [rereadU, rereadW, CNPD.shortD, Algebra.smul_def]; ring
  simp only [e, ← Finset.mul_sum, b.sum_repr]

/-- `Y(p) = Lr(p)` (basis-free). -/
theorem Hf_eq (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (p : Fin (2 ^ 17)) :
    Hf b g bo p = LrE b bo (fun u ↦ g u p) := by
  rfl
/-- The `E2` points of the columns. -/
noncomputable abbrev xE2 (p : Fin (2 ^ 17)) : E2 := algebraMap B32 E2 (xB p)

/-- `L_p(ξ) = Π_{q ∈ S∖p} (x_p − x_q)⁻¹ (ξ − x_q)`. -/
theorem aeval_basis (S : Finset (Fin (2 ^ 17))) (p : Fin (2 ^ 17)) (ξ : E2) :
    aeval ξ (Lagrange.basis S xB p) = ∏ q ∈ S.erase p, (xE2 p - xE2 q)⁻¹ * (ξ - xE2 q) := by
  rw [Lagrange.basis, map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor, map_mul, aeval_C, map_sub, aeval_X, aeval_C, map_inv₀, map_sub]

/-- `L_p(X)` over `E2`. -/
theorem map_basis (S : Finset (Fin (2 ^ 17))) (p : Fin (2 ^ 17)) :
    (Lagrange.basis S xB p).map (algebraMap B32 E2) =
      ∏ q ∈ S.erase p, C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q)) := by
  rw [Lagrange.basis, Polynomial.map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.map_mul, map_C, Polynomial.map_sub, map_X, map_C, map_inv₀, map_sub]

/-- **The sample rows in closed form**. -/
theorem Rs_eq (b : Module.Basis (Fin 4) B32 E2) (o : (CNPD.shortD b).Coins) (vv : Fin 80 → E2)
    (S : Finset (Fin (2 ^ 17))) (l : Fin 80) (j : ℕ) :
    Rs b g o vv S l j = ∑ p ∈ S, xE2 p ^ j * (∏ q ∈ S.erase p, (xE2 p - xE2 q)⁻¹ * ((o l).1.1 - xE2 q)) *
      SE (fun u ↦ g u p) (o l).2 - (o l).1.1 ^ j * vv l := by
  unfold Rs
  simp only [aeval_basis, Hs_eq]

/-- **The fold rows in closed form**: `Rf_j mod N = Σ_p x_p^j Y(p) (L_p mod N) − (X^j V) mod N`. -/
theorem Rf_mod_eq (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (S : Finset (Fin (2 ^ 17))) (j : ℕ) :
    Rf b g bo S j %ₘ Nz (zeta' bo) =
      ∑ p ∈ S, C (xE2 p ^ j * LrE b bo (fun u ↦ g u p)) *
          ((∏ q ∈ S.erase p, C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q))) %ₘ Nz (zeta' bo)) -
        (X ^ j * VpolB bo) %ₘ Nz (zeta' bo) := by
  unfold Rf
  rw [← modByMonicHom_apply, map_sub, map_sum]
  simp only [modByMonicHom_apply, map_basis, Hf_eq]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]

/-- **`AmatK` entries are expanded raw halves** of the `E2` row values. -/
theorem AmatK_eq (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD) (S : Finset (Fin (2 ^ 17))) (i j : ℕ) :
    AmatK bFmt g s v bo S i j =
      if h : i < 320 then Lvm6.Subfield32.point (codeHalf
          (Rs bFmt g (coinD bFmt s) (fun t ↦ v.getD t 0) S ⟨i / 4, by omega⟩ j) ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)
      else if i < 384 then Lvm6.Subfield32.point (codeHalf (RfK bFmt g bo S ((i - 320) / 4) j)
          ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)
      else 0 := by
  unfold AmatK Amat
  split_ifs
  · rw [bFmt_coord_code]; rfl
  · rw [bFmt_coord_code]; rfl
  · rfl

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDAlg =====
section

/-!
# CN-BLD item 4, the algorithm: the matrix from the columns `xs 0, …, xs 511`

Indexing `S = xs[0, 1024)` (`xs` injective on `[0, 1024)`), with `X_k = x_{xs k}`:
* `wA k = (Π_{k' ≠ k} (X_k − X_k'))⁻¹`;
* sample `l` (`ξ, α, v`): `cA k = wA k · Π_{k' ≠ k} (ξ − X_k') · S(g(xs k), α)`, `RsA j = Σ_k X_k^j cA k − ξ^j v`;
* fold: `LbA k = (wA k · Π_{k' ≠ k} (X − X_k')) mod N`, `RfA j = Σ_k X_k^j Y_k · LbA k − (X^j V) mod N`.
**`Rs_alg`, `Rf_alg`**: these are BLDDef's rows. **`mulXsub_mod`**: one step `t ↦ ((X − c)·t) mod N` on a residue
`t` (`deg t < 16`) is `X·t − c·t − t_15·N` (coefficient `i`: `t_{i−1} − c t_i − t_15 N_i`), the machine's step.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Lvm6.Whir.PQ.BLD

open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable (g : Wd E2 (2 ^ 17) (0 + 4)) (xs : ℕ → Fin (2 ^ 17))

/-- `X_k`. -/
noncomputable abbrev XA (k : ℕ) : E2 := xE2 (xs k)

/-- `wA k = (Π_{k' ≠ k} (X_k − X_k'))⁻¹`. -/
noncomputable def wA (k : ℕ) : E2 := (∏ k' ∈ (range 1024).erase k, (XA xs k - XA xs k'))⁻¹

/-- The sample coefficients `cA k`. -/
noncomputable def cA (ξ α : E2) (k : ℕ) : E2 :=
  wA xs k * (∏ k' ∈ (range 1024).erase k, (ξ - XA xs k')) * SE (fun u ↦ g u (xs k)) α

/-- The sample row values. -/
noncomputable def RsA (ξ α vl : E2) (j : ℕ) : E2 :=
  ∑ k ∈ range 1024, XA xs k ^ j * cA g xs ξ α k - ξ ^ j * vl

/-- The fold residues `LbA k`. -/
noncomputable def LbA (N : E2[X]) (k : ℕ) : E2[X] :=
  (C (wA xs k) * ∏ k' ∈ (range 1024).erase k, (X - C (XA xs k'))) %ₘ N

/-- The fold column residues. -/
noncomputable def RfA (b : Module.Basis (Fin 4) B32 E2) (bo : OutD) (j : ℕ) : E2[X] :=
  ∑ k ∈ range 1024, C (XA xs k ^ j * LrE b bo (fun u ↦ g u (xs k))) * LbA xs (Nz (zeta' bo)) k -
    (X ^ j * VpolB bo) %ₘ Nz (zeta' bo)

variable {xs}

theorem prod_erase_image (hinj : Set.InjOn xs ((range 1024 : Finset ℕ) : Set ℕ)) {k : ℕ} (hk : k < 1024)
    {β : Type} [CommMonoid β] (f : Fin (2 ^ 17) → β) :
    ∏ q ∈ ((range 1024).image xs).erase (xs k), f q = ∏ k' ∈ (range 1024).erase k, f (xs k') := by
  have e : ((range 1024).image xs).erase (xs k) = ((range 1024).erase k).image xs := by
    ext q
    simp only [mem_erase, mem_image, mem_range]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hne (h ▸ rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h ↦ hne (hinj (by simpa using ha) (by simpa using hk) h), a, ha, rfl⟩
  rw [e, prod_image]
  intro a ha c hc h
  exact hinj (by simpa using (mem_erase.1 ha).2) (by simpa using (mem_erase.1 hc).2) h

theorem Rs_alg (hinj : Set.InjOn xs ((range 1024 : Finset ℕ) : Set ℕ)) (b : Module.Basis (Fin 4) B32 E2)
    (o : (CNPD.shortD b).Coins) (vv : Fin 80 → E2) (l : Fin 80) (j : ℕ) :
    Rs b g o vv ((range 1024).image xs) l j = RsA g xs (o l).1.1 (o l).2 (vv l) j := by
  rw [Rs_eq, sum_image (fun a ha c hc e ↦ hinj ha hc e), RsA]
  refine congrArg₂ (fun a c : E2 ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk), cA, wA, prod_mul_distrib, prod_inv_distrib]
  ring

theorem Rf_alg (hinj : Set.InjOn xs ((range 1024 : Finset ℕ) : Set ℕ)) (b : Module.Basis (Fin 4) B32 E2)
    (bo : OutD) (j : ℕ) :
    Rf b g bo ((range 1024).image xs) j %ₘ Nz (zeta' bo) = RfA g xs b bo j := by
  rw [Rf_mod_eq, sum_image (fun a ha c hc e ↦ hinj ha hc e), RfA]
  refine congrArg₂ (fun a c : E2[X] ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk), LbA, wA, prod_mul_distrib, ← map_prod C, prod_inv_distrib]

/-- **One machine step on a residue**: for `deg t < 16`, `((X − c)·t) mod N = X·t − c·t − t_15·N`. -/
theorem mulXsub_mod (z c : E2) {t : E2[X]} (ht : t.natDegree < 16) :
    ((X - C c) * t) %ₘ Nz z = X * t - C c * t - C (t.coeff 15) * Nz z := by
  have hN := Nz_monic z
  have hd := natDegree_Nz z
  have e : (X - C c) * t = (X * t - C c * t - C (t.coeff 15) * Nz z) + C (t.coeff 15) * Nz z := by ring
  rw [e, add_modByMonic, (modByMonic_eq_zero_iff_dvd hN).2 (dvd_mul_left _ _), add_zero,
    (modByMonic_eq_self_iff hN).2]
  rw [degree_eq_natDegree hN.ne_zero, hd]
  refine (degree_le_iff_coeff_zero _ 15).2 (fun m hm ↦ ?_) |>.trans_lt (by exact_mod_cast (by norm_num : 15 < 16))
  have hm' : 16 ≤ m := by exact_mod_cast hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [coeff_sub, coeff_X_mul, coeff_C_mul]
  rw [coeff_eq_zero_of_natDegree_lt (show t.natDegree < m' + 1 by omega), mul_zero, sub_zero]
  rcases Nat.lt_or_ge 15 m' with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (Nz z).natDegree < m' + 1), mul_zero, sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : t.natDegree < m')]
  · obtain rfl : m' = 15 := by omega
    rw [show 15 + 1 = (Nz z).natDegree by rw [hd], hN.coeff_natDegree, mul_one, sub_self]

/-- Residues compose: `((X − c)·(t mod N)) mod N = ((X − c)·t) mod N`. -/
theorem mul_modByMonic_right (z : E2) (a t : E2[X]) : (a * (t %ₘ Nz z)) %ₘ Nz z = (a * t) %ₘ Nz z := by
  rw [modByMonic_congr (Nz_monic z)]
  rw [modByMonic_eq_sub_mul_div t (Nz z)]
  exact ⟨-(a * (t /ₘ Nz z)), by ring⟩

end Lvm6.Whir.PQ.BLD


end


end

section
-- Conv

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
def Checked (P : XIR) (C Z : ℕ) : Prop :=
  Lvm6.Subfield32.Static.wellFormed P = true ∧ Lvm6.Subfield32.Static.fixed P = true ∧
    Lvm6.FD.hasOutF P = false ∧ cost P 0 ≤ C ∧ sizeIR P ≤ Z

/-- Caps of `scan`: cost `19170000000000`, size `60000`. -/ def cScan : ℕ := 19170000000000
/-- . -/ def zScan : ℕ := 60000
/-- Caps of `wr`: cost `10^10`, size `6000`. -/ def cWr : ℕ := 17000000000
/-- . -/ def zWr : ℕ := 6000
/-- Caps of `mat`: cost `87000000000000`, size `110000`. -/ def cMat : ℕ := 87000000000000
/-- . -/ def zMat : ℕ := 110000

/-- **The builder**. -/
def bldOf (scan wr mat : XIR) : XIR := .seq scan (.seq wr mat)

theorem checked_seq {P Q : XIR} {C Z C' Z' : ℕ} (hP : Checked P C Z) (hQ : Checked Q C' Z') :
    Checked (.seq P Q) (C + C' + 1) (Z + Z' + 1) := by
  obtain ⟨w, f, o, c, z⟩ := hP
  obtain ⟨w', f', o', c', z'⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Lvm6.Subfield32.Static.wellFormed, w, w']
  · simp [Lvm6.Subfield32.Static.fixed, f, f']
  · simp [Lvm6.FD.hasOutF, o, o']
  · simp only [cost]; omega
  · simp only [sizeIR]; omega

theorem checked_bldOf {scan wr mat : XIR} (h2 : Checked scan cScan zScan) (h3 : Checked wr cWr zWr)
    (h4 : Checked mat cMat zMat) :
    Checked (bldOf scan wr mat) (cScan + (cWr + cMat + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_seq h2 (checked_seq h3 h4)

theorem rdE2_congr {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  unfold rdE2 rdK; rw [h0, h1]

def XsAt (M : Mem) (xs : ℕ → Fin (2 ^ 17)) : Prop :=
  (∀ k < 1024, (rd M (xsB + k)).toNat = xs k) ∧ ∀ k k', k < k' → k' < 1024 → xs k < xs k'
def WOut (M : Mem) (xs : ℕ → Fin (2 ^ 17)) : Prop :=
  ∀ k < 1024, algebraMap BF64 E2 (rdK M (mXK + k)) = XA xs k ∧ algebraMap BF64 E2 (rdK M (mW + k)) = wA xs k
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-- The registers `C` reads and keeps. -/
def CK (M : Mem) : Prop :=
  rd M cvZ = toWord 0 ∧ rd M cv32 = toWord 32 ∧ rd M cvM = toWord (2 ^ 32 - 1) ∧ rd M c257 = toWord 513 ∧
    rd M c514 = toWord 1026 ∧ rd M c771 = toWord 1539 ∧ rd M c2 = toWord 2

/-- One entry: `re` to rows `t = 0, 1`, `im` to rows `t = 2, 3`. -/
def cvBody : XIR :=
  .seq (ldDec cvS) (.seq (halfC cvZ cvZ) (.seq (halfC cv32 c257) (.seq (.blk [.op .add cvA cvS cOne])
    (.seq (ldDec cvA) (.seq (halfC cvZ c514) (.seq (halfC cv32 c771)
      (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne])))))))

theorem cvBody_wf : WF cvBody :=
  ⟨ldDec_wf _, halfC_wf _ _, halfC_wf _ _, by simp [WF, Prim.dst, cvA], ldDec_wf _, halfC_wf _ _,
    halfC_wf _ _, by simp [WF, Prim.dst, cvS, cvD]⟩

/-- The cells one entry writes. -/
def BW (d i : ℕ) : Prop :=
  i = cvW ∨ i = 7 ∨ i = 8 ∨ i = cvV ∨ i = cvA ∨ i = cTmp ∨ i = cvS ∨ i = cvD ∨ i = d ∨ i = d + 513 ∨
    i = d + 1026 ∨ i = d + 1539

/-- `codeHalf` of a stored value, with the branch on `t` still open (definitional, heads aligned). -/
theorem codeHalf_rd (M : Mem) (p : ℕ) (t : Fin 4) : codeHalf (rdE2 M p) t =
    (if (t : ℕ) < 2 then decode (rd M p).toNat else decode (rd M (p + 1)).toNat) / 2 ^ (32 * ((t : ℕ) % 2)) %
      2 ^ 32 := rfl

theorem one_toWord : (1 : Word) = toWord 1 := rfl

/-- `a := b + c`. -/
theorem add1_sem (I : Array Word) (s : St) {a b c : ℕ} (ha : 4 ≤ a) (har : a < regs) (hz : regs ≤ s.M.size) :
    rd (semXIR I (.blk [.op .add a b c]) s).M a = XOp.add.eval (rd s.M b) (rd s.M c) ∧
      Fr s.M (semXIR I (.blk [.op .add a b c]) s).M (fun i ↦ i = a) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [regs] at *; omega)
  · rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)

-- (tactic `frd` expanded in place at its uses)

theorem cvBody_sem (I : Array Word) (s : St) (hM : Inv s.M) (hK : CK s.M) {p d : ℕ}
    (hS : rd s.M cvS = toWord p) (hD : rd s.M cvD = toWord d) (hd : regs ≤ d) (hdp : d + 1539 < p)
    (hp : p + 2 < 2 ^ 40) (hds : d + 1539 < s.M.size) :
    (∀ t : Fin 4, rdK (semXIR I cvBody s).M (d + 513 * t) = point (codeHalf (rdE2 s.M p) t)) ∧
      rd (semXIR I cvBody s).M cvS = toWord (p + 2) ∧ rd (semXIR I cvBody s).M cvD = toWord (d + 1) ∧
      Fr s.M (semXIR I cvBody s).M (BW d) ∧ Inv (semXIR I cvBody s).M := by
  obtain ⟨kZ, k32, kM, k257, k514, k771, k2⟩ := hK
  have hz : regs ≤ s.M.size := hM.1
  have hd' : 256 ≤ d := hd
  have h1 : rd s.M cOne = toWord 1 := hM.2 0 (by decide)
  simp only [cvBody, semXIR_seq]
  -- 1: load and decode `re`
  obtain ⟨a1, f1, i1⟩ := ldDec_sem I s hM hS (by omega)
  have z1 : (semXIR I (ldDec cvS) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (ldDec cvS) s = s1 at a1 f1 i1 z1 ⊢
  -- 2: row `t = 0`
  obtain ⟨b2, f2, i2⟩ := halfC_sem I s1 i1 (kr := cvZ) (orr := cvZ) (k := 0) (d := d) (o := 0) (by decide)
    a1 (decode_lt' _) (by rw [f1 _ (by decide), kZ]) (by norm_num) (by rw [f1 _ (by decide), kM])
    (by rw [f1 _ (by decide), hD]) (by rw [f1 _ (by decide), kZ]) (by omega) (by omega) (by omega)
  have z2 : (semXIR I (halfC cvZ cvZ) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (halfC cvZ cvZ) s1 = s2 at b2 f2 i2 z2 ⊢
  have f2' : Fr s1.M s2.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 0) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f2 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e2 := f1.trans f2'
  -- 3: row `t = 1`
  obtain ⟨b3, f3, i3⟩ := halfC_sem I s2 i2 (kr := cv32) (orr := c257) (k := 32) (d := d) (o := 513)
    (by decide) (by rw [f2' _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]; exact a1) (decode_lt' _) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k32]) (by norm_num)
    (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM]) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e2 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k257]) (by omega)
    (by omega) (by omega)
  have z3 : (semXIR I (halfC cv32 c257) s2).M.size = s.M.size := (size_sem ..).trans z2
  generalize semXIR I (halfC cv32 c257) s2 = s3 at b3 f3 i3 z3 ⊢
  have f3' : Fr s2.M s3.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 513) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f3 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e3 := e2.trans f3'
  -- 4: `cvA := cvS + 1`
  obtain ⟨b4, f4⟩ := add1_sem I s3 (a := cvA) (b := cvS) (c := cOne) (by decide) (by decide) (z3 ▸ hz)
  rw [e3 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), e3 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hS, h1, add_toWord] at b4
  have i4 : Inv (semXIR I (.blk [.op .add cvA cvS cOne]) s3).M := inv_sem I (by simp [WF, Prim.dst, cvA]) i3
  have z4 : (semXIR I (.blk [.op .add cvA cvS cOne]) s3).M.size = s.M.size := (size_sem ..).trans z3
  generalize semXIR I (.blk [.op .add cvA cvS cOne]) s3 = s4 at b4 f4 i4 z4 ⊢
  have e4 := e3.trans f4
  -- 5: load and decode `im`
  obtain ⟨a5, f5, i5⟩ := ldDec_sem I s4 i4 b4 (by omega)
  rw [e4 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))] at a5
  have z5 : (semXIR I (ldDec cvA) s4).M.size = s.M.size := (size_sem ..).trans z4
  generalize semXIR I (ldDec cvA) s4 = s5 at a5 f5 i5 z5 ⊢
  have e5 := e4.trans f5
  -- 6: row `t = 2`
  obtain ⟨b6, f6, i6⟩ := halfC_sem I s5 i5 (kr := cvZ) (orr := c514) (k := 0) (d := d) (o := 1026) (by decide)
    a5 (decode_lt' _) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kZ]) (by norm_num) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM])
    (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e5 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k514]) (by omega) (by omega) (by omega)
  have z6 : (semXIR I (halfC cvZ c514) s5).M.size = s.M.size := (size_sem ..).trans z5
  generalize semXIR I (halfC cvZ c514) s5 = s6 at b6 f6 i6 z6 ⊢
  have f6' : Fr s5.M s6.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 1026) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f6 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e6 := e5.trans f6'
  -- 7: row `t = 3`
  obtain ⟨b7, f7, i7⟩ := halfC_sem I s6 i6 (kr := cv32) (orr := c771) (k := 32) (d := d) (o := 1539)
    (by decide) (by rw [f6' _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]; exact a5) (decode_lt' _) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k32]) (by norm_num)
    (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), kM]) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]) (by rw [e6 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k771]) (by omega)
    (by omega) (by omega)
  have z7 : (semXIR I (halfC cv32 c771) s6).M.size = s.M.size := (size_sem ..).trans z6
  generalize semXIR I (halfC cv32 c771) s6 = s7 at b7 f7 i7 z7 ⊢
  have f7' : Fr s6.M s7.M (fun i ↦ i = cvV ∨ i = cvA ∨ i = 7 ∨ i = 8 ∨ i = cTmp ∨ i = d + 1539) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f7 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e7 := e6.trans f7'
  -- 8: the pointers
  have z7' : regs ≤ s7.M.size := z7 ▸ hz
  have hS7 : rd s7.M cvS = toWord p := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hS]
  have hD7 : rd s7.M cvD = toWord d := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), hD]
  have h27 : rd s7.M c2 = toWord 2 := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), k2]
  have h17 : rd s7.M cOne = toWord 1 := by rw [e7 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega)), h1]
  have i8 : Inv (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M :=
    inv_sem I (by simp [WF, Prim.dst, cvS, cvD]) i7
  have f8 : Fr s7.M (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M
      (fun i ↦ i = cvS ∨ i = cvD) := fun i hi ↦ by
    simp only [not_or] at hi
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm hi.2), rd_set_ne (Ne.symm hi.1)]
  have b8S : rd (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M cvS = toWord (p + 2) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by exact lt_of_lt_of_le (by decide : cvS < regs) i7.1),
      hS7, h27, add_toWord]
  have b8D : rd (semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7).M cvD = toWord (d + 1) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by rw [Array.size_setIfInBounds]; exact lt_of_lt_of_le (by decide : cvD < regs) i7.1), rd_set_ne (by decide),
      rd_set_ne (by decide), hD7, h17, add_toWord]
  generalize semXIR I (.blk [.op .add cvS cvS c2, .op .add cvD cvD cOne]) s7 = s8 at i8 f8 b8S b8D ⊢
  have e8 := e7.trans f8
  refine ⟨fun t ↦ ?_, b8S, b8D, e8.mono (fun i hi ↦ by clear * - hi; simp only [BW, Nat.add_zero]; rcases hi with h | h <;> tauto), i8⟩
  have r0 : rdK s8.M (d + 0) = rdK s2.M (d + 0) := by unfold rdK; rw [(f3'.trans f4 |>.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r1 : rdK s8.M (d + 513) = rdK s3.M (d + 513) := by unfold rdK; rw [(f4.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r2 : rdK s8.M (d + 1026) = rdK s6.M (d + 1026) := by unfold rdK; rw [(f7'.trans f8) _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  have r3 : rdK s8.M (d + 1539) = rdK s7.M (d + 1539) := by unfold rdK; rw [f8 _ (by first | decide | (clear * - hd' hdp; simp +decide only [not_or, true_and, and_true, and_self, cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne] <;> omega))]
  rw [codeHalf_rd]
  rcases t with ⟨t, ht⟩
  interval_cases t
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r0.trans b2
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r1.trans b3
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r2.trans b6
  · simp only [Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, ↓reduceIte]; exact r3.trans b7

end Lvm6.Whir.PQ.BLD

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module BLDConvL =====
section

/-! # CN-BLD item 4, phase C: the loops over the staging -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

/-! ## The loops -/

attribute [local irreducible] entryK storeM in
/-- **A `loopK` by an invariant on the memory** that ignores the counter and `cTmp` (as cnint's `loopK_inv`). -/
theorem loopK_invB (I : Array Word) {c n K : ℕ} (b : XIR) (hb : WF b) (P : ℕ → Mem → Prop)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (hP : ∀ j M M', (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → P j M →
      P j M')
    (h0 : P 0 s.M)
    (hstep : ∀ j (s' : St), j < K → Inv s'.M → P j s'.M → P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M := by
  have := loopK_run I b (fun j (s' : St) => Inv s'.M ∧ P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc, hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s' : St) hj ⟨h1, h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by omega),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2, this.1⟩

/-- `layD.mA`. -/ def mA0 : ℕ := 1700000000

theorem mA0_eq : Lvm6.Whir.PQ.Int.layD.mA = mA0 := rfl

/-- One row: `513` entries, then the pointer to the next row block. -/
def cvRow : XIR :=
  .seq (.blk [.const cvN2 (toWord 513)]) (.seq (.loopK cvC2 cvN2 (toWord 513) cvBody)
    (.blk [.op .add cvD cvD c771]))

/-- C's constants and pointers. -/
def cvInit : List Prim :=
  [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0),
      .const cv32 (toWord 32), .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513),
      .const c514 (toWord 1026), .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)]

/-- **Phase C**: the `96 × 513` staging values to the rows `0..527` of the matrix. -/
def convC : XIR := .seq (.blk cvInit) (.loopK cvC1 cvN1 (toWord 96) cvRow)

/-- The loop state: constants, pointers at entry `(r, j)`, size, cells below `hi` of the window may change, the
entries before `(r, j)` written. -/
def QC (M0 : Mem) (r j hi : ℕ) (M : Mem) : Prop :=
  CK M ∧ rd M cvS = toWord (mStage + 1026 * r + 2 * j) ∧ rd M cvD = toWord (mA0 + 2052 * r + j) ∧
    2 ^ 31 ≤ M.size ∧ (∀ x, regs ≤ x → ¬ (mA0 ≤ x ∧ x < hi) → rd M x = rd M0 x) ∧
    ∀ r' j' (t : Fin 4), (r' < r ∨ (r' = r ∧ j' < j)) → j' < 513 →
      rdK M (mA0 + 2052 * r' + j' + 513 * t) = point (codeHalf (rdE2 M0 (mStage + 2 * (513 * r' + j'))) t)

theorem QC_congr {M0 M M' : Mem} {r j hi : ℕ} (h : ∀ i, (regs ≤ i ∨ i = cvZ ∨ i = cv32 ∨ i = cvM ∨ i = c257 ∨
    i = c514 ∨ i = c771 ∨ i = c2 ∨ i = cvS ∨ i = cvD) → rd M' i = rd M i) (hs : M'.size = M.size)
    (hQ : QC M0 r j hi M) : QC M0 r j hi M' := by
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, hS, hD, hz, hf, hd⟩ := hQ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hs ▸ hz, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [h _ (Or.inr (Or.inl rfl))]; exact k1
  · rw [h _ (Or.inr (Or.inr (Or.inl rfl)))]; exact k2
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact k3
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact k4
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact k5
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact k6
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))]; exact k7
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]; exact hS
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))]; exact hD
  · rw [h x (Or.inl hx), hf x hx hn]
  · have hr : regs ≤ mA0 + 2052 * r' + j' + 513 * ↑t := by
      have : regs ≤ mA0 := by decide
      omega
    unfold rdK; rw [h _ (Or.inl hr)]; exact hd r' j' t h1 h2

-- (tactic `frd2` expanded in place at its uses)

theorem QC_mono {M0 M : Mem} {r j hi hi' : ℕ} (h : hi ≤ hi') (hQ : QC M0 r j hi M) : QC M0 r j hi' M :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, fun x hx hn ↦ hQ.2.2.2.2.1 x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩),
    hQ.2.2.2.2.2⟩

theorem cvBody_step (I : Array Word) (M0 : Mem) {r j : ℕ} (hr : r < 96) (hj : j < 513) (s : St)
    (hM : Inv s.M) (hQ : QC M0 r j (mA0 + 2052 * r + 1539 + j) s.M) :
    QC M0 r (j + 1) (mA0 + 2052 * r + 1539 + (j + 1)) (semXIR I cvBody s).M := by
  obtain ⟨hK, hS, hD, hz, hf, hd⟩ := hQ
  have hz' : 2147483648 ≤ s.M.size := hz
  have e1 : mStage = 1910004096 := rfl
  have e2 : mA0 = 1700000000 := rfl
  have e3 : regs = 256 := rfl
  obtain ⟨b1, b2, b3, b4, -⟩ := cvBody_sem I s hM hK (p := mStage + 1026 * r + 2 * j) (d := mA0 + 2052 * r + j)
    hS hD (by omega) (by omega) (by rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega) (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k1
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k2
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k3
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k4
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k5
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k6
  · rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]; exact k7
  · rw [b2]; congr 1
  · rw [b3]; rfl
  · rw [size_sem]; exact hz
  · have hx' : 256 ≤ x := hx
    rw [b4 x (by simp only [mA0] at hn; ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega))), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · have ht := t.isLt
    rcases (show (r' < r ∨ (r' = r ∧ j' < j)) ∨ (r' = r ∧ j' = j) by omega) with h | ⟨rfl, rfl⟩
    · unfold rdK
      rw [b4 _ (by ((simp only [cvW, cvV, cvA, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cTmp, cOne, regs, BW, mA0, not_or] at ⊢; omega)))]
      exact hd r' j' t h h2
    · rw [b1 t, show mStage + 1026 * r' + 2 * j' = mStage + 2 * (513 * r' + j') by ring,
        rdE2_congr (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))]

theorem cvRow_wf : WF cvRow := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem convC_wf : WF convC := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem cvRow_step (I : Array Word) (M0 : Mem) {r : ℕ} (hr : r < 96) (s : St) (hM : Inv s.M)
    (hQ : QC M0 r 0 (mA0 + 2052 * r) s.M) :
    QC M0 (r + 1) 0 (mA0 + 2052 * (r + 1)) (semXIR I cvRow s).M := by
  have e3 : regs = 256 := rfl
  have hwf := cvRow_wf
  rw [cvRow, semXIR_seq, semXIR_seq]
  have hz : regs ≤ s.M.size := hM.1
  have i1 : Inv (semXIR I (.blk [.const cvN2 (toWord 513)]) s).M := inv_sem I hwf.1 hM
  have n1 : rd (semXIR I (.blk [.const cvN2 (toWord 513)]) s).M cvN2 = toWord 513 := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [cvN2]; omega)
  have q1 : QC M0 r 0 (mA0 + 2052 * r + 1539 + 0) (semXIR I (.blk [.const cvN2 (toWord 513)]) s).M := by
    refine QC_mono (by omega) (QC_congr (fun i hi ↦ ?_) (by rw [semBlk]; simp [runPrims, Prim.run]) hQ)
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    refine rd_set_ne ?_
    simp only [cvN2, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega
  generalize semXIR I (.blk [.const cvN2 (toWord 513)]) s = s1 at i1 n1 q1 ⊢
  obtain ⟨q2, i2⟩ := loopK_invB I cvBody cvBody_wf (fun j M ↦ QC M0 r j (mA0 + 2052 * r + 1539 + j) M) s1 i1
    (c := cvC2) (n := cvN2) (K := 513) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC2, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega)
      (by simp only [cTmp, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD] at hi ⊢; omega)) hs hQ)
    q1 (fun j s' hj hM' hQ ↦ cvBody_step I M0 hr hj s' hM' hQ)
  generalize semXIR I (.loopK cvC2 cvN2 (toWord 513) cvBody) s1 = s2 at q2 i2 ⊢
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, hS, hD, hz2, hf, hd⟩ := q2
  have hz2' : 256 ≤ s2.M.size := le_trans (by norm_num) hz2
  have fr : ∀ i, i ≠ cvD → rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M i = rd s2.M i := fun i hi ↦ by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hi)
  have dD : rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M cvD = toWord (mA0 + 2052 * (r + 1) + 0) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [cvD]; omega), hD, k6, add_toWord]; congr 1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, dD, ?_, fun x hx hn ↦ ?_, fun r' j' t h1 h2 ↦ ?_⟩
  · rw [fr _ (by decide)]; exact k1
  · rw [fr _ (by decide)]; exact k2
  · rw [fr _ (by decide)]; exact k3
  · rw [fr _ (by decide)]; exact k4
  · rw [fr _ (by decide)]; exact k5
  · rw [fr _ (by decide)]; exact k6
  · rw [fr _ (by decide)]; exact k7
  · rw [fr _ (by decide), hS]; congr 1
  · rw [size_sem]; exact hz2
  · rw [fr x (by simp only [cvD] at *; omega), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · have ht := t.isLt
    have e2 : mA0 = 1700000000 := rfl
    unfold rdK; rw [fr _ (by simp only [cvD]; omega)]
    exact hd r' j' t (by omega) h2

-- (tactic `dsc` expanded in place at its uses)

end Lvm6.Whir.PQ.BLD

end

-- ===== module BLDConvM =====
section

/-! # CN-BLD item 4, phase C: the whole pass -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

theorem rd_runPrims_last (pre post : List Prim) {i : ℕ} {w : Word} (hpost : ∀ p ∈ post, p.dst ≠ i) (M : Mem)
    (hi : i < M.size) : rd (runPrims (pre ++ Prim.const i w :: post) M) i = w := by
  rw [runPrims_append, runPrims_cons, rd_runPrims_of_not_writes hpost, Prim.run,
    rd_set_self (by rw [size_runPrims]; exact hi)]

theorem cvInit_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 31 ≤ s.M.size) :
    QC s.M 0 0 (mA0 + 2052 * 0) (semXIR I (.blk cvInit) s).M ∧
      rd (semXIR I (.blk cvInit) s).M cvN1 = toWord 96 := by
  have hz' : 256 ≤ s.M.size := hM.1
  rw [semBlk]; dsimp only
  have hf : ∀ x, regs ≤ x → rd (runPrims cvInit s.M) x = rd s.M x := fun x hx ↦
    rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [cvInit, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [regs] at hx
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prim.dst, cvS, cvD, cvZ, cv32, cvM, c257, c514, c771, c2, cvN1] <;> omega) _
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun x hx _ ↦ hf x hx, fun r' j' t h1 _ ↦ by omega⟩, ?_⟩
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0)] ++ .const cvZ (toWord 0) :: [.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvZ]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0)] ++ .const cv32 (toWord 32) :: [
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cv32]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32)] ++ .const cvM (toWord (2 ^ 32 - 1)) :: [
      .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvM]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1))] ++ .const c257 (toWord 513) :: [.const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c257]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513)] ++ .const c514 (toWord 1026) :: [
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c514]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026)] ++ .const c771 (toWord 1539) :: [
      .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c771]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539)] ++ .const c2 (toWord 2) :: [.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c2]; omega)
  · rw [show cvInit = [] ++ .const cvS (toWord mStage) :: [.const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvS]; omega)
  · rw [show cvInit = [.const cvS (toWord mStage)] ++ .const cvD (toWord mA0) :: [.const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2), .const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvD]; omega)
  · rw [size_runPrims]; exact hz
  · rw [show cvInit = [.const cvS (toWord mStage), .const cvD (toWord mA0), .const cvZ (toWord 0), .const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)), .const c257 (toWord 513), .const c514 (toWord 1026),
      .const c771 (toWord 1539), .const c2 (toWord 2)] ++ .const cvN1 (toWord 96) :: [] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvN1]; omega)

theorem convC_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I convC s).M ∧
      (∀ x, regs ≤ x → ¬ (mA0 ≤ x ∧ x < mA0 + 2052 * 96) → rd (semXIR I convC s).M x = rd s.M x) ∧
      ∀ r < 96, ∀ j < 513, ∀ t : Fin 4, rdK (semXIR I convC s).M (mA0 + 2052 * r + j + 513 * t) =
        point (codeHalf (rdE2 s.M (mStage + 2 * (513 * r + j))) t) := by
  have hwf := convC_wf
  rw [convC, semXIR_seq]
  have i1 := inv_sem I hwf.1 hM
  obtain ⟨q1, n1⟩ := cvInit_sem I s hM hz
  generalize semXIR I (.blk cvInit) s = s1 at i1 q1 n1 ⊢
  obtain ⟨q2, i2⟩ := loopK_invB I cvRow cvRow_wf (fun r M ↦ QC s.M r 0 (mA0 + 2052 * r) M) s1 i1
    (c := cvC1) (n := cvN1) (K := 96) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC1, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD, regs] at hi ⊢; omega)
      (by simp only [cTmp, cvZ, cv32, cvM, c257, c514, c771, c2, cvS, cvD, regs] at hi ⊢; omega)) hs hQ)
    q1 (fun r s' hr hM' hQ ↦ cvRow_step I s.M hr s' hM' hQ)
  refine ⟨i2, fun x hx hn ↦ q2.2.2.2.2.1 x hx hn, fun r hr j hj t ↦ q2.2.2.2.2.2 r j t (Or.inl hr) hj⟩

end Lvm6.Whir.PQ.BLD


end

-- ===== module BLDZero (exact nr = 384 = 4 * 96: zero padding rows!) =====
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X

def zS : ℕ := mA0 + 2052 * 96
def zCnt : ℕ := 0
def zeroZ : XIR := .blk []

theorem zeroZ_checked : Checked zeroZ 10000000 100 := by
  unfold Checked; decide +kernel

theorem zeroZ_wf : WF zeroZ := (Lvm6.Subfield32.Static.wellFormed_iff _).1 zeroZ_checked.1
theorem zeroZ_hasOutF : Lvm6.FD.hasOutF zeroZ = false := zeroZ_checked.2.2.1

theorem zeroZ_sem (I : Array Word) (s : St) (hM : Inv s.M) (_hz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I zeroZ s).M ∧
      (∀ x, regs ≤ x → ¬ (zS ≤ x ∧ x < zS + zCnt) → rd (semXIR I zeroZ s).M x = rd s.M x) ∧
      ∀ x, zS ≤ x → x < zS + zCnt → rd (semXIR I zeroZ s).M x = toWord 0 := by
  rw [zeroZ, sem_blk]
  exact ⟨hM, fun _ _ _ ↦ rfl, fun _ _ h2 ↦ by unfold zCnt at h2; omega⟩

end Lvm6.Whir.PQ.BLD
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module BLDW =====
section

/-!
# CN-BLD item 4, phase W: the points `X_k` and the weights `w_k`

* `W1`: `X_k = point (xs k)` at `mXK + k` (load the column, encode, store);
* `W2`: `w_k = (∏_{k' ≠ k} (X_k + X_k'))⁻¹` at `mW + k` (`1024 × 511` `K` products, `1024` inversions; in
  characteristic `2`, `X_k + X_k' = X_k − X_k'`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)

/-- . -/ def wP : ℕ := 128
/-- . -/ def wQr : ℕ := 129
/-- . -/ def wC1 : ℕ := 130
/-- . -/ def wN1 : ℕ := 131
/-- . -/ def wC2 : ℕ := 132
/-- . -/ def wN2 : ℕ := 133
/-- . -/ def wAc : ℕ := 134
/-- . -/ def wXr : ℕ := 135
/-- . -/ def wY : ℕ := 136
/-- . -/ def wTr : ℕ := 137
/-- . -/ def wF : ℕ := 138
/-- . -/ def wKr : ℕ := 139
/-- . -/ def wJr : ℕ := 140
/-- . -/ def wR : ℕ := 141
/-- . -/ def wS : ℕ := 142
/-- . -/ def wI : ℕ := 143
/-- . -/ def wC3 : ℕ := 144
/-- . -/ def wN3 : ℕ := 145

/-! ## W1: the points -/

/-- One column: `cvV := M[wP]; encode; M[wQr] := cvV`. -/
def w1Body : XIR :=
  .seq (.load cvV wP) (.seq (.seq (encW cvV) (.store wQr cvV)) (.blk [.op .add wP wP cOne, .op .add wQr wQr cOne]))

/-- **W1**. -/
def phW1 : XIR :=
  .seq (.blk [.const wP (toWord xsB), .const wQr (toWord mXK), .const wN1 (toWord 1024)])
    (.loopK wC1 wN1 (toWord 1024) w1Body)

theorem w1Body_wf : WF w1Body := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem phW1_wf : WF phW1 := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

theorem toWord_toNat (w : Word) : toWord w.toNat = w := by
  simp only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- W1's loop state after `k` columns. -/
def QW1 (M0 : Mem) (k : ℕ) (M : Mem) : Prop :=
  rd M wP = toWord (xsB + k) ∧ rd M wQr = toWord (mXK + k) ∧ 2 ^ 31 ≤ M.size ∧
    (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + k) → rd M x = rd M0 x) ∧
    ∀ k' < k, rdK M (mXK + k') = point (rd M0 (xsB + k')).toNat

theorem w1Body_step (I : Array Word) (M0 : Mem) {k : ℕ} (hk : k < 1024) (s : St) (hM : Inv s.M)
    (hQ : QW1 M0 k s.M) : QW1 M0 (k + 1) (semXIR I w1Body s).M := by
  obtain ⟨hP, hQ', hz, hf, hd⟩ := hQ
  have e1 : xsB = 1900000000 := rfl
  have e2 : mXK = 1910000000 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 2147483648 ≤ s.M.size := hz
  rw [w1Body, semXIR_seq, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := cvV) (by decide) (by decide) hP (by omega)
  have z1 : (semXIR I (.load cvV wP) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load cvV wP) s = s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (by omega) (by omega)] at l1
  obtain ⟨e1', e2', e3', e4'⟩ := encStore_sem I s1 l3 (p := wQr) (x := mXK + k) (h := (rd M0 (xsB + k)).toNat)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [l1, toWord_toNat]) (BitVec.isLt _)
    (by rw [l2 _ (by decide), hQ']) (by omega) (by omega) (by omega)
  have z2 : (semXIR I (.seq (encW cvV) (.store wQr cvV)) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (.seq (encW cvV) (.store wQr cvV)) s1 = s2 at e1' e2' e3' e4' z2 ⊢
  have hz2 : 256 ≤ s2.M.size := e4'.1
  have h1 : rd s2.M cOne = toWord 1 := e4'.2 0 (by decide)
  have fr : ∀ i, i ≠ wP → i ≠ wQr → rd (semXIR I (.blk [.op .add wP wP cOne, .op .add wQr wQr cOne]) s2).M i =
      rd s2.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  have rP : rd s2.M wP = toWord (xsB + k) := by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide), l2 _ (by decide), hP]
  have rQ : rd s2.M wQr = toWord (mXK + k) := by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide), l2 _ (by decide), hQ']
  refine ⟨?_, ?_, ?_, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wP]; omega), rP, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), rQ, h1, add_toWord]; rfl
  · rw [size_sem, z2]; exact hz
  · rw [fr x (by simp only [wP]; omega) (by simp only [wQr]; omega), e2' x (by omega) hx,
      l2 x (by simp only [cvV]; omega), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wP]; omega) (by simp only [wQr]; omega)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [e2' _ (by omega) (by omega), l2 _ (by simp only [cvV]; omega)]
      exact hd k' h
    · obtain rfl : k' = k := by omega
      exact e1'

theorem phW1_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I phW1 s).M ∧ 2 ^ 31 ≤ (semXIR I phW1 s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + 1024) → rd (semXIR I phW1 s).M x = rd s.M x) ∧
      ∀ k < 1024, rdK (semXIR I phW1 s).M (mXK + k) = point (rd s.M (xsB + k)).toNat := by
  have hwf := phW1_wf
  rw [phW1, semXIR_seq]
  have hz' : 256 ≤ s.M.size := hM.1
  have i1 := inv_sem I hwf.1 hM
  have hR : ∀ i, regs ≤ i → rd (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1024)]) s).M i = rd s.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN1]; omega), rd_set_ne (by simp only [wQr]; omega),
      rd_set_ne (by simp only [wP]; omega)]
  have q1 : QW1 s.M 0 (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1024)]) s).M := by
    refine ⟨?_, ?_, ?_, fun x hx _ ↦ hR x hx, fun k' hk ↦ by omega⟩
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wP]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega)]; rfl
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1 : rd (semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK),
      .const wN1 (toWord 1024)]) s).M wN1 = toWord 1024 := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN1]; omega)]
  generalize semXIR I (.blk [.const wP (toWord xsB), .const wQr (toWord mXK), .const wN1 (toWord 1024)]) s = s1
    at i1 q1 n1 ⊢
  have hP : ∀ j M M', (∀ i, i ≠ wC1 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QW1 s.M j M →
      QW1 s.M j M' := by
    intro j M M' h hs ⟨a, b, c, d, e⟩
    have hr : ∀ x, regs ≤ x → rd M' x = rd M x := fun x hx ↦
      h x (by simp only [wC1, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)
    refine ⟨?_, ?_, hs ▸ c, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [hr x hx]; exact d x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact e k' hk'
  obtain ⟨q2, i2⟩ := loopK_invB I w1Body w1Body_wf (fun j M ↦ QW1 s.M j M) s1 i1 (c := wC1) (n := wN1) (K := 1024)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w1Body_step I s.M hj s' hM' hQ)
  exact ⟨i2, q2.2.2.1, q2.2.2.2.1, q2.2.2.2.2⟩

/-! ## W2: the weights -/

/-- One factor `k'`: `wTr := X_k + X_k'`, multiplied in unless `k' = k`. -/
def w2In : XIR :=
  .seq (.load wY wR) (.seq (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr])
    (.seq (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) (.blk [.op .add wR wR cOne, .op .add wJr wJr cOne])))

/-- One weight `k`. -/
def w2Out : XIR :=
  .seq (.blk [.const wAc (toWord 1), .const wR (toWord mXK), .const wJr (toWord 0), .const wN2 (toWord 1024)])
    (.seq (.load wXr wQr) (.seq (.loopK wC2 wN2 (toWord 1024) w2In) (.seq (.blk (invKC wI wAc))
      (.seq (.store wS wI) (.blk [.op .add wS wS cOne, .op .add wQr wQr cOne, .op .add wKr wKr cOne])))))

/-- **W2**. -/
def phW2 : XIR :=
  .seq (.blk [.const wQr (toWord mXK), .const wS (toWord mW), .const wKr (toWord 0), .const wN3 (toWord 1024)])
    (.loopK wC3 wN3 (toWord 1024) w2Out)

theorem w2In_wf : WF w2In := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem w2Out_wf : WF w2Out := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem phW2_wf : WF phW2 := (Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)

/-- The product of the first `j` factors. -/
noncomputable def prW (M1 : Mem) (k j : ℕ) : BF64 :=
  ∏ k' ∈ (range j).filter (· ≠ k), (rdK M1 (mXK + k) + rdK M1 (mXK + k'))

/-- The inner loop state: registers `wQr wS wKr wXr` and the heap as at `M1`, the product so far. -/
def QI (M1 : Mem) (k j : ℕ) (M : Mem) : Prop :=
  (∀ i, (regs ≤ i ∨ i = wQr ∨ i = wS ∨ i = wKr ∨ i = wXr) → rd M i = rd M1 i) ∧
    rd M wR = toWord (mXK + j) ∧ rd M wJr = toWord j ∧ 2 ^ 31 ≤ M.size ∧ rdK M wAc = prW M1 k j

theorem toWord_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : toWord a = toWord b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_toWord ha, toNat_toWord hb] at this

theorem w2In_step (I : Array Word) (M1 : Mem) {k j : ℕ} (hk : k < 1024) (hj : j < 1024)
    (hX : rd M1 wXr = rd M1 (mXK + k)) (hK : rd M1 wKr = toWord k) (s : St) (hM : Inv s.M)
    (hQ : QI M1 k j s.M) : QI M1 k (j + 1) (semXIR I w2In s).M := by
  obtain ⟨hf, hR, hJ, hz, hA⟩ := hQ
  have e2 : mXK = 1910000000 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 2147483648 ≤ s.M.size := hz
  rw [w2In, semXIR_seq, semXIR_seq, semXIR_seq]
  obtain ⟨l1, l2, l3⟩ := load_sem I s hM (d := wY) (by decide) (by decide) hR (by omega)
  have z1 : (semXIR I (.load wY wR) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wY wR) s = s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (Or.inl (by omega))] at l1
  -- the block
  have i2 : Inv (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M := inv_sem I w2In_wf.2.1 l3
  have z2 : (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M.size = s.M.size := (size_sem ..).trans z1
  have hz1 : 256 ≤ s1.M.size := l3.1
  have bT : rdK (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M wTr =
      rdK M1 (mXK + k) + rdK M1 (mXK + j) := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    unfold rdK
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wTr]; omega), l1, l2 _ (by decide),
      hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hX]
    exact wK_xor _ _
  have bF : rd (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M wF =
      if k = j then 1 else 0 := by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wF]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), l2 _ (by decide), l2 _ (by decide), hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hK, hJ]
    simp only [XOp.eval]
    by_cases h : k = j
    · simp [h]
    · rw [if_neg (fun e ↦ h (toWord_inj (by omega) (by omega) e)), if_neg h]
  have fB : ∀ i, i ≠ wTr → i ≠ wF → rd (semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1).M i =
      rd s1.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  generalize semXIR I (.blk [.op .xor wTr wXr wY, .op .eq wF wKr wJr]) s1 = s2 at i2 z2 bT bF fB ⊢
  -- the product
  have hz2 : 256 ≤ s2.M.size := i2.1
  have iteE : semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2 =
      if k = j then s2 else ⟨runPrims (mulKC wAc wAc wTr) s2.M, s2.o⟩ := by
    show (if rd s2.M wF = 0 then semXIR I (.blk (mulKC wAc wAc wTr)) s2 else semXIR I (.blk []) s2) = _
    rw [bF]
    by_cases h : k = j
    · rw [if_pos h, if_neg (by decide), if_pos h, semBlk]; rfl
    · rw [if_neg h, if_pos rfl, if_neg h, semBlk]
  have i3 : Inv (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M := inv_sem I w2In_wf.2.2.1 i2
  have z3 : (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M.size = s.M.size :=
    (size_sem ..).trans z2
  have f3 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ wAc → rd (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M i =
      rd s2.M i := fun i h1 h2 ↦ by
    rw [iteE]; split
    · rfl
    · dsimp only; exact mulKC_frame _ _ _ h1 h2 _
  have pA : rdK s2.M wAc = prW M1 k j := by
    unfold rdK; rw [fB _ (by decide) (by decide), l2 _ (by decide)]; exact hA
  have a3 : rdK (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M wAc = prW M1 k (j + 1) := by
    rw [iteE, prW, Finset.range_add_one, filter_insert]
    by_cases h : k = j
    · rw [if_pos h, if_neg (by simp [h])]; exact pA
    · rw [if_neg h, if_pos (Ne.symm h), prod_insert (by simp)]
      dsimp only
      rw [mulKC_spec i2 (by decide) (by decide) (by decide) (by decide), pA, bT, prW, mul_comm]
  generalize semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2 = s3 at i3 z3 f3 a3 ⊢
  -- the pointers
  have hz3 : 256 ≤ s3.M.size := i3.1
  have h1 : rd s3.M cOne = toWord 1 := i3.2 0 (by decide)
  have fr : ∀ i, i ≠ wR → i ≠ wJr → rd (semXIR I (.blk [.op .add wR wR cOne, .op .add wJr wJr cOne]) s3).M i =
      rd s3.M i := fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  have back : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ wAc → i ≠ wTr → i ≠ wF → i ≠ wY → rd s3.M i = rd s.M i :=
    fun i a b c d e ↦ by rw [f3 i a b, fB i c d, l2 i e]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [fr i (by simp only [wR, wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wJr, wQr, wS, wKr, wXr, regs] at *; omega),
      back i (by simp only [wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wAc, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [wTr, wQr, wS, wKr, wXr, regs] at *; omega) (by simp only [wF, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [wY, wQr, wS, wKr, wXr, regs] at *; omega), hf i hi]
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [wR]; omega),
      back _ (by decide) (by decide) (by decide) (by decide) (by decide), hR, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wJr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), back _ (by decide) (by decide) (by decide) (by decide) (by decide), hJ, h1, add_toWord]
  · rw [size_sem, z3]; exact hz
  · unfold rdK; rw [fr _ (by decide) (by decide)]; exact a3

/-- W2's loop state after `k` weights. -/
def QW2 (M1 : Mem) (k : ℕ) (M : Mem) : Prop :=
  rd M wQr = toWord (mXK + k) ∧ rd M wS = toWord (mW + k) ∧ rd M wKr = toWord k ∧ 2 ^ 31 ≤ M.size ∧
    (∀ x, regs ≤ x → ¬ (mW ≤ x ∧ x < mW + k) → rd M x = rd M1 x) ∧
    ∀ k' < k, rdK M (mW + k') = (prW M1 k' 1024)⁻¹

theorem w2Out_step (I : Array Word) (M1 : Mem) {k : ℕ} (hk : k < 1024) (s : St) (hM : Inv s.M)
    (hQ : QW2 M1 k s.M) : QW2 M1 (k + 1) (semXIR I w2Out s).M := by
  obtain ⟨hQr, hS, hK, hz, hf, hd⟩ := hQ
  have e2 : mXK = 1910000000 := rfl
  have e4 : mW = 1910002048 := rfl
  have e3 : regs = 256 := rfl
  have hz' : 2147483648 ≤ s.M.size := hz
  have hz0 : 256 ≤ s.M.size := hM.1
  have hwf := w2Out_wf
  rw [w2Out, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  -- the constants
  set B1 : List Prim := [.const wAc (toWord 1), .const wR (toWord mXK), .const wJr (toWord 0),
    .const wN2 (toWord 1024)] with hB1
  have i1 : Inv (semXIR I (.blk B1) s).M := inv_sem I hwf.1 hM
  have z1 : (semXIR I (.blk B1) s).M.size = s.M.size := size_sem ..
  have f1 : ∀ i, i ≠ wAc → i ≠ wR → i ≠ wJr → i ≠ wN2 → rd (semXIR I (.blk B1) s).M i = rd s.M i :=
    fun i a b c d ↦ by
      rw [semBlk]; dsimp only; simp only [hB1, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (Ne.symm d), rd_set_ne (Ne.symm c), rd_set_ne (Ne.symm b), rd_set_ne (Ne.symm a)]
  have v1 : rd (semXIR I (.blk B1) s).M wAc = toWord 1 ∧ rd (semXIR I (.blk B1) s).M wR = toWord (mXK + 0) ∧
      rd (semXIR I (.blk B1) s).M wJr = toWord 0 ∧ rd (semXIR I (.blk B1) s).M wN2 = toWord 1024 := by
    rw [semBlk]; dsimp only; simp only [hB1, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wAc]; omega)]
    · rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wR]; omega)]
      rfl
    · rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wJr]; omega)]
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN2]; omega)]
  generalize semXIR I (.blk B1) s = s1 at i1 z1 f1 v1 ⊢
  obtain ⟨vA, vR, vJ, vN⟩ := v1
  -- the point `X_k`
  obtain ⟨l1, l2, l3⟩ := load_sem I s1 i1 (d := wXr) (by decide) (by decide)
    (by rw [f1 wQr (by decide) (by decide) (by decide) (by decide)]; exact hQr) (by omega)
  have z2 : (semXIR I (.load wXr wQr) s1).M.size = s.M.size := (size_sem ..).trans z1
  generalize semXIR I (.load wXr wQr) s1 = s2 at l1 l2 l3 z2 ⊢
  have hX : rd s2.M wXr = rd s2.M (mXK + k) := by
    rw [l1, l2 _ (by simp only [wXr]; omega)]
  have hXM : ∀ x, regs ≤ x → rd s2.M x = rd s.M x := fun x hx ↦ by
    rw [l2 x (by simp only [wXr, regs] at *; omega), f1 x (by simp only [wAc, regs] at *; omega)
      (by simp only [wR, regs] at *; omega) (by simp only [wJr, regs] at *; omega)
      (by simp only [wN2, regs] at *; omega)]
  have hK2 : rd s2.M wKr = toWord k := by
    rw [l2 _ (by decide), f1 _ (by decide) (by decide) (by decide) (by decide), hK]
  -- the product
  have q0 : QI s2.M k 0 s2.M := ⟨fun _ _ ↦ rfl, by rw [l2 _ (by decide)]; exact vR,
    by rw [l2 _ (by decide)]; exact vJ, z2 ▸ hz, by
      unfold rdK; rw [l2 _ (by decide), vA]; simp [prW]; rfl⟩
  have hPI : ∀ j M M', (∀ i, i ≠ wC2 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QI s2.M k j M →
      QI s2.M k j M' := by
    intro j M M' h hs ⟨a, b, c, d, e⟩
    refine ⟨fun i hi ↦ ?_, ?_, ?_, hs ▸ d, ?_⟩
    · rw [h i (by simp only [wC2, wQr, wS, wKr, wXr, regs] at *; omega)
        (by simp only [cTmp, wQr, wS, wKr, wXr, regs] at *; omega)]; exact a i hi
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · unfold rdK; rw [h _ (by decide) (by decide)]; exact e
  obtain ⟨q3, i3⟩ := loopK_invB I w2In w2In_wf (fun j M ↦ QI s2.M k j M) s2 l3 (c := wC2) (n := wN2) (K := 1024)
    (by decide) (by decide) (by decide) (by rw [l2 _ (by decide)]; exact vN) (by decide) hPI q0
    (fun j s' hj hM' hQ ↦ w2In_step I s2.M hk hj hX hK2 s' hM' hQ)
  have z3 : (semXIR I (.loopK wC2 wN2 (toWord 1024) w2In) s2).M.size = s.M.size := (size_sem ..).trans z2
  generalize semXIR I (.loopK wC2 wN2 (toWord 1024) w2In) s2 = s3 at q3 i3 z3 ⊢
  obtain ⟨g3, -, -, -, a3⟩ := q3
  have pr : prW s2.M k 1024 = prW M1 k 1024 := by
    unfold prW rdK
    refine prod_congr rfl fun k' hk' ↦ ?_
    have hk'' : k' < 1024 := mem_range.1 (mem_filter.1 hk').1
    rw [hXM _ (by omega), hXM _ (by omega), hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
  -- the inverse
  have hz3 : 256 ≤ s3.M.size := i3.1
  have a4 : rdK (semXIR I (.blk (invKC wI wAc)) s3).M wI = (prW M1 k 1024)⁻¹ := by
    rw [semBlk]; dsimp only; rw [invKC_spec i3 (by decide) (by decide), a3, pr]
  have f4 : ∀ i, (i < 5 ∨ 12 ≤ i) → i ≠ wI → rd (semXIR I (.blk (invKC wI wAc)) s3).M i = rd s3.M i :=
    fun i h1 h2 ↦ by rw [semBlk]; dsimp only; exact invKC_frame _ _ h1 h2 _
  have i4 : Inv (semXIR I (.blk (invKC wI wAc)) s3).M := inv_sem I hwf.2.2.2.1 i3
  have z4 : (semXIR I (.blk (invKC wI wAc)) s3).M.size = s.M.size := (size_sem ..).trans z3
  generalize semXIR I (.blk (invKC wI wAc)) s3 = s4 at a4 f4 i4 z4 ⊢
  have back : ∀ i, (regs ≤ i ∨ i = wQr ∨ i = wS ∨ i = wKr) → rd s4.M i = rd s.M i := fun i hi ↦ by
    rw [f4 i (by simp only [wQr, wS, wKr, regs] at *; omega) (by simp only [wI, wQr, wS, wKr, regs] at *; omega),
      g3 i (by rcases hi with h | h | h | h <;> simp only [h, true_or, or_true])]
    rcases hi with h | h | h | h
    · exact hXM i h
    all_goals (subst h; rw [l2 _ (by decide), f1 _ (by decide) (by decide) (by decide) (by decide)])
  -- the store
  obtain ⟨st1, st2, st3⟩ := store_sem I s4 i4 (p := wS) (v := wI) (x := mW + k) (by decide) (by decide)
    (by rw [back _ (Or.inr (Or.inr (Or.inl rfl))), hS]) (by omega) (by omega) (by omega)
  have z5 : (semXIR I (.store wS wI) s4).M.size = s.M.size := (size_sem ..).trans z4
  generalize semXIR I (.store wS wI) s4 = s5 at st1 st2 st3 z5 ⊢
  have hz5 : 256 ≤ s5.M.size := st3.1
  have h1 : rd s5.M cOne = toWord 1 := st3.2 0 (by decide)
  have b5 : ∀ i, (i = wQr ∨ i = wS ∨ i = wKr) → rd s5.M i = rd s.M i := fun i hi ↦ by
    rw [st2 i (by rcases hi with h | h | h <;> (subst h; simp only [wQr, wS, wKr]; omega)) (by rcases hi with h | h | h <;> (subst h; decide)),
      back i (Or.inr hi)]
  -- the pointers
  have fr : ∀ i, i ≠ wS → i ≠ wQr → i ≠ wKr →
      rd (semXIR I (.blk [.op .add wS wS cOne, .op .add wQr wQr cOne, .op .add wKr wKr cOne]) s5).M i = rd s5.M i :=
    fun i a b c ↦ by
      rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (Ne.symm c), rd_set_ne (Ne.symm b), rd_set_ne (Ne.symm a)]
  refine ⟨?_, ?_, ?_, ?_, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wQr]; omega),
      rd_set_ne (by decide), rd_set_ne (by decide), b5 _ (Or.inl rfl), hQr, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [wS]; omega),
      b5 _ (Or.inr (Or.inl rfl)), hS, h1, add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wKr]; omega), rd_set_ne (by decide),
      rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
      b5 _ (Or.inr (Or.inr rfl)), hK, h1, add_toWord]
  · rw [size_sem, z5]; exact hz
  · rw [fr x (by simp only [wS, regs] at *; omega) (by simp only [wQr, regs] at *; omega)
      (by simp only [wKr, regs] at *; omega), st2 x (by omega) (by simp only [cTmp, regs] at *; omega),
      back x (Or.inl hx), hf x hx (fun ⟨a, b⟩ ↦ hn ⟨a, by omega⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wS]; omega) (by simp only [wQr]; omega) (by simp only [wKr]; omega)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [st2 _ (by omega) (by simp only [cTmp]; omega), back _ (Or.inl (by omega))]
      exact hd k' h
    · obtain rfl : k' = k := by omega
      rw [st1]; exact a4

theorem phW2_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I phW2 s).M ∧ 2 ^ 31 ≤ (semXIR I phW2 s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mW ≤ x ∧ x < mW + 1024) → rd (semXIR I phW2 s).M x = rd s.M x) ∧
      ∀ k < 1024, rdK (semXIR I phW2 s).M (mW + k) = (prW s.M k 1024)⁻¹ := by
  have hwf := phW2_wf
  rw [phW2, semXIR_seq]
  have hz' : 256 ≤ s.M.size := hM.1
  have i1 := inv_sem I hwf.1 hM
  set B : List Prim := [.const wQr (toWord mXK), .const wS (toWord mW), .const wKr (toWord 0),
    .const wN3 (toWord 1024)] with hB
  have hR : ∀ i, regs ≤ i → rd (semXIR I (.blk B) s).M i = rd s.M i := fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN3]; omega), rd_set_ne (by simp only [wKr]; omega),
      rd_set_ne (by simp only [wS]; omega), rd_set_ne (by simp only [wQr]; omega)]
  have q1 : QW2 s.M 0 (semXIR I (.blk B) s).M := by
    refine ⟨?_, ?_, ?_, ?_, fun x hx _ ↦ hR x hx, fun k' hk ↦ by omega⟩
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by simp only [wQr]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide),
        rd_set_self (by simp only [Array.size_setIfInBounds, wS]; omega)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [Array.size_setIfInBounds, wKr]; omega)]
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1 : rd (semXIR I (.blk B) s).M wN3 = toWord 1024 := by
    rw [semBlk]; dsimp only; simp only [hB, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds, wN3]; omega)]
  generalize semXIR I (.blk B) s = s1 at i1 q1 n1 ⊢
  have hP : ∀ j M M', (∀ i, i ≠ wC3 → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → QW2 s.M j M →
      QW2 s.M j M' := by
    intro j M M' h hs ⟨a, b, c, d, e, f⟩
    have hr : ∀ x, regs ≤ x → rd M' x = rd M x := fun x hx ↦
      h x (by simp only [wC3, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)
    refine ⟨?_, ?_, ?_, hs ▸ d, fun x hx hn ↦ ?_, fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · rw [hr x hx]; exact e x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact f k' hk'
  obtain ⟨q2, i2⟩ := loopK_invB I w2Out w2Out_wf (fun j M ↦ QW2 s.M j M) s1 i1 (c := wC3) (n := wN3) (K := 1024)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w2Out_step I s.M hj s' hM' hQ)
  exact ⟨i2, q2.2.2.2.1, q2.2.2.2.2.1, q2.2.2.2.2.2⟩

/-- **Phase W**. -/
def phW : XIR := .seq phW1 phW2

theorem XA_eq (xs : ℕ → Fin (2 ^ 17)) (k : ℕ) : XA xs k = algebraMap BF64 E2 (point (xs k)) := rfl

theorem phW_sem (I : Array Word) (s : St) (hM : Inv s.M) (hz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I phW s).M ∧ 2 ^ 31 ≤ (semXIR I phW s).M.size ∧
      (∀ x, regs ≤ x → ¬ (mXK ≤ x ∧ x < mXK + 4096) → rd (semXIR I phW s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 17), XsAt s.M xs → WOut (semXIR I phW s).M xs := by
  rw [phW, semXIR_seq]
  obtain ⟨i1, z1, f1, v1⟩ := phW1_sem I s hM hz
  obtain ⟨i2, z2, f2, v2⟩ := phW2_sem I _ i1 z1
  have e2 : mXK = 1910000000 := rfl
  have e4 : mW = 1910002048 := rfl
  refine ⟨i2, z2, fun x hx hn ↦ by rw [f2 x hx (by omega), f1 x hx (by omega)], fun xs hxs k hk ↦ ⟨?_, ?_⟩⟩
  · unfold rdK; rw [f2 _ (by simp only [regs]; omega) (by omega)]
    rw [show Lvm.X.wK (rd (semXIR I phW1 s).M (mXK + k)) = rdK (semXIR I phW1 s).M (mXK + k) from rfl, v1 k hk,
      hxs.1 k hk, XA_eq]
  · rw [v2 k hk, prW, map_inv₀, map_prod, wA, Finset.filter_ne']
    refine congrArg Inv.inv (prod_congr rfl fun k' hk' ↦ ?_)
    have hk'' : k' < 1024 := mem_range.1 (mem_of_mem_erase hk')
    rw [v1 k hk, v1 k' hk'', hxs.1 k hk, hxs.1 k' hk'', XA_eq, XA_eq, ← map_sub, CharTwo.sub_eq_add, map_add]

end Lvm6.Whir.PQ.BLD


end

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

section
-- Write

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
/-- **Item 3 (`wr`)**: from `Inv` and the extractor's size it keeps `Inv`, the output and every cell of
`[regs, ∞)` outside the windows `mX`, `mY`; from a word held at `wB6 1` and columns at `xsB` it writes the points
to `mX` and the lanes' `K` coordinates to `mY` (`In2PQ`'s layout). -/
def WriteOK (wr : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St), Inv s.M → 2 ^ 31 ≤ s.M.size →
    (Inv (semXIR I wr s).M ∧ (semXIR I wr s).o = s.o ∧
      ∀ x, regs ≤ x → ¬ (Lvm6.Whir.PQ.Int.layD.mX ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mX + 1024) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mY + 1024 * 32) →
        rd (semXIR I wr s).M x = rd s.M x) ∧
    ∀ (W : Wd E2 (2 ^ 17) (0 + 4)) (xs : ℕ → Fin (2 ^ 17)),
      HoldsW s.M (Lvm6.X.wB6 2) 17 (0 + 4) W → XsAt s.M xs →
      (∀ k < 1024, algebraMap BF64 E2 (rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mX + k)) =
        Lvm6.Subfield32.Deployed.domE 17 (by norm_num) (xs k)) ∧
      ∀ k < 1024, ∀ u (i : Fin 2),
        rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mY + 1024 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (W u (xs k))

end Lvm6.Whir.PQ.BLD
end
-- ===== module Write =====
section

/-!
# CN-WR: item 3 of the level-2 builder, the program `wr` and `WriteOK wr`

`wr` runs over the `1024` columns `x_k` held at `xsB + k`:
* `mX + k := K(x_k)` (`copyPoint`, the domain point of `x_k`);
* `mY + 1024·j + k := M[wB6 1 + 64·x_k + j]` for `j < 32` (the word's cell `j` at position `x_k`, i.e.
  coordinate `j % 2` of lane `j / 2`, as `HoldsW` lays the word out).

Registers written: `4` (`cTmp`), `7`, `8` (`copyPoint`'s scratch) and `192 … 204`. Heap written: the
cells `mX + k` and `mY + 1024·j + k`, `k < 1024`, `j < 32`.

* **`wr_writeOK`**: `WriteOK wr` (BLDMap, verbatim).
* **`wr_checked`**: `Checked wr cWr zWr`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.FD
open Lvm6.Subfield32.Machine (copyPoint)

/-! ## Registers (`192 … 223` are `wr`'s) -/

/-- The column loop's counter. -/ def wK0 : ℕ := 192
/-- The column loop's count. -/ def wKn : ℕ := 193
/-- The pointer `xsB + k`. -/ def wPs : ℕ := 194
/-- The pointer `mX + k`. -/ def wPX : ℕ := 195
/-- The pointer `mY + k`. -/ def wPY : ℕ := 196
/-- The column `x_k`. -/ def wX : ℕ := 197
/-- The point `K(x_k)`. -/ def wPt : ℕ := 198
/-- The source pointer `wB6 1 + 64·x_k + j`. -/ def wB : ℕ := 199
/-- The target pointer `mY + 1024·j + k`. -/ def wQ : ℕ := 200
/-- The cell loop's counter. -/ def wJ : ℕ := 201
/-- The cell loop's count. -/ def wJn : ℕ := 202
/-- The cell value. -/ def wV : ℕ := 203
/-- A temporary. -/ def wT : ℕ := 204

/-! ## The program -/

/-- One cell: `M[q] := M[b]`, `b += 1`, `q += 1024`. -/
def innerB : XIR :=
  .seq (.load wV wB) (.seq (.store wQ wV)
    (.blk [.op .add wB wB cOne, .const wT (toWord 1024), .op .add wQ wQ wT]))

/-- One column `k`: the point to `mX + k`, the `64` cells to `mY + 1024·j + k`. -/
def outerB : XIR :=
  .seq (.load wX wPs) (.seq (copyPoint wPt wX) (.seq (.store wPX wPt)
    (.seq (.blk [.const wT (toWord 32), .op .mul wB wX wT, .const wT (toWord (Lvm6.X.wB6 2)),
        .op .add wB wB wT, .op .or wQ wPY wPY, .const wJn (toWord 32)])
      (.seq (.loopK wJ wJn (toWord 32) innerB)
        (.blk [.op .add wPs wPs cOne, .op .add wPX wPX cOne, .op .add wPY wPY cOne])))))

/-- **The program `wr`.** -/
def wr : XIR :=
  .seq (.blk [.const wPs (toWord xsB), .const wPX (toWord Lvm6.Whir.PQ.Int.layD.mX),
      .const wPY (toWord Lvm6.Whir.PQ.Int.layD.mY), .const wKn (toWord 1024)])
    (.loopK wK0 wKn (toWord 1024) outerB)

/-! ## The static facts -/

/-- **`Checked wr cWr zWr`**. -/
theorem wr_checked : Checked wr cWr zWr := by
  unfold Checked
  decide +kernel

theorem wf_wr : WF wr := (Lvm6.Subfield32.Static.wellFormed_iff wr).1 wr_checked.1

theorem wf_innerB : WF innerB := wf_wr.2.2.2.2.2.2.2.2.1.2.2.2

theorem wf_outerB : WF outerB := wf_wr.2.2.2.2


/-! ## Helpers -/

theorem wtn (w : Word) : toWord w.toNat = w := BitVec.eq_of_toNat_eq (toNat_toWord w.isLt)

theorem one_w {M : Mem} (hM : Inv M) : rd M cOne = toWord 1 := hM.2 0 (by decide)

/-- A `loopK` by an invariant on the memory that ignores the counter and `cTmp` (P13 `Build`). -/
theorem loopK_inv' (I : Array Word) {c n K : ℕ} (b : XIR) (hb : WF b) (P : ℕ → Mem → Prop)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (hP : ∀ j M M', (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → M'.size = M.size → P j M →
      P j M')
    (h0 : P 0 s.M)
    (hstep : ∀ j (s' : St), j < K → Inv s'.M → P j s'.M → P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M := by
  have := loopK_run I b (fun j (s' : St) => Inv s'.M ∧ P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc, hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s' : St) hj ⟨h1, h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by omega),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2, this.1⟩

/-! ## One cell -/

theorem innerB_step (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size) {q : ℕ}
    (hQ : rd s.M wQ = toWord q) (hq : regs ≤ q) (hq2 : q < 2 ^ 31) :
    rd (semXIR I innerB s).M q = rd s.M (rd s.M wB).toNat ∧
    (∀ i, regs ≤ i → i ≠ q → rd (semXIR I innerB s).M i = rd s.M i) ∧
    rd (semXIR I innerB s).M wB = toWord ((rd s.M wB).toNat + 1) ∧
    rd (semXIR I innerB s).M wQ = toWord (q + 1024) := by
  have hr : regs = 256 := rfl
  rw [innerB, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := wV) (p := wB) (x := (rd s.M wB).toNat) (by decide)
    (by decide) (wtn _).symm (BitVec.isLt _)
  have z1 : (semXIR I (.load wV wB) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wV wB) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨t1, t2, hM2⟩ := store_sem I s1 hM1 (p := wQ) (v := wV) (x := q) (by decide) (by decide)
    (by rw [l2 _ (by decide)]; exact hQ) hq (by omega) (by omega)
  have z2 : (semXIR I (.store wQ wV) s1).M.size = s1.M.size := size_sem ..
  generalize semXIR I (.store wQ wV) s1 = s2 at t1 t2 hM2 z2
  have hs2 : regs ≤ s2.M.size := hM2.1
  simp only [hr] at hs2
  have hB2 : rd s2.M wB = rd s.M wB := by
    rw [t2 _ (by simp only [wB, hr] at *; omega) (by decide), l2 _ (by decide)]
  have hQ2 : rd s2.M wQ = toWord q := by
    rw [t2 _ (by simp only [wQ, hr] at *; omega) (by decide), l2 _ (by decide), hQ]
  have h12 : rd s2.M cOne = toWord 1 := one_w hM2
  refine ⟨?_, fun i hi hiq => ?_, ?_, ?_⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, wB, wT, wQ, hr] at hq ⊢; omega), t1, l1]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, wB, wT, wQ, hr] at hi ⊢; omega),
      t2 i hiq (by simp only [cTmp, hr] at *; omega), l2 i (by simp only [wV, hr] at *; omega)]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hB2, h12, ← wtn (rd s.M wB), add_toWord, wtn]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hQ2, add_toWord]

/-! ## The cell loop -/

theorem inner_loop (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size) {Q0 : ℕ}
    (hQ : rd s.M wQ = toWord Q0) (hq : regs ≤ Q0) (hq2 : Q0 + 1024 * 32 ≤ 2 ^ 31)
    (hJn : rd s.M wJn = toWord 32) (B0 : ℕ) :
    Inv (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M ∧
    (∀ i, regs ≤ i → (∀ j < 32, i ≠ Q0 + 1024 * j) →
      rd (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M i = rd s.M i) ∧
    (rd s.M wB = toWord B0 → regs ≤ B0 → B0 + 32 ≤ Q0 →
      ∀ j < 32, rd (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M (Q0 + 1024 * j) =
        rd s.M (B0 + j)) := by
  have hr : regs = 256 := rfl
  let D : Prop := rd s.M wB = toWord B0 ∧ regs ≤ B0 ∧ B0 + 32 ≤ Q0
  let P : ℕ → Mem → Prop := fun j M => rd M wQ = toWord (Q0 + 1024 * j) ∧ 2 ^ 31 ≤ M.size ∧
    (∀ i, regs ≤ i → (∀ j' < j, i ≠ Q0 + 1024 * j') → rd M i = rd s.M i) ∧
    (D → rd M wB = toWord (B0 + j) ∧ ∀ j' < j, rd M (Q0 + 1024 * j') = rd s.M (B0 + j'))
  have hfin := loopK_inv' I innerB wf_innerB P s hM (c := wJ) (n := wJn) (K := 32) (by decide)
    (by decide) (by decide) hJn (by norm_num)
    (fun j M M' hag hs ⟨p1, p2, p3, p4⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [hs]; exact p2,
        fun i hi hj => by
          rw [hag _ (by simp only [wJ, hr] at *; omega) (by simp only [cTmp, hr] at *; omega),
            p3 i hi hj],
        fun hD => ⟨by rw [hag _ (by decide) (by decide), (p4 hD).1], fun j' hj' => by
          rw [hag _ (by simp only [wJ, hr] at *; omega) (by simp only [cTmp, hr] at *; omega),
            (p4 hD).2 j' hj']⟩⟩)
    ⟨by rw [hQ, Nat.mul_zero, Nat.add_zero], hsz, fun i _ _ => rfl,
      fun hD => ⟨by rw [hD.1, Nat.add_zero], fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩⟩
    (fun j s' hj hM' ⟨p1, p2, p3, p4⟩ => by
      obtain ⟨e1, e2, e3, e4⟩ := innerB_step I s' hM' p2 p1 (by omega) (by omega)
      refine ⟨by rw [e4]; ring_nf, by rw [size_sem]; exact p2, fun i hi hj' => ?_, fun hD => ?_⟩
      · rw [e2 i hi (hj' j (by omega)), p3 i hi (fun j'' h'' => hj' j'' (by omega))]
      · obtain ⟨d1, d2, d3⟩ := hD
        obtain ⟨w1, w2⟩ := p4 ⟨d1, d2, d3⟩
        have hb : (rd s'.M wB).toNat = B0 + j := by rw [w1, toNat_toWord (by omega)]
        refine ⟨by rw [e3, hb, Nat.add_assoc], fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · rw [e2 _ (by omega) (by omega), w2 j' h]
        · subst h
          rw [e1, hb, p3 _ (by omega) (fun j'' _ => by omega)])
  obtain ⟨⟨-, -, f3, f4⟩, hInv⟩ := hfin
  exact ⟨hInv, fun i hi hj => f3 i hi (fun j' hj' => hj j' hj'),
    fun h1 h2 h3 j hj => (f4 ⟨h1, h2, h3⟩).2 j hj⟩

/-! ## One column -/

local notation "mXw" => Lvm6.Whir.PQ.Int.layD.mX
local notation "mYw" => Lvm6.Whir.PQ.Int.layD.mY

theorem not_writes_of {P : XIR} {r : ℕ} (h : Lvm6.Subfield32.Static.writesB P r = false) :
    ¬ Writes P r := fun hw => by
  rw [(Lvm6.Subfield32.Static.writesB_iff P r).2 hw] at h; exact Bool.noConfusion h

theorem wf_innerL : WF (.loopK wJ wJn (toWord 32) innerB) := wf_outerB.2.2.2.2.1

theorem outerB_step (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size) {k : ℕ}
    (hk : k < 1024) (hPs : rd s.M wPs = toWord (xsB + k)) (hPX : rd s.M wPX = toWord (mXw + k))
    (hPY : rd s.M wPY = toWord (mYw + k)) :
    rd (semXIR I outerB s).M wPs = toWord (xsB + (k + 1)) ∧
    rd (semXIR I outerB s).M wPX = toWord (mXw + (k + 1)) ∧
    rd (semXIR I outerB s).M wPY = toWord (mYw + (k + 1)) ∧
    (∀ i, regs ≤ i → i ≠ mXw + k → (∀ j < 32, i ≠ mYw + k + 1024 * j) →
      rd (semXIR I outerB s).M i = rd s.M i) ∧
    rd (semXIR I outerB s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat) ∧
    ((rd s.M (xsB + k)).toNat < 2 ^ 17 → ∀ j < 32,
      rd (semXIR I outerB s).M (mYw + k + 1024 * j) =
        rd s.M (Lvm6.X.wB6 2 + 32 * (rd s.M (xsB + k)).toNat + j)) := by
  have hr : regs = 256 := rfl
  have hmX : mXw = 1705000000 := rfl
  have hmY : mYw = 1706000000 := rfl
  have hxs : xsB = 1900000000 := rfl
  have hw : Lvm6.X.wB6 2 = 301989888 := rfl
  set xv := (rd s.M (xsB + k)).toNat with hxv
  -- the load
  rw [outerB, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := wX) (p := wPs) (x := xsB + k) (by decide)
    (by decide) hPs (by omega)
  have z1 : (semXIR I (.load wX wPs) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.load wX wPs) s = s1 at l1 l2 hM1 z1
  -- the point
  rw [semXIR_seq]
  have c1 := Lvm6.Subfield32.Machine.copyPoint_eq wPt wX (by decide) (by decide) I s1 hM1
  have c2 := fun q hq hqd =>
    Lvm6.Subfield32.Machine.copyPoint_frame wPt wX q (by decide) (by decide) hq hqd I s1 hM1
  have hM2 := inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf wPt wX (by decide)) hM1
  have z2 : (semXIR I (copyPoint wPt wX) s1).M.size = s1.M.size := size_sem ..
  rw [l1] at c1
  generalize semXIR I (copyPoint wPt wX) s1 = s2 at c1 c2 hM2 z2
  -- its store
  rw [semXIR_seq]
  obtain ⟨t1, t2, hM3⟩ := store_sem I s2 hM2 (p := wPX) (v := wPt) (x := mXw + k) (by decide)
    (by decide) (by rw [c2 _ (by decide) (by decide), l2 _ (by decide), hPX]) (by omega) (by omega)
    (by omega)
  have z3 : (semXIR I (.store wPX wPt) s2).M.size = s2.M.size := size_sem ..
  generalize semXIR I (.store wPX wPt) s2 = s3 at t1 t2 hM3 z3
  have rg : ∀ r, r < regs → r ≠ wPt → 9 ≤ r → r ≠ wX → rd s3.M r = rd s.M r := fun r h1 h2 h3 h4 => by
    rw [t2 _ (by omega) (by simp only [cTmp]; omega), c2 _ (Or.inr h3) h2, l2 _ h4]
  have hp : ∀ i, regs ≤ i → i ≠ mXw + k → rd s3.M i = rd s.M i := fun i h1 h2 => by
    rw [t2 _ h2 (by simp only [cTmp]; omega), c2 _ (Or.inr (by omega)) (by simp only [wPt]; omega),
      l2 _ (by simp only [wX]; omega)]
  have hX3 : rd s3.M wX = toWord xv := by
    rw [t2 _ (by simp only [wX, hmX]; omega) (by decide), c2 _ (by decide) (by decide), l1, wtn]
  have hPY3 : rd s3.M wPY = toWord (mYw + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPY]
  have hPs3 : rd s3.M wPs = toWord (xsB + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPs]
  have hPX3 : rd s3.M wPX = toWord (mXw + k) := by rw [rg _ (by decide) (by decide) (by decide) (by decide), hPX]
  have hmX3 : rd s3.M (mXw + k) = toWord (Lvm6.Subfield32.encode xv) := by rw [t1, c1]
  clear t1 t2 c1 c2 l1 l2 hM1 hM2
  -- the pointers
  rw [semXIR_seq]
  set B6 : List Prim := [.const wT (toWord 32), .op .mul wB wX wT, .const wT (toWord (Lvm6.X.wB6 2)),
    .op .add wB wB wT, .op .or wQ wPY wPY, .const wJn (toWord 32)] with hB6
  have hs3 := hM3.1
  simp only [hr] at hs3
  have b1 : rd (semXIR I (.blk B6) s3).M wB = toWord (xv * 32 + Lvm6.X.wB6 2) := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hX3, mul_toWord, add_toWord]
  have b2 : rd (semXIR I (.blk B6) s3).M wQ = toWord (mYw + k) := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPY3]; exact BitVec.or_self
  have b3 : rd (semXIR I (.blk B6) s3).M wJn = toWord 32 := by
    simp only [hB6, sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wB, wT, wQ, wJn]; omega)) only
      [rd_set_self, rd_set_ne]
  have b4 : ∀ r, (∀ p ∈ B6, p.dst ≠ r) → rd (semXIR I (.blk B6) s3).M r = rd s3.M r :=
    fun r h => rd_blk_of_not_dst I _ s3 h
  have hM4 := inv_sem I (P := .blk B6) wf_outerB.2.2.2.1 hM3
  have z4 : (semXIR I (.blk B6) s3).M.size = s3.M.size := size_sem ..
  have hp4 : ∀ i, regs ≤ i → i ≠ mXw + k → rd (semXIR I (.blk B6) s3).M i = rd s.M i :=
    fun i h1 h2 => by
      rw [b4 i (by simp [hB6, Prim.dst, wT, wB, wQ, wJn, hr] at h1 ⊢; omega), hp i h1 h2]
  have hPs4 : rd (semXIR I (.blk B6) s3).M wPs = toWord (xsB + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPs]), hPs3]
  have hPX4 : rd (semXIR I (.blk B6) s3).M wPX = toWord (mXw + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPX]), hPX3]
  have hPY4 : rd (semXIR I (.blk B6) s3).M wPY = toWord (mYw + k) := by
    rw [b4 _ (by simp +decide [hB6, Prim.dst, wT, wB, wQ, wJn, wPY]), hPY3]
  have hmX4 : rd (semXIR I (.blk B6) s3).M (mXw + k) = toWord (Lvm6.Subfield32.encode xv) := by
    rw [b4 _ (by simp [hB6, Prim.dst, wT, wB, wQ, wJn, hmX]; omega), hmX3]
  generalize semXIR I (.blk B6) s3 = s4 at b1 b2 b3 hM4 z4 hp4 hPs4 hPX4 hPY4 hmX4
  clear b4
  -- the cells
  rw [semXIR_seq]
  obtain ⟨i1, i2, i3⟩ := inner_loop I s4 hM4 (by omega) b2 (by omega) (by omega) b3
    (xv * 32 + Lvm6.X.wB6 2)
  have i4 := fun r hr hnw => frame I (.loopK wJ wJn (toWord 32) innerB) s4 wf_innerL hM4 r hr hnw
  have hPs5 := (i4 wPs (by decide) (not_writes_of (by decide))).trans hPs4
  have hPX5 := (i4 wPX (by decide) (not_writes_of (by decide))).trans hPX4
  have hPY5 := (i4 wPY (by decide) (not_writes_of (by decide))).trans hPY4
  generalize semXIR I (.loopK wJ wJn (toWord 32) innerB) s4 = s5 at i1 i2 i3 i4 hPs5 hPX5 hPY5
  -- the increments
  have hs5 := i1.1
  simp only [hr] at hs5
  have h15 : rd s5.M cOne = toWord 1 := one_w i1
  have e5 : ∀ i, regs ≤ i →
      rd (semXIR I (.blk [.op .add wPs wPs cOne, .op .add wPX wPX cOne, .op .add wPY wPY cOne]) s5).M i
        = rd s5.M i := fun i hi =>
    rd_blk_of_not_dst I _ s5 (by simp [Prim.dst, wPs, wPX, wPY, hr] at hi ⊢; omega)
  refine ⟨?_, ?_, ?_, fun i hi h1 h2 => ?_, ?_, fun hx j hj => ?_⟩
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPs5, h15, add_toWord, Nat.add_assoc]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPX5, h15, add_toWord, Nat.add_assoc]
  · simp only [sem_blk', runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY]; omega)) only
      [rd_set_self, rd_set_ne]
    rw [hPY5, h15, add_toWord, Nat.add_assoc]
  · rw [e5 i hi, i2 i hi (fun j hj => by have := h2 j hj; omega), hp4 i hi h1]
  · rw [e5 _ (by omega), i2 _ (by omega) (fun j hj => by omega), hmX4]
  · rw [e5 _ (by omega), show mYw + k + 1024 * j = (mYw + k) + 1024 * j by ring,
      i3 b1 (by omega) (by omega) j hj, hp4 _ (by omega) (by omega)]
    congr 1; ring

/-! ## The column loop -/

theorem wr_sem (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 31 ≤ s.M.size) :
    Inv (semXIR I wr s).M ∧
    (∀ i, regs ≤ i → ¬ (mXw ≤ i ∧ i < mXw + 1024) → ¬ (mYw ≤ i ∧ i < mYw + 1024 * 32) →
      rd (semXIR I wr s).M i = rd s.M i) ∧
    (∀ k < 1024, rd (semXIR I wr s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat)) ∧
    ((∀ k < 1024, (rd s.M (xsB + k)).toNat < 2 ^ 17) → ∀ k < 1024, ∀ j < 32,
      rd (semXIR I wr s).M (mYw + k + 1024 * j) =
        rd s.M (Lvm6.X.wB6 2 + 32 * (rd s.M (xsB + k)).toNat + j)) := by
  have hr : regs = 256 := rfl
  have hmX : mXw = 1705000000 := rfl
  have hmY : mYw = 1706000000 := rfl
  have hxs : xsB = 1900000000 := rfl
  have hw : Lvm6.X.wB6 2 = 301989888 := rfl
  have hs := hM.1
  simp only [hr] at hs
  rw [wr, semXIR_seq]
  set B4 : List Prim := [.const wPs (toWord xsB), .const wPX (toWord mXw), .const wPY (toWord mYw),
    .const wKn (toWord 1024)] with hB4
  have hM0 := inv_sem I (P := .blk B4) wf_wr.1 hM
  have v0 : rd (semXIR I (.blk B4) s).M wPs = toWord xsB ∧ rd (semXIR I (.blk B4) s).M wPX = toWord mXw ∧
      rd (semXIR I (.blk B4) s).M wPY = toWord mYw ∧ rd (semXIR I (.blk B4) s).M wKn = toWord 1024 := by
    simp only [hB4, sem_blk', runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, wPs, wPX, wPY, wKn]; omega)) only
      [rd_set_self, rd_set_ne]
  have k0 : ∀ i, regs ≤ i → rd (semXIR I (.blk B4) s).M i = rd s.M i := fun i hi =>
    rd_blk_of_not_dst I _ s (by simp [hB4, Prim.dst, wPs, wPX, wPY, wKn, hr] at hi ⊢; omega)
  have z0 : (semXIR I (.blk B4) s).M.size = s.M.size := size_sem ..
  generalize semXIR I (.blk B4) s = s0 at hM0 v0 k0 z0
  let xv : ℕ → ℕ := fun k => (rd s.M (xsB + k)).toNat
  let Hx : Prop := ∀ k < 1024, xv k < 2 ^ 17
  let P : ℕ → Mem → Prop := fun k M => rd M wPs = toWord (xsB + k) ∧
    rd M wPX = toWord (mXw + k) ∧ rd M wPY = toWord (mYw + k) ∧ 2 ^ 31 ≤ M.size ∧
    (∀ i, regs ≤ i → ¬ (mXw ≤ i ∧ i < mXw + k) → (∀ k' < k, ∀ j < 32, i ≠ mYw + k' + 1024 * j) →
      rd M i = rd s.M i) ∧
    (∀ k' < k, rd M (mXw + k') = toWord (Lvm6.Subfield32.encode (xv k'))) ∧
    (Hx → ∀ k' < k, ∀ j < 32, rd M (mYw + k' + 1024 * j) = rd s.M (Lvm6.X.wB6 2 + 32 * xv k' + j))
  have hfin := loopK_inv' I outerB wf_outerB P s0 hM0 (c := wK0) (n := wKn) (K := 1024) (by decide)
    (by decide) (by decide) v0.2.2.2 (by norm_num)
    (fun j M M' hag hsz' ⟨p1, p2, p3, p4, p5, p6, p7⟩ => by
      have hh : ∀ i, regs ≤ i → rd M' i = rd M i := fun i hi =>
        hag i (by simp only [wK0, hr] at *; omega) (by simp only [cTmp, hr] at *; omega)
      refine ⟨by rw [hag _ (by decide) (by decide), p1], by rw [hag _ (by decide) (by decide), p2],
        by rw [hag _ (by decide) (by decide), p3], by rw [hsz']; exact p4,
        fun i hi h1 h2 => by rw [hh i hi, p5 i hi h1 h2],
        fun k' hk' => by rw [hh _ (by omega), p6 k' hk'],
        fun hx k' hk' j hj => by rw [hh _ (by omega), p7 hx k' hk' j hj]⟩)
    ⟨by rw [v0.1, Nat.add_zero], by rw [v0.2.1, Nat.add_zero], by rw [v0.2.2.1, Nat.add_zero],
      by omega, fun i hi _ _ => k0 i hi, fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun _ k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    (fun k s' hk hM' ⟨p1, p2, p3, p4, p5, p6, p7⟩ => by
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := outerB_step I s' hM' p4 hk p1 p2 p3
      have hxk : rd s'.M (xsB + k) = rd s.M (xsB + k) :=
        p5 _ (by omega) (by omega) (fun k' _ j _ => by omega)
      refine ⟨e1, e2, e3, by rw [size_sem]; exact p4, fun i hi h1 h2 => ?_, fun k' hk' => ?_,
        fun hx k' hk' j hj => ?_⟩
      · rw [e4 i hi (by omega) (fun j hj => h2 k (by omega) j hj),
          p5 i hi (by omega) (fun k' hk' j hj => h2 k' (by omega) j hj)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j _ => by omega), p6 k' h]
        · subst h; rw [e5, hxk]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j' _ => by omega), p7 hx k' h j hj]
        · subst h
          have hx' : xv k' < 2 ^ 17 := hx k' hk
          have hxe : xv k' = (rd s.M (xsB + k')).toNat := rfl
          rw [e6 (by rw [hxk]; exact hx') j hj, hxk]
          exact p5 _ (by omega) (by omega) (fun k'' _ j' _ => by omega))
  obtain ⟨⟨-, -, -, -, f5, f6, f7⟩, hInv⟩ := hfin
  exact ⟨hInv, fun i hi h1 h2 => f5 i hi (by omega) (fun k' hk' j hj => by omega), f6,
    fun hx k hk j hj => f7 hx k hk j hj⟩

/-! ## `WriteOK wr` -/

/-- **Item 3: `WriteOK wr`.** -/
theorem wr_writeOK : WriteOK wr := by
  intro I s hM hsz
  obtain ⟨h1, h2, h3, h4⟩ := wr_sem I s hM hsz
  refine ⟨⟨h1, Lvm6.FD.sem_oF I wr s wr_checked.2.2.1, h2⟩, fun W xs hW hX => ⟨fun k hk => ?_,
    fun k hk u i => ?_⟩⟩
  · rw [rdK, h3 k hk, hX.1 k hk]
    rfl
  · have hxk : ∀ k < 1024, (rd s.M (xsB + k)).toNat < 2 ^ 17 := fun k hk => by
      rw [hX.1 k hk]; exact (xs k).isLt
    have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi := i.isLt
    norm_num at hu
    have e := hW (xs k) u
    rw [show Lvm6.Whir.PQ.Int.layD.mY + 1024 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k =
      Lvm6.Whir.PQ.Int.layD.mY + k + 1024 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) by ring,
      rdK, h4 hxk k hk _ (by omega), hX.1 k hk]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Lvm6.X.coord0_E2, ← e]
      simp only [Lvm6.X.rdE2, rdK]
      congr 2
      norm_num
      ring
    · rw [Lvm6.X.coord1_E2, ← e]
      simp only [Lvm6.X.rdE2, rdK]
      congr 2
      norm_num
      ring

end Lvm6.Whir.PQ.BLD


end

end
end

-- ===== module Decode + ProofsBLDb (every L2: 13 rounds, h len 32, ζ@85, V@86..100, γ@102..197, g@198..453, nL2=454) =====
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.BLD
open Polynomial Finset LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD
  Lvm6.Whir.PQ.TermP1

def l2Val (l : List Ev) (k : ℕ) : E2 :=
  match l[k]? with
  | some (.read x) => e2OfE x
  | some (.sample x) => e2OfE x
  | _ => 0

noncomputable def decBo (e : ℕ → E2) : OutD :=
  let rs := List.ofFn fun r : Fin 13 ↦ e (4 * r + 3)
  let h := List.ofFn fun c : Fin 32 ↦ e (52 + c)
  let V := List.ofFn fun u : Fin 15 ↦ e (86 + u)
  ⟨rs, h, e 85, V ++ [CNPD.v15 rs h V (e 85)]⟩

def decGam (e : ℕ → E2) : List E2 := List.ofFn fun k : Fin 96 ↦ e (102 + k)

def decRv (e : ℕ → E2) : List K := List.ofFn fun k : Fin 256 ↦ (e (198 + k)).re

def LogRS (l2 : List Ev) : Prop :=
  ∀ k < 454, (∃ x, l2[k]? = some (.read x)) ∨ (∃ x, l2[k]? = some (.sample x))

def DecodeL2 (b : Module.Basis (Fin 4) B32 E2) : Prop :=
  ∀ (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)) (σ : E2) (s : Fin (159 + 1) → E2) (v : List E2) (l : List Ev)
    (bo : OutD) (γv : List E2) (rv : List K), RunFinPQ (V2 b) w σ s v l bo γv rv →
    LogRS l ∧ bo = decBo (l2Val l) ∧ admD bo ∧ γv = decGam (l2Val l) ∧ rv = decRv (l2Val l)

private def AllRS (l : List Ev) : Prop :=
  ∀ k < l.length, (∃ x, l[k]? = some (.read x)) ∨ (∃ x, l[k]? = some (.sample x))

private theorem allRS_nil : AllRS [] := fun _ h ↦ absurd h (Nat.not_lt_zero _)
private theorem allRS_read (x : E) : AllRS [.read x] := fun k hk ↦ by
  obtain rfl : k = 0 := by simp at hk; omega
  exact Or.inl ⟨x, rfl⟩
private theorem allRS_sample (x : E) : AllRS [.sample x] := fun k hk ↦ by
  obtain rfl : k = 0 := by simp at hk; omega
  exact Or.inr ⟨x, rfl⟩
private theorem allRS_samples (cs : List E) : AllRS (cs.map Ev.sample) := fun k hk ↦ by
  rw [List.length_map] at hk
  exact Or.inr ⟨cs[k], by simp [hk]⟩
private theorem allRS_append {a b : List Ev} (ha : AllRS a) (hb : AllRS b) : AllRS (a ++ b) := fun k hk ↦ by
  rw [List.length_append] at hk
  by_cases h : k < a.length
  · rw [List.getElem?_append_left h]; exact ha k h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]; exact hb (k - a.length) (by omega)

private theorem l2Val_app_r {a b : List Ev} {k : ℕ} : l2Val (a ++ b) (a.length + k) = l2Val b k := by
  simp only [l2Val, List.getElem?_append_right (Nat.le_add_right a.length k), Nat.add_sub_cancel_left]

private theorem abr {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p >>= f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) :=
  Lvm6.Whir.after_bind_ret h

private theorem pure_run {α : Type} {a b : α} {l : List Ev}
    (h : (pure a : VerifierProgram α).after l = some (.ret b)) : l = [] ∧ b = a := by
  obtain ⟨rfl, h⟩ := Lvm6.Whir.after_ret_eq h
  cases h
  exact ⟨rfl, rfl⟩

private theorem after_fail {α : Type} {l : List Ev} {a : α} :
    (VerifierProgram.fail : VerifierProgram α).after l ≠ some (.ret a) := by
  cases l with
  | nil => simp [VerifierProgram.after]
  | cons e es => cases e <;> simp [VerifierProgram.after]

private theorem require_run {P : Prop} [Decidable P] {l : List Ev} {u : Unit}
    (h : (VerifierProgram.require P).after l = some (.ret u)) : l = [] ∧ P := by
  unfold VerifierProgram.require at h
  split_ifs at h with hp
  · exact ⟨(Lvm6.Whir.after_ret_eq h).1, hp⟩
  · exact (after_fail h).elim

private theorem readScalar_run {l : List Ev} {x : E} (h : VerifierProgram.readScalar.after l = some (.ret x)) :
    l = [.read x] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readScalar, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readScalar, VerifierProgram.after] at h
    obtain ⟨rfl, h2⟩ := Lvm6.Whir.after_ret_eq h
    cases h2
    rfl

private theorem readF_run {l : List Ev} {x : E2} (h : (readF chalE2).after l = some (.ret x)) :
    l.length = 1 ∧ AllRS l ∧ ∀ L, l2Val (l ++ L) 0 = x := by
  obtain ⟨e, l₁, l₂, rfl, h1, h2⟩ := abr h
  obtain rfl := readScalar_run h1
  obtain ⟨rfl, rfl⟩ := pure_run h2
  exact ⟨rfl, allRS_read e, fun L ↦ by simp [l2Val, chalE2]⟩

private theorem readFs_run : ∀ (k : ℕ) {l : List Ev} {xs : List E2},
    (readFs chalE2 k).after l = some (.ret xs) →
    l.length = k ∧ AllRS l ∧ ∀ L, xs = List.ofFn fun i : Fin k ↦ l2Val (l ++ L) i
  | 0, l, xs, h => by
    obtain ⟨rfl, rfl⟩ := pure_run h
    exact ⟨rfl, allRS_nil, fun _ ↦ rfl⟩
  | k + 1, l, xs, h => by
    unfold readFs at h
    obtain ⟨x, l₁, r₁, rfl, h1, hA⟩ := abr h
    obtain ⟨ys, l₂, l₃, rfl, h2, hB⟩ := abr hA
    obtain ⟨rfl, rfl⟩ := pure_run hB
    obtain ⟨hl1, hr1, e1⟩ := readF_run h1
    obtain ⟨hl2, hr2, e2⟩ := readFs_run k h2
    simp only [List.append_nil]
    refine ⟨by simp [hl1, hl2]; omega, allRS_append hr1 hr2, fun L ↦ ?_⟩
    rw [List.ofFn_succ, List.append_assoc, Fin.val_zero, e1 (l₂ ++ L)]
    congr 1
    rw [e2 L]
    congr 1; funext i
    rw [show (i.succ : ℕ) = l₁.length + i from by rw [hl1, Fin.val_succ]; omega, l2Val_app_r]

private theorem kRead_run {l : List Ev} {x : K} (h : Lvm6.K.kRead.after l = some (.ret x)) :
    l.length = 1 ∧ AllRS l ∧ ∀ L, (l2Val (l ++ L) 0).re = x := by
  unfold Lvm6.K.kRead at h
  obtain ⟨e, l₁, l₂, rfl, h1, h2⟩ := abr h
  obtain rfl := readScalar_run h1
  obtain ⟨rfl, rfl⟩ := pure_run h2
  exact ⟨rfl, allRS_read e, fun L ↦ by simp [l2Val, e2OfE]⟩

private theorem kReads_run : ∀ (k : ℕ) {l : List Ev} {xs : List K},
    (Lvm6.K.kReads k).after l = some (.ret xs) →
    l.length = k ∧ AllRS l ∧ ∀ L, xs = List.ofFn fun i : Fin k ↦ (l2Val (l ++ L) i).re
  | 0, l, xs, h => by
    obtain ⟨rfl, rfl⟩ := pure_run h
    exact ⟨rfl, allRS_nil, fun _ ↦ rfl⟩
  | k + 1, l, xs, h => by
    unfold Lvm6.K.kReads at h
    obtain ⟨x, l₁, r₁, rfl, h1, hA⟩ := abr h
    obtain ⟨ys, l₂, l₃, rfl, h2, hB⟩ := abr hA
    obtain ⟨rfl, rfl⟩ := pure_run hB
    obtain ⟨hl1, hr1, e1⟩ := kRead_run h1
    obtain ⟨hl2, hr2, e2⟩ := kReads_run k h2
    simp only [List.append_nil]
    refine ⟨by simp [hl1, hl2]; omega, allRS_append hr1 hr2, fun L ↦ ?_⟩
    rw [List.ofFn_succ, List.append_assoc, Fin.val_zero, e1 (l₂ ++ L)]
    congr 1
    rw [e2 L]
    congr 1; funext i
    rw [show (i.succ : ℕ) = l₁.length + i from by rw [hl1, Fin.val_succ]; omega, l2Val_app_r]

private theorem drawN_run' {γ : Type} {f : List E → VerifierProgram γ} {c : γ} :
    ∀ (n : ℕ) (l : List Ev), (Lvm6.drawN n f).after l = some (.ret c) →
      ∃ cs l', cs.length = n ∧ l = cs.map Ev.sample ++ l' ∧ (f cs).after l' = some (.ret c)
  | 0, l, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, l, h => by
    rcases l with _ | ⟨e, es⟩
    · simp [Lvm6.drawN, VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.drawN, VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run' (f := fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs, l', by simp [hlen], rfl, hf⟩

private theorem grp_run (g k : ℕ) {l : List Ev} {xs : List E2}
    (h : (chalE2.grp g k).after l = some (.ret xs)) :
    l.length = k + 2 ∧ AllRS l ∧ ∀ L, xs = List.ofFn fun i : Fin (k + 1) ↦ l2Val (l ++ L) (i + 1) := by
  change (Lvm6.grp6 g k).after l = some (.ret xs) at h
  unfold Lvm6.grp6 at h
  obtain ⟨x, l₁, l₂, rfl, h1, h2⟩ := abr h
  obtain rfl := readScalar_run h1
  rcases l₂ with _ | ⟨e, es⟩
  · simp [Lvm6.draws6, VerifierProgram.after] at h2
  · cases e <;> simp [Lvm6.draws6, VerifierProgram.after] at h2
    rename_i c0
    split_ifs at h2 with hpow
    · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run' k es h2
      obtain ⟨rfl, hret⟩ := Lvm6.Whir.after_ret_eq hf
      cases hret
      simp only [List.append_nil, List.nil_append, List.singleton_append]
      refine ⟨by simp [hlen],
        allRS_append (allRS_read x) (allRS_append (allRS_sample c0) (allRS_samples cs)), fun L ↦ ?_⟩
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      cases i with
      | zero => simp [l2Val]
      | succ j =>
        have hj : j < cs.length := by simp at hi1; omega
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn, Fin.val_mk, l2Val,
          List.cons_append, List.getElem?_cons_succ]
        have hlt : j < (cs.map Ev.sample).length := by simp [hj]
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        simp
    · exact (after_fail h2).elim

private theorem roundD_run {st st' : E2 × List E2} {l : List Ev}
    (h : (CNPD.roundD st).after l = some (.ret st')) :
    l.length = 4 ∧ AllRS l ∧ ∀ L, st'.2 = st.2 ++ [l2Val (l ++ L) 3] := by
  unfold CNPD.roundD at h
  obtain ⟨m, l₁, r₁, rfl, h1, hA⟩ := abr h
  obtain ⟨rv, l₂, l₃, rfl, h2, hB⟩ := abr hA
  obtain ⟨rfl, rfl⟩ := pure_run hB
  obtain ⟨hl1, hr1, _⟩ := readFs_run 2 h1
  obtain ⟨hl2, hr2, e2⟩ := grp_run 2 0 h2
  simp only [List.append_nil]
  refine ⟨by simp [hl1, hl2], allRS_append hr1 hr2, fun L ↦ ?_⟩
  rw [List.append_assoc, gv, e2 L]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
    Option.getD_some, Fin.coe_cast, Fin.val_zero, zero_add]
  rw [show (3 : ℕ) = l₁.length + 1 from by omega, l2Val_app_r]

private theorem roundsD_run : ∀ (k : ℕ) {st st' : E2 × List E2} {l : List Ev},
    (CNPD.roundsD k st).after l = some (.ret st') →
    l.length = 4 * k ∧ AllRS l ∧ ∀ L, st'.2 = st.2 ++ List.ofFn fun r : Fin k ↦ l2Val (l ++ L) (4 * r + 3)
  | 0, st, st', l, h => by
    obtain ⟨rfl, rfl⟩ := pure_run h
    exact ⟨rfl, allRS_nil, fun _ ↦ by simp⟩
  | k + 1, st, st', l, h => by
    unfold CNPD.roundsD at h
    obtain ⟨st₁, l₁, l₂, rfl, h1, h2⟩ := abr h
    obtain ⟨hl1, hr1, e1⟩ := roundD_run h1
    obtain ⟨hl2, hr2, e2⟩ := roundsD_run k h2
    refine ⟨by simp [hl1, hl2]; ring, allRS_append hr1 hr2, fun L ↦ ?_⟩
    rw [e2 L, e1 (l₂ ++ L), List.ofFn_succ, List.append_assoc, List.singleton_append]
    congr 2
    · rw [List.append_assoc]; simp
    · congr 1; funext r
      rw [List.append_assoc, show 4 * (r.succ : ℕ) + 3 = l₁.length + (4 * r + 3) by simp [hl1]; ring, l2Val_app_r]

theorem innerD_run {w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)} {σ : E2} {s : Fin (159 + 1) → E2}
    {v : List E2} {l : List Ev} {bo : OutD} (h : (CNPD.innerD w σ s v).after l = some (.ret bo)) :
    l.length = 101 ∧ AllRS l ∧ admD bo ∧ ∀ L : List Ev, bo = decBo (l2Val (l ++ L)) := by
  unfold CNPD.innerD at h
  obtain ⟨st, la, r1, rfl, ha, hA⟩ := abr h
  obtain ⟨hv, lb, r2, rfl, hb, hB⟩ := abr hA
  obtain ⟨_, lc, r3, rfl, hc, hC⟩ := abr hB
  obtain ⟨rfl, _⟩ := require_run hc
  obtain ⟨zv, ld, r4, rfl, hd, hD⟩ := abr hC
  obtain ⟨_, le, r5, rfl, he, hE⟩ := abr hD
  obtain ⟨rfl, hζ⟩ := require_run he
  obtain ⟨vv, lf, r6, rfl, hf, hF⟩ := abr hE
  obtain ⟨_, lg, r7, rfl, hg, hG⟩ := abr hF
  obtain ⟨rfl, _⟩ := require_run hg
  obtain ⟨rfl, rfl⟩ := pure_run hG
  obtain ⟨hla, hra, ea⟩ := roundsD_run 13 ha
  obtain ⟨hlb, hrb, eb⟩ := readFs_run 32 hb
  obtain ⟨hld, hrd, ed⟩ := grp_run 6 0 hd
  obtain ⟨hlf, hrf, ef⟩ := readFs_run 15 hf
  simp only [List.nil_append, List.append_nil] at *
  refine ⟨by simp [hla, hlb, hld, hlf], allRS_append hra (allRS_append hrb (allRS_append hrd hrf)), hζ, fun L ↦ ?_⟩
  have hrs : st.2 = List.ofFn fun r : Fin 13 ↦ l2Val (la ++ lb ++ ld ++ lf ++ L) (4 * r + 3) := by
    have := ea (lb ++ ld ++ lf ++ L); simpa [List.append_assoc] using this
  have hh : hv = List.ofFn fun c : Fin 32 ↦ l2Val (la ++ lb ++ ld ++ lf ++ L) (52 + c) := by
    rw [eb (ld ++ lf ++ L)]; congr 1; funext c
    rw [show (52 : ℕ) + c = la.length + c by omega]
    simp only [List.append_assoc]; exact (l2Val_app_r (a := la) (b := lb ++ (ld ++ (lf ++ L)))).symm
  have hzv : gv (k := 1) zv 0 = l2Val (la ++ lb ++ ld ++ lf ++ L) 85 := by
    rw [gv, ed (lf ++ L)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
      Option.getD_some, Fin.coe_cast, Fin.val_zero, zero_add]
    rw [show (85 : ℕ) = (la ++ lb).length + 1 by simp [hla, hlb],
      show la ++ lb ++ ld ++ lf ++ L = (la ++ lb) ++ (ld ++ (lf ++ L)) by simp [List.append_assoc],
      l2Val_app_r]
  have hvv : vv = List.ofFn fun u : Fin 15 ↦ l2Val (la ++ lb ++ ld ++ lf ++ L) (86 + u) := by
    rw [ef L]; congr 1; funext u
    rw [show (86 : ℕ) + u = (la ++ lb ++ ld).length + u by simp [hla, hlb, hld],
      show la ++ lb ++ ld ++ lf ++ L = (la ++ lb ++ ld) ++ (lf ++ L) by simp [List.append_assoc],
      l2Val_app_r]
  simp only [decBo, List.append_assoc] at hrs hh hzv hvv ⊢
  rw [hrs, hh, hzv, hvv]

theorem decodeL2 (b : Module.Basis (Fin 4) B32 E2) : DecodeL2 b := by
  intro w σ s v l bo γv rv ⟨l₁, l₃, l₄, l₅, hl, h1, h3, h4⟩
  subst hl
  obtain ⟨hl1, hr1, hadm, e1⟩ := innerD_run (s := s) (v := v) h1
  obtain ⟨hl3, hr3, e3⟩ := grp_run 4 95 h3
  obtain ⟨hl4, hr4, e4⟩ := kReads_run 256 h4
  have h134 : AllRS (l₁ ++ (l₃ ++ l₄)) := allRS_append hr1 (allRS_append hr3 hr4)
  have hlen : (l₁ ++ (l₃ ++ l₄)).length = 454 := by simp [hl1, hl3, hl4]
  refine ⟨fun k hk ↦ ?_, e1 _, hadm, ?_, ?_⟩
  · have hlt : k < (l₁ ++ (l₃ ++ l₄)).length := by omega
    rw [show l₁ ++ (l₃ ++ (l₄ ++ l₅)) = (l₁ ++ (l₃ ++ l₄)) ++ l₅ by simp [List.append_assoc],
      List.getElem?_append_left hlt]
    exact h134 k hlt
  · rw [e3 (l₄ ++ l₅), decGam]; congr 1; funext k
    rw [show (102 : ℕ) + k = l₁.length + (k + 1) by omega, l2Val_app_r]
  · rw [e4 l₅, decRv]; congr 1; funext k
    rw [show (198 : ℕ) + k = (l₁ ++ l₃).length + k by simp [hl1, hl3],
      show l₁ ++ (l₃ ++ (l₄ ++ l₅)) = (l₁ ++ l₃) ++ (l₄ ++ l₅) by simp [List.append_assoc], l2Val_app_r]

end Lvm6.Whir.PQ.BLD
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
section
namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

/-- Cells of the level-1 sample `o.s` (`160` `E2` values, two words each). -/
def bS : ℕ := 33600000
/-- Cells of the level-1 answers `o.v` (`80` `E2` values). -/
def bV : ℕ := 33601000
/-- Cells of the level-2 run's first `nL2` events (one `E2` value, two words, per event). -/
def bL2 : ℕ := 33602000
def nL2 : ℕ := 454

/-- **An event's value in a cell**: a read `x` or a sample `c` holds `e2OfE x` (resp. `e2OfE c`) at `a, a + 1`;
other events constrain nothing. -/
def EvCell (M : Mem) (a : ℕ) : Ev → Prop
  | .read x => rdE2 M a = e2OfE x
  | .sample c => rdE2 M a = e2OfE c
  | _ => True


structure BldIn (V2 : FinPQ Lvm6.Subfield32.Deployed.WtEB32 (2 ^ 17) 4 159) (M : Mem)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (ss : Fin (159 + 1) → E2) (v : List E2)
    (l2 : List Ev) : Prop where
  word : HoldsW M (Lvm6.X.wB6 2) 17 (0 + 4) (V2.word (cs.take (V2.i + 1)))
  smp : ∀ k : Fin (159 + 1), rdE2 M (bS + 2 * (k : ℕ)) = ss k
  ans : ∀ k < 80, rdE2 M (bV + 2 * k) = v.getD k 0
  evs : ∀ k < nL2, ∀ e, l2[k]? = some e → EvCell M (bL2 + 2 * k) e
end Lvm6.Whir.PQ.Rep
end
end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module MS =====
section

/-!
# CN-MATSF phase S: the sample rows

For each sample `l < 80` (`ξ = coinD`'s `ξ_l`, `α = d_{2l+1}`, `v_l`): the table `α^ℓ` (`ℓ < 16`) at `tA`; for
each point `k < 1024` the coefficient `c_k = w_k · Π_{k' ≠ k} (ξ − X_k') · Σ_ℓ α^ℓ G(xs k, ℓ)` at `tC + 2k`; then
for `j < 513` the row value `Σ_k X_k^j c_k − ξ^j v_l` at the staging (the coefficients are multiplied by `X_k`
in place).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset

/-- The `α`-power table. -/ def tA : ℕ := 1910300000
/-- The coefficients `c_k`. -/ def tC : ℕ := 1910300128
/-- Level 2's word. -/ def wB2 : ℕ := 301989888
/-- The points `X_k` (`mXK`). -/ def aX : ℕ := 1910000000
/-- The weights `w_k` (`mW`). -/ def aW : ℕ := 1910002048
/-- The columns `xs k` (`xsB`). -/ def aXs : ℕ := 1900000000
/-- The sample (`bS`). -/ def aS : ℕ := 33600000
/-- The answers (`bV`). -/ def aV : ℕ := 33601000
/-- The staging (`mStage`). -/ def aSt : ℕ := 1910004096

/-- `P := 1`; `tA[ℓ] := P`, `P := P·α` for `ℓ < 16`. -/
def sPow : Q := .seq (.cstE 28 1 0) (forQ 164 16 (.seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))))

variable {inp : ℕ → Word}

theorem cst_one : (⟨wK 1, wK 0⟩ : E2) = 1 := rfl

theorem sPow_spec (st : QS) :
    (∀ ℓ < 16, (evalQ inp sPow st).e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      ∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 32) → (evalQ inp sPow st).e a = st.e a := by
  rw [sPow, ev_seq, ev_cstE]
  have := forQ_spec (inp := inp) (r := 164) (n := 16)
    (b := .seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))) (by decide) (by decide) (by decide)
    (by decide)
    (fun j x ↦ x.e 28 = st.e 26 ^ j ∧ (∀ ℓ < j, x.e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      ∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 2 * j) → x.e a = st.e a)
    (fun _ _ _ _ h ↦ h) { st with e := Function.update st.e 28 ⟨wK 1, wK 0⟩ } ?_ ?_
  · obtain ⟨⟨-, h1, h2⟩, -⟩ := this
    exact ⟨h1, fun a h h' ↦ h2 a h (by omega)⟩
  · dsimp only
    exact ⟨by rw [Function.update_self, pow_zero]; exact cst_one, fun ℓ h ↦ absurd h (by omega),
      fun a h _ ↦ Function.update_of_ne h _ _⟩
  · rintro j hj x hx ⟨h1, h2, h3⟩
    unfold At
    rw [ev_seq, ev_seq]
    rw [adr_eval x (by decide) (by decide) (by decide) (by decide)]
    rw [stE_eval (a := 2 * j + tA) (by simp [hx, toWord_mul, toWord_add, tn (show 2 * j + tA < 2 ^ 64 by
      unfold tA; omega)]) (by unfold Zw tA; omega) (by unfold tA; omega)]
    have e26 : x.e 26 = st.e 26 := h3 26 (by decide) (by unfold tA; omega)
    rw [ev_mulE]
    dsimp only
    simp only [setIs_e]
    refine ⟨?_, fun ℓ hℓ ↦ ?_, fun a ha ha' ↦ ?_⟩
    · rw [Function.update_self, Function.update_of_ne (by unfold tA; omega), Function.update_of_ne
        (by unfold tA; omega), h1, e26, pow_succ]
    · rw [Function.update_of_ne (by unfold tA; omega)]
      by_cases e : ℓ = j
      · subst e; rw [show tA + 2 * ℓ = 2 * ℓ + tA by omega, Function.update_self, h1]
      · rw [Function.update_of_ne (by omega), h2 ℓ (by omega)]
    · rw [Function.update_of_ne ha, Function.update_of_ne (by omega), h3 a ha (by omega)]


/-- `out := Σ_{ℓ<32} tab[ℓ]·G(q, ℓ)`, `q` the column in index register `169`. -/
def sDot (tab : ℕ) : Q :=
  .seq (.cstE 34 0 0) (forQ 164 16 (.seq (adr2 170 wB2 32 169 2 164) (.seq (.ldE 36 170)
    (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36)))))))

/-- Lane `ℓ` of column `q` of level 2's word, as the machine reads it. -/
def Gw (inp : ℕ → Word) (q ℓ : ℕ) : E2 := inE inp (wB2 + 2 * (q * 16 + ℓ))

theorem cst_zero : (⟨wK 0, wK 0⟩ : E2) = 0 := rfl

theorem ev_stE (r d : ℕ) (st : QS) : evalQ inp (.stE r d) st = if Zw (st.i r).toNat ∧ (st.i r).toNat % 2 = 0 then
    { st with e := Function.update st.e (st.i r).toNat (st.e d) } else st := rfl

-- (tactic `qd` expanded in place at its uses)

theorem sDot_spec (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 31) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 17) :
    (evalQ inp (sDot tab) st).e 34 = ∑ ℓ ∈ range 16, Gw inp q ℓ * st.e (tab + 2 * ℓ) := by
  rw [sDot, ev_seq, ev_cstE]
  have hz := zw_lt htab.1
  have ht : ∀ ℓ < 16, Zw (tab + 2 * ℓ) := fun ℓ hℓ ↦ by unfold Zw at *; omega
  have := forQ_spec (inp := inp) (r := 164) (n := 16)
    (b := .seq (adr2 170 wB2 32 169 2 164) (.seq (.ldE 36 170)
      (.seq (adr 167 tab 2 164) (.seq (.ldE 38 167) (.seq (.mulE 36 36 38) (.addE 34 34 36))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j x ↦ x.e 34 = ∑ ℓ ∈ range j, Gw inp q ℓ * st.e (tab + 2 * ℓ) ∧ x.i 169 = toWord q ∧
      ∀ ℓ < 16, x.e (tab + 2 * ℓ) = st.e (tab + 2 * ℓ))
    (fun _ _ _ _ h ↦ ⟨h.1, by simp only [setIs_i]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact h.2.1, h.2.2⟩)
    { st with e := Function.update st.e 34 ⟨wK 0, wK 0⟩ } ?_ ?_
  · exact this.1.1
  · dsimp only
    refine ⟨by rw [Function.update_self, sum_range_zero]; exact cst_zero, hq, fun ℓ hℓ ↦ ?_⟩
    rw [Function.update_of_ne (by omega)]
  · rintro j hj x hx ⟨h1, h2, h3⟩
    have a1 : 32 * q + wB2 + 2 * j < 2 ^ 64 := by unfold wB2; omega
    have a2 : 2 * j + tab < 2 ^ 64 := by omega
    have hz2 : Zw (2 * j + tab) := by rw [show 2 * j + tab = tab + 2 * j by omega]; exact ht j hj
    refine sq (F_adr2 x h2 hx (d := 170) (base := wB2) (m1 := 32) (m2 := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldE y1 36 170 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    have hx2 : y2.i 164 = toWord j := by rw [i2, f1 164 (by decide) (by decide) (by decide)]; exact hx
    refine sq (F_adr y2 hx2 (d := 167) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y3 ⟨e3, i3, f3⟩ ↦ ?_
    refine sq (F_ldE y3 38 167 i3 a2) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
    refine sq (F_mulE y4 36 36 38) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_addE y5 34 34 36) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have fr : ∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y6.e c = x.e c := fun c h1 h2 h3 ↦ by
      rw [f6 c h1, f5 c h2, f4 c h3, e3, f2 c h2, e1]
    have hg : Gd (32 * q + wB2 + 2 * j) := by unfold Gd wB2; omega
    have v2 : y2.e 36 = Gw inp q j := by
      rw [e2, ldv_inp hg (by unfold Zw wB2; omega) (by unfold Zw wB2; omega), Gw,
        show wB2 + 2 * (q * 16 + j) = 32 * q + wB2 + 2 * j by ring]
    have v4 : y4.e 38 = st.e (tab + 2 * j) := by
      rw [e4, ldv_zone hz2 (by omega), e3, f2 _ (by omega), e1, show 2 * j + tab = tab + 2 * j by omega, h3 j hj]
    refine ⟨?_, ?_, fun ℓ hℓ ↦ ?_⟩
    · rw [e6, f5 34 (by decide), e5, f4 34 (by decide), f4 36 (by decide), v4, e3, f2 34 (by decide), v2, e1, h1,
        sum_range_succ]
    · rw [i6, i5, i4, f3 169 (by decide) (by decide) (by decide), i2, f1 169 (by decide) (by decide) (by decide)]
      exact h2
    · have := ht ℓ hℓ
      have := zw_lt this
      rw [fr _ (by omega) (by omega) (by omega), h3 ℓ hℓ]


/-! ## The coin `ξ_l`, `α_l` -/

/-- `ξ_l` (`ω` when `d_{2l}` is in the base field). -/
def sXi : Q := .seq (adr 166 aS 4 160) (.seq (.ldE 24 166) (.seq (.imI 165 24) (.ite 165 (.setI 173 0) (.cstE 24 0 1))))

/-- `α_l`. -/
def sAl : Q := .seq (adr 166 (aS + 2) 4 160) (.ldE 26 166)

/-- The machine's `ξ_l`. -/
def xiM (inp : ℕ → Word) (l : ℕ) : E2 := if (inE inp (aS + 4 * l)).im ≠ 0 then inE inp (aS + 4 * l) else ⟨wK 0, wK 1⟩

theorem im_bits {x : E2} : x.im.toBitVec = 0 ↔ x.im = 0 := by
  constructor
  · intro h; rw [← wK_inj' x.im, h]; rfl
  · intro h; rw [h]; rfl

theorem sXi_spec (x : QS) {l : ℕ} (hl : l < 80) (hx : x.i 160 = toWord l) :
    At (fun y ↦ y.e 24 = xiM inp l ∧ (∀ c, c ≠ 24 → y.e c = x.e c) ∧
      ∀ r, r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sXi x) := by
  have a1 : 4 * l + aS < 2 ^ 64 := by unfold aS; omega
  unfold sXi
  refine sq (F_adr x hx (d := 166) (base := aS) (m := 4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 24 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_imI y2 165 24) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  have v : y2.e 24 = inE inp (aS + 4 * l) := by
    rw [e2, ldv_inp (by unfold Gd aS; omega) (by unfold Zw aS; omega) (by unfold Zw aS; omega),
      show 4 * l + aS = aS + 4 * l by omega]
  refine F_ite (fun h ↦ sq1 (F_setI y3 173 0) fun y4 ⟨e4, i4, f4⟩ ↦ ?_)
    fun h ↦ sq1 (F_cstE y3 24 0 1) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  · rw [i3, ne_eq, im_bits, v] at h
    refine ⟨by rw [e4, e3, v, xiM, if_pos h], fun c hc ↦ ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [e4, e3, f2 c hc, e1]
    · rw [f4 r h3, f3 r h1, i2, f1 r h2 h3 h4]
  · rw [i3, im_bits, v] at h
    refine ⟨by rw [e4, xiM, if_neg (not_not.2 h)], fun c hc ↦ ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [f4 c hc, e3, f2 c hc, e1]
    · rw [i4, f3 r h1, i2, f1 r h2 h3 h4]

theorem sAl_spec (x : QS) {l : ℕ} (hl : l < 80) (hx : x.i 160 = toWord l) :
    At (fun y ↦ y.e 26 = inE inp (aS + 2 * (2 * l + 1)) ∧ (∀ c, c ≠ 26 → y.e c = x.e c) ∧
      ∀ r, r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sAl x) := by
  have a1 : 4 * l + (aS + 2) < 2 ^ 64 := by unfold aS; omega
  unfold sAl
  refine sq (F_adr x hx (d := 166) (base := aS + 2) (m := 4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq1 (F_ldE y1 26 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine ⟨?_, fun c hc ↦ by rw [f2 c hc, e1], fun r h1 h2 h3 ↦ by rw [i2, f1 r h1 h2 h3]⟩
  rw [e2, ldv_inp (by unfold Gd aS; omega) (by unfold Zw aS; omega) (by unfold Zw aS; omega),
    show 4 * l + (aS + 2) = aS + 2 * (2 * l + 1) by ring]

/-! ## The product `Π_{k' ≠ k} (ξ − X_k')` -/

/-- `X_k` as the machine reads it. -/
def XK (inp : ℕ → Word) (k : ℕ) : E2 := ⟨wK (inp (aX + k)), 0⟩

/-- `c := c · Π_{k' ≠ k} (ξ + X_k')` (`k` in `161`, `ξ` in `24`, `c` in `30`). -/
def sPr : Q := forQ 162 1024 (.seq (adr 166 aX 1 162) (.seq (.ldK 32 166) (.seq (.addE 32 32 24)
  (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))

theorem prod_step (f : ℕ → E2) (k j : ℕ) : ∏ k' ∈ (range (j + 1)).erase k, f k' =
    if j = k then ∏ k' ∈ (range j).erase k, f k' else f j * ∏ k' ∈ (range j).erase k, f k' := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h, prod_insert (by simp)]

theorem xor_ne {k j : ℕ} (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) : (XOp.xor.eval (toWord k) (toWord j) = 0) ↔ k = j :=
  xor_toWord_eq hk hj

theorem sPr_spec (x : QS) {k : ℕ} (hk : k < 1024) (hx : x.i 161 = toWord k) :
    (evalQ inp sPr x).e 30 = x.e 30 * ∏ k' ∈ (range 1024).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → (evalQ inp sPr x).e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → (evalQ inp sPr x).i r = x.i r := by
  unfold sPr
  have := forQ_spec (inp := inp) (r := 162) (n := 1024) (b := .seq (adr 166 aX 1 162) (.seq (.ldK 32 166)
    (.seq (.addE 32 32 24) (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = x.e 30 * ∏ k' ∈ (range j).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → y.e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1, h2, h3⟩
    have a1 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    refine sq (F_adr y hy (d := 166) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldK y1 32 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    refine sq (F_addE y2 32 32 24) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    refine sq (F_opI y3 .xor 165 161 162 (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    have v3 : y3.e 32 = x.e 24 + XK inp j := by
      rw [e3, f2 24 (by decide), e1, h2 24 (by decide) (by decide), e2,
        ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), XK, add_comm, show 1 * j + aX = aX + j by omega]
    have hf : y4.i 165 = XOp.xor.eval (toWord k) (toWord j) := by
      rw [i4, i3, i2, f1 161 (by decide) (by decide) (by decide), h3 161 (by decide) (by decide) (by decide)
        (by decide) (by decide), hx, f1 162 (by decide) (by decide) (by decide), hy]
    have fe : ∀ c, c ≠ 30 → c ≠ 32 → y4.e c = x.e c := fun c c1 c2 ↦ by
      rw [e4, f3 c c2, f2 c c2, e1, h2 c c1 c2]
    have fi : ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y4.i r = x.i r := fun r r1 r2 r3 r4 r5 ↦ by
      rw [f4 r r2, i3, i2, f1 r r3 r4 r5, h3 r r1 r2 r3 r4 r5]
    have y30 : y4.e 30 = y.e 30 := by rw [e4, f3 30 (by decide), f2 30 (by decide), e1]
    refine F_ite (fun h ↦ sq1 (F_mulE y4 30 30 32) fun y5 ⟨i5, e5, f5⟩ ↦ ?_)
      fun h ↦ sq1 (F_setI y4 173 0) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
    · rw [hf, ne_eq, xor_ne (by omega) (by omega)] at h
      refine ⟨?_, fun c c1 c2 ↦ by rw [f5 c c1, fe c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
        rw [i5, fi r r1 r2 r3 r4 r5]⟩
      rw [e5, y30, h1, prod_step, if_neg (Ne.symm h), e4, v3]; ring
    · rw [hf, xor_ne (by omega) (by omega)] at h
      refine ⟨?_, fun c c1 c2 ↦ by rw [e5, fe c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
        rw [f5 r r4, fi r r1 r2 r3 r4 r5]⟩
      rw [e5, y30, h1, prod_step, if_pos h.symm]


theorem sDotA (st : QS) {tab q : ℕ} (htab : Zw tab ∧ Zw (tab + 31) ∧ tab % 2 = 0)
    (hq : st.i 169 = toWord q) (hq' : q < 2 ^ 17) :
    At (fun y ↦ y.e 34 = ∑ ℓ ∈ range 16, Gw inp q ℓ * st.e (tab + 2 * ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = st.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = st.i r) (evalQ inp (sDot tab) st) :=
  ⟨sDot_spec st htab hq hq', fun c h1 h2 h3 ↦ e_of_wrE _ _
      (by simp [sDot, forQ, adr, adr2, inc, wrE, Ne.symm h1, Ne.symm h2, Ne.symm h3])
      (Or.inr (by simp [sDot, forQ, adr, adr2, inc, hasSt])),
    fun r h1 h2 h3 h4 h5 ↦ i_of_wrI _ _ (by simp [sDot, forQ, adr, adr2, inc, wrI, Ne.symm h1, Ne.symm h2,
      Ne.symm h3, Ne.symm h4, Ne.symm h5])⟩

theorem sPrA (x : QS) {k : ℕ} (hk : k < 1024) (hx : x.i 161 = toWord k) :
    At (fun y ↦ y.e 30 = x.e 30 * ∏ k' ∈ (range 1024).erase k, (x.e 24 + XK inp k') ∧
      (∀ c, c ≠ 30 → c ≠ 32 → y.e c = x.e c) ∧
      ∀ r, r ≠ 162 → r ≠ 165 → r ≠ 166 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sPr x) :=
  sPr_spec x hk hx

/-! ## The coefficients `c_k` -/

/-- `w_k` as the machine reads it. -/
def WK (inp : ℕ → Word) (k : ℕ) : E2 := ⟨wK (inp (aW + k)), 0⟩

/-- `xs k` as the machine reads it. -/
def QK (inp : ℕ → Word) (k : ℕ) : ℕ := (inp (aXs + k)).toNat

/-- The machine's `c_k`. -/
def cS (inp : ℕ → Word) (ξ α : E2) (k : ℕ) : E2 :=
  WK inp k * (∏ k' ∈ (range 1024).erase k, (ξ + XK inp k')) * ∑ ℓ ∈ range 16, Gw inp (QK inp k) ℓ * α ^ ℓ

/-- `tC[k] := c_k` for `k < 1024`. -/
def sCk : Q := forQ 161 1024 (.seq (adr 166 aW 1 161) (.seq (.ldK 30 166) (.seq sPr (.seq (adr 166 aXs 1 161)
  (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34) (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))

theorem sCk_spec (x : QS) {α : E2} (hq : ∀ k < 1024, QK inp k < 2 ^ 17) (htA : ∀ ℓ < 16, x.e (tA + 2 * ℓ) = α ^ ℓ) :
    (∀ k < 1024, (evalQ inp sCk x).e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      ∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → (evalQ inp sCk x).e c = x.e c := by
  unfold sCk
  have := forQ_spec (inp := inp) (r := 161) (n := 1024) (b := .seq (adr 166 aW 1 161) (.seq (.ldK 30 166)
    (.seq sPr (.seq (adr 166 aXs 1 161) (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34)
    (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))
    (by simp [wrI, adr, sPr, forQ, inc, sDot, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, y.e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      ∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = x.e c)
    (fun j y w1 w2 h ↦ h) x ⟨fun k hk ↦ absurd hk (by omega), fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1, h2⟩
    have a1 : 1 * j + aW < 2 ^ 64 := by unfold aW; omega
    refine sq (F_adr y hy (d := 166) (base := aW) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldK y1 30 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    have hy2 : y2.i 161 = toWord j := by rw [i2, f1 161 (by decide) (by decide) (by decide), hy]
    refine sq (sPrA y2 hj hy2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
    have hy3 : y3.i 161 = toWord j := by
      rw [g3 161 (by decide) (by decide) (by decide) (by decide) (by decide), hy2]
    have a2 : 1 * j + aXs < 2 ^ 64 := by unfold aXs; omega
    refine sq (F_adr y3 hy3 (d := 166) (base := aXs) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldI y4 169 166 i4 a2) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
    have hq5 : y5.i 169 = toWord (QK inp j) := by
      rw [i5, ldw_inp (by unfold Gd aXs; omega) (by unfold Zw aXs; omega), QK, show 1 * j + aXs = aXs + j by omega,
        toWord_toNat]
    have hz : Zw tA ∧ Zw (tA + 31) ∧ tA % 2 = 0 := by unfold Zw tA; omega
    refine sq (sDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6, f6, g6⟩ ↦ ?_
    refine sq (F_mulE y6 30 30 34) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    have hy7 : y7.i 161 = toWord j := by
      rw [i7, g6 161 (by decide) (by decide) (by decide) (by decide) (by decide), f5 161 (by decide),
        f4 161 (by decide) (by decide) (by decide), hy3]
    have a3 : 2 * j + tC < 2 ^ 64 := by unfold tC; omega
    refine sq (F_adr y7 hy7 (d := 166) (base := tC) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y8 ⟨e8, i8, f8⟩ ↦ ?_
    refine sq1 (F_stE y8 166 30 i8 a3 (by unfold Zw tC; omega) (by unfold tC; omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
    -- the frame of `y7` against `y`
    have fr : ∀ c, c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y7.e c = y.e c := fun c c1 c2 c3 c4 c5 ↦ by
      rw [f7 c c1, f6 c c3 c4 c5, e5, e4, f3 c c1 c2, f2 c c1, e1]
    have hA : ∀ ℓ < 16, y5.e (tA + 2 * ℓ) = α ^ ℓ := fun ℓ hℓ ↦ by
      have : tA + 2 * ℓ < tC := by unfold tA tC; omega
      rw [e5, e4, f3 _ (by unfold tA; omega) (by unfold tA; omega), f2 _ (by unfold tA; omega), e1,
        h2 _ this (by unfold tA; omega) (by unfold tA; omega) (by unfold tA; omega) (by unfold tA; omega)
        (by unfold tA; omega), htA ℓ hℓ]
    have s6 : y6.e 34 = ∑ ℓ ∈ range 16, Gw inp (QK inp j) ℓ * α ^ ℓ := by
      rw [e6]; exact sum_congr rfl fun ℓ hℓ ↦ by rw [hA ℓ (mem_range.1 hℓ)]
    have w2 : y2.e 30 = WK inp j := by
      rw [e2, ldk_inp (by unfold Gd aW; omega) (by unfold Zw aW; omega), WK, show 1 * j + aW = aW + j by omega]
    have x2 : y2.e 24 = x.e 24 := by
      rw [f2 24 (by decide), e1, h2 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    have v7 : y7.e 30 = cS inp (x.e 24) α j := by
      rw [e7, f6 30 (by decide) (by decide) (by decide), s6, e5, e4, e3, w2, x2, cS]
    refine ⟨fun k hk ↦ ?_, fun c c0 c1 c2 c3 c4 c5 ↦ ?_⟩
    · rw [show tC + 2 * k = 2 * k + tC by omega]
      by_cases e : k = j
      · subst e; rw [e9, e8, v7]
      · rw [f9 _ (by omega), e8, fr _ (by unfold tC; omega) (by unfold tC; omega) (by unfold tC; omega)
          (by unfold tC; omega) (by unfold tC; omega), show 2 * k + tC = tC + 2 * k by omega, h1 k (by omega)]
    · rw [f9 _ (by omega), e8, fr c c1 c2 c3 c4 c5, h2 c c0 c1 c2 c3 c4 c5]


/-! ## The rows -/

/-- `acc += Σ_k T_k`, `T_k := T_k · X_k` (`T_k` at `tC + 2k`, `acc` in `40`). -/
def sAcc : Q := forQ 161 1024 (.seq (adr 166 tC 2 161) (.seq (.ldE 44 166) (.seq (.addE 40 40 44)
  (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))

theorem sAcc_spec (x : QS) (f : ℕ → E2) (hf : ∀ k < 1024, x.e (tC + 2 * k) = f k) :
    At (fun y ↦ y.e 40 = x.e 40 + ∑ k ∈ range 1024, f k ∧ (∀ k < 1024, y.e (tC + 2 * k) = f k * XK inp k) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 166 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sAcc x) := by
  unfold sAcc
  have := forQ_spec (inp := inp) (r := 161) (n := 1024) (b := .seq (adr 166 tC 2 161) (.seq (.ldE 44 166)
    (.seq (.addE 40 40 44) (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = x.e 40 + ∑ k ∈ range j, f k ∧
      (∀ k < 1024, y.e (tC + 2 * k) = if k < j then f k * XK inp k else f k) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 166 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h4 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp, fun k hk ↦ by rw [if_neg (by omega), hf k hk], fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := this
    exact ⟨h1, fun k hk ↦ by rw [h2 k hk, if_pos hk], h3, h4⟩
  · rintro j hj y hy ⟨h1, h2, h3, h4⟩
    have a1 : 2 * j + tC < 2 ^ 64 := by unfold tC; omega
    have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    have hz : Zw (2 * j + tC) := by unfold Zw tC; omega
    refine sq (F_adr y hy (d := 166) (base := tC) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1, i1, f1⟩ ↦ ?_
    refine sq (F_ldE y1 44 166 i1 a1) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have hy3 : y3.i 161 = toWord j := by rw [i3, i2, f1 161 (by decide) (by decide) (by decide), hy]
    refine sq (F_adr y3 hy3 (d := 167) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldK y4 46 167 i4 a2) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq (F_mulE y5 44 44 46) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have hy6 : y6.i 166 = toWord (2 * j + tC) := by
      rw [i6, i5, f4 166 (by decide) (by decide) (by decide), i3, i2, i1]
    refine sq1 (F_stE y6 166 44 hy6 a1 hz (by unfold tC; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    have v2 : y2.e 44 = f j := by
      rw [e2, ldv_zone hz (by unfold tC; omega), e1, show 2 * j + tC = tC + 2 * j by omega, h2 j hj, if_neg (by omega)]
    have v6 : y6.e 44 = f j * XK inp j := by
      rw [e6, f5 44 (by decide), e5, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), e4, f3 44 (by decide),
        v2, XK, show 1 * j + aX = aX + j by omega]
    have fr : ∀ c, c ≠ 40 → c ≠ 44 → c ≠ 46 → y6.e c = y.e c := fun c c1 c2 c3 ↦ by
      rw [f6 c c2, f5 c c3, e4, f3 c c1, f2 c c2, e1]
    refine ⟨?_, fun k hk ↦ ?_, fun c c0 c1 c2 c3 ↦ ?_, fun r r1 r2 r3 r4 r5 ↦ ?_⟩
    · rw [f7 40 (by unfold tC; omega), f6 40 (by decide), f5 40 (by decide), e4, e3, f2 40 (by decide), e1, h1, v2,
        sum_range_succ, add_assoc]
    · rw [show tC + 2 * k = 2 * k + tC by omega]
      by_cases e : k = j
      · subst e; rw [e7, v6, if_pos (by omega)]
      · rw [f7 _ (by omega), fr _ (by unfold tC; omega) (by unfold tC; omega) (by unfold tC; omega),
          show 2 * k + tC = tC + 2 * k by omega, h2 k hk]
        by_cases e' : k < j
        · rw [if_pos e', if_pos (by omega)]
        · rw [if_neg e', if_neg (by omega)]
    · rw [f7 _ (by omega), fr c c1 c2 c3, h3 c c0 c1 c2 c3]
    · rw [i7, i6, i5, f4 r r3 r4 r5, i3, i2, f1 r r2 r4 r5, h4 r r1 r2 r3 r4 r5]

/-- The machine's row value `j` of a sample. -/
def RS (inp : ℕ → Word) (ξ α v : E2) (j : ℕ) : E2 := ∑ k ∈ range 1024, XK inp k ^ j * cS inp ξ α k + ξ ^ j * v

/-- The rows `j < 513` of sample `l` (`160`) at the staging. -/
def sRow : Q := forQ 163 513 (.seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
  (.seq (adr2 168 aSt 1026 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))

/-- Row `l`'s cells. -/
def InRow (l c : ℕ) : Prop := aSt + 1026 * l ≤ c ∧ c < aSt + 1026 * l + 1026

theorem sRow_spec (x : QS) {l : ℕ} {α : E2} (hl : l < 80) (hx : x.i 160 = toWord l)
    (hc : ∀ k < 1024, x.e (tC + 2 * k) = cS inp (x.e 24) α k) :
    At (fun y ↦ (∀ j < 513, y.e (aSt + 2 * (513 * l + j)) = RS inp (x.e 24) α (x.e 42) j) ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ InRow l c → y.e c = x.e c) ∧
      y.i 160 = x.i 160) (evalQ inp sRow x) := by
  unfold sRow
  have := forQ_spec (inp := inp) (r := 163) (n := 513) (b := .seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
    (.seq (adr2 168 aSt 1026 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))
    (by simp [wrI, sAcc, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 1024, y.e (tC + 2 * k) = XK inp k ^ j * cS inp (x.e 24) α k) ∧
      y.e 42 = x.e 24 ^ j * x.e 42 ∧
      (∀ j' < j, y.e (aSt + 2 * (513 * l + j')) = RS inp (x.e 24) α (x.e 42) j') ∧
      (∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ InRow l c → y.e c = x.e c) ∧
      y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun k hk ↦ by rw [pow_zero, one_mul, hc k hk], by rw [pow_zero, one_mul], fun j h ↦ absurd h (by omega),
      fun _ _ _ _ _ _ _ ↦ rfl, rfl⟩ ?_
  · obtain ⟨⟨-, -, h3, h4, h5⟩, -⟩ := this
    exact ⟨h3, h4, h5⟩
  · rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
    have x24 : y.e 24 = x.e 24 := h4 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold InRow aSt; omega)
    refine sq (F_cstE y 40 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
    refine sq (sAcc_spec y1 (fun k ↦ XK inp k ^ j * cS inp (x.e 24) α k) fun k hk ↦ by
      rw [f1 _ (by unfold tC; omega), h1 k hk]) fun y2 ⟨e2, g2, f2, k2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 42) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have hl3 : y3.i 160 = toWord l := by
      rw [i3, k2 160 (by decide) (by decide) (by decide) (by decide) (by decide), i1, h5, hx]
    have hj3 : y3.i 163 = toWord j := by
      rw [i3, k2 163 (by decide) (by decide) (by decide) (by decide) (by decide), i1, hy]
    have a1 : 1026 * l + aSt + 2 * j < 2 ^ 64 := by unfold aSt; omega
    refine sq (F_adr2 y3 hl3 hj3 (d := 168) (base := aSt) (m1 := 1026) (m2 := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_stE y4 168 40 i4 a1 (by unfold Zw aSt; omega) (by unfold aSt; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 42 42 24) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    have r1 : ¬ InRow l (1026 * l + aSt + 2 * j) → False := fun h ↦ h (by unfold InRow aSt; omega)
    have v40 : y4.e 40 = RS inp (x.e 24) α (x.e 42) j := by
      rw [e4, e3, e2, e1, f2 42 (by unfold tC; omega) (by decide) (by decide) (by decide), f1 42 (by decide), h2,
        cst_zero, zero_add, RS]
    have fr : ∀ c, c < tC → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → c ≠ 1026 * l + aSt + 2 * j → y6.e c = y.e c :=
      fun c c0 c1 c2 c3 c4 c5 ↦ by
        rw [f6 c c2, f5 c c5, e4, f3 c c1, f2 c c0 c1 c3 c4, f1 c c1]
    refine ⟨fun k hk ↦ ?_, ?_, fun j' hj' ↦ ?_, fun c c0 c1 c2 c3 c4 c5 ↦ ?_, ?_⟩
    · have : tC + 2 * k ≠ 1026 * l + aSt + 2 * j := by unfold tC aSt; omega
      rw [f6 _ (by unfold tC; omega), f5 _ this, e4, f3 _ (by unfold tC; omega), g2 k hk, pow_succ]; ring
    · rw [e6, f5 42 (by unfold aSt; omega), f5 24 (by unfold aSt; omega), e4, f3 42 (by decide), f3 24 (by decide),
        f2 42 (by unfold tC; omega) (by decide) (by decide) (by decide),
        f2 24 (by unfold tC; omega) (by decide) (by decide) (by decide), f1 42 (by decide), f1 24 (by decide), h2,
        x24, pow_succ]; ring
    · rw [f6 _ (by unfold aSt; omega)]
      by_cases e : j' = j
      · subst e; rw [show aSt + 2 * (513 * l + j') = 1026 * l + aSt + 2 * j' by ring, e5, v40]
      · rw [f5 _ (by omega), e4, f3 _ (by unfold aSt; omega),
          f2 _ (by unfold aSt tC; omega) (by unfold aSt; omega) (by unfold aSt; omega) (by unfold aSt; omega),
          f1 _ (by unfold aSt; omega), h3 j' (by omega)]
    · rw [fr c c0 c1 c2 c3 c4 (fun e ↦ c5 (e ▸ by unfold InRow aSt; omega)), h4 c c0 c1 c2 c3 c4 c5]
    · rw [i6, i5, f4 160 (by decide) (by decide) (by decide), i3, k2 160 (by decide) (by decide) (by decide)
        (by decide) (by decide), i1, h5]


/-! ## A sample, and all samples -/

theorem sPowA (st : QS) :
    At (fun y ↦ (∀ ℓ < 16, y.e (tA + 2 * ℓ) = st.e 26 ^ ℓ) ∧
      (∀ a, a ≠ 28 → ¬ (tA ≤ a ∧ a < tA + 32) → y.e a = st.e a) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 174 → y.i r = st.i r) (evalQ inp sPow st) :=
  ⟨(sPow_spec st).1, (sPow_spec st).2, fun r h1 h2 h3 ↦ i_of_wrI _ _
    (by simp [sPow, forQ, adr, inc, wrI, Ne.symm h1, Ne.symm h2, Ne.symm h3])⟩

theorem sCkA (x : QS) {α : E2} (hq : ∀ k < 1024, QK inp k < 2 ^ 17) (htA : ∀ ℓ < 16, x.e (tA + 2 * ℓ) = α ^ ℓ) :
    At (fun y ↦ (∀ k < 1024, y.e (tC + 2 * k) = cS inp (x.e 24) α k) ∧
      (∀ c, c < tC → c ≠ 30 → c ≠ 32 → c ≠ 34 → c ≠ 36 → c ≠ 38 → y.e c = x.e c) ∧ y.i 160 = x.i 160)
      (evalQ inp sCk x) :=
  ⟨(sCk_spec x hq htA).1, (sCk_spec x hq htA).2, i_of_wrI _ _ (by decide)⟩

/-- One sample's rows. -/
def sOne : Q := .seq sXi (.seq sAl (.seq sPow (.seq sCk (.seq (adr 166 aV 2 160) (.seq (.ldE 42 166) sRow)))))

/-- The machine's row `j` of sample `l`. -/
def RSl (inp : ℕ → Word) (l j : ℕ) : E2 :=
  RS inp (xiM inp l) (inE inp (aS + 2 * (2 * l + 1))) (inE inp (aV + 2 * l)) j

theorem sOne_spec (x : QS) {l : ℕ} (hl : l < 80) (hx : x.i 160 = toWord l) (hq : ∀ k < 1024, QK inp k < 2 ^ 17) :
    At (fun y ↦ (∀ j < 513, y.e (aSt + 2 * (513 * l + j)) = RSl inp l j) ∧
      (∀ c, 64 ≤ c → c < tA → ¬ InRow l c → y.e c = x.e c) ∧ y.i 160 = x.i 160) (evalQ inp sOne x) := by
  unfold sOne
  refine sq (sXi_spec x hl hx) fun y1 ⟨e1, f1, g1⟩ ↦ ?_
  have h1 : y1.i 160 = toWord l := by rw [g1 160 (by decide) (by decide) (by decide) (by decide), hx]
  refine sq (sAl_spec y1 hl h1) fun y2 ⟨e2, f2, g2⟩ ↦ ?_
  refine sq (sPowA y2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  refine sq (sCkA y3 hq e3) fun y4 ⟨e4, f4, g4⟩ ↦ ?_
  have h4 : y4.i 160 = toWord l := by
    rw [g4, g3 160 (by decide) (by decide) (by decide), g2 160 (by decide) (by decide) (by decide), h1]
  have a1 : 2 * l + aV < 2 ^ 64 := by unfold aV; omega
  refine sq (F_adr y4 h4 (d := 166) (base := aV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 42 166 i5 a1) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  have h6 : y6.i 160 = toWord l := by rw [i6, f5 160 (by decide) (by decide) (by decide), h4]
  have x6 : y6.e 24 = xiM inp l := by
    rw [f6 24 (by decide), e5, f4 24 (by unfold tC; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide), f3 24 (by decide) (by unfold tA; omega), f2 24 (by decide), e1]
  have c6 : ∀ k < 1024, y6.e (tC + 2 * k) = cS inp (y6.e 24) (y2.e 26) k := fun k hk ↦ by
    rw [f6 _ (by unfold tC; omega), e5, e4 k hk, x6, f3 24 (by decide) (by unfold tA; omega),
      f2 24 (by decide), e1]
  refine sq1 (sRow_spec y6 hl h6 c6) fun y7 ⟨e7, f7, g7⟩ ↦ ?_
  have v6 : y6.e 42 = inE inp (aV + 2 * l) := by
    rw [e6, ldv_inp (by unfold Gd aV; omega) (by unfold Zw aV; omega) (by unfold Zw aV; omega),
      show 2 * l + aV = aV + 2 * l by omega]
  refine ⟨fun j hj ↦ by rw [e7 j hj, x6, e2, v6]; rfl, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · have t1 : c < tC := by unfold tA tC at *; omega
    rw [f7 c t1 (by omega) (by omega) (by omega) (by omega) c2, f6 c (by omega), e5,
      f4 c t1 (by omega) (by omega) (by omega) (by omega) (by omega), f3 c (by omega) (by omega), f2 c (by omega),
      f1 c (by omega)]
  · rw [g7, h6, hx]

/-- **Phase S**: the `80 × 513` sample rows. -/
def sPh : Q := forQ 160 80 sOne

theorem sPh_spec (x : QS) (hq : ∀ k < 1024, QK inp k < 2 ^ 17) :
    (∀ l < 80, ∀ j < 513, (evalQ inp sPh x).e (aSt + 2 * (513 * l + j)) = RSl inp l j) ∧
      ∀ c, 64 ≤ c → c < tA → ¬ (aSt ≤ c ∧ c < aSt + 1026 * 80) → (evalQ inp sPh x).e c = x.e c := by
  unfold sPh
  have := forQ_spec (inp := inp) (r := 160) (n := 80) (b := sOne) (by decide) (by decide) (by decide) (by decide)
    (fun l y ↦ (∀ r < l, ∀ j < 513, y.e (aSt + 2 * (513 * r + j)) = RSl inp r j) ∧
      ∀ c, 64 ≤ c → c < tA → ¬ (aSt ≤ c ∧ c < aSt + 1026 * l) → y.e c = x.e c)
    (fun _ _ _ _ h ↦ h) x ⟨fun r h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1, h2⟩, -⟩ := this
    exact ⟨h1, h2⟩
  · rintro l hl y hy ⟨h1, h2⟩
    refine sq1 (sOne_spec y hl hy hq) fun z ⟨e1, f1, _⟩ ↦ ⟨fun r hr j hj ↦ ?_, fun c c0 c1 c2 ↦ ?_⟩
    · by_cases e : r = l
      · subst e; exact e1 j hj
      · rw [f1 _ (by unfold aSt; omega) (by unfold aSt tA; omega) (by unfold InRow; omega), h1 r (by omega) j hj]
    · rw [f1 c c0 c1 (by unfold InRow; omega), h2 c c0 c1 (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module MF =====
section

/-!
# CN-MATSF phase F: the fold coefficients

The `16`-coefficient step `t'_m = t_{m−1} + c·t_m + t_15·M_m` (`sSt`): with `M = N`'s coefficients it is
`((X − c)·t) mod N` (`mulXsub_mod`), with `M = 0` it is `(X + c)·t` below degree `16`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- An array of `16` `E2` cells at `ta` holds `t`. -/
def Arr (y : QS) (ta : ℕ) (t : ℕ → E2) : Prop := ∀ m < 16, y.e (ta + 2 * m) = t m

/-- An array zone: `32` cells inside SF's scratch, even. -/
def AZ (ta : ℕ) : Prop := 1910300000 ≤ ta ∧ ta + 32 ≤ 2100000000 ∧ ta % 2 = 0

/-- The step's value. -/
def stv (c : E2) (t M : ℕ → E2) (m : ℕ) : E2 := (if m = 0 then 0 else t (m - 1)) + c * t m + t 15 * M m

/-- `ta := step(ta)` with `c` in `48`, `M` at `tm`. -/
def sSt (ta tm : ℕ) : Q :=
  .seq (.setI 170 (toWord (ta + 30))) (.seq (.ldE 50 170) (.seq (.cstE 52 0 0)
  (forQ 164 16 (.seq (adr 170 ta 2 164) (.seq (.ldE 54 170) (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52)
    (.seq (adr 167 tm 2 164) (.seq (.ldE 52 167) (.seq (.mulE 52 52 50) (.seq (.addE 56 56 52)
    (.seq (.stE 170 56) (.movE 52 54)))))))))))))

theorem az_zw {ta m : ℕ} (h : AZ ta) (hm : m < 16) : Zw (ta + 2 * m) ∧ (ta + 2 * m) % 2 = 0 ∧ ta + 2 * m < 2 ^ 64 := by
  unfold AZ at h; unfold Zw; omega

theorem sSt_spec (x : QS) {ta tm : ℕ} {t M : ℕ → E2} (hta : AZ ta) (htm : AZ tm)
    (hd : ta + 32 ≤ tm ∨ tm + 32 ≤ ta) (ht : Arr x ta t) (hM : Arr x tm M) :
    At (fun y ↦ Arr y ta (stv (x.e 48) t M) ∧
      (∀ c, c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sSt ta tm) x) := by
  unfold sSt
  have hA := hta; have hB := htm
  unfold AZ at hA hB
  obtain ⟨z15, -, a15⟩ := az_zw hta (show 15 < 16 by omega)
  refine sq (F_setI x 170 (toWord (ta + 30))) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 50 170 i1 (by unfold AZ at hta; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have v2 : y2.e 50 = t 15 := by rw [e2, ldv_zone (by simpa using z15) (by unfold AZ at hta; omega), e1, ← ht 15 (by omega)]
  refine sq (F_cstE y2 52 0 0) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have H := (forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 ta 2 164) (.seq (.ldE 54 170)
    (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52) (.seq (adr 167 tm 2 164) (.seq (.ldE 52 167) (.seq (.mulE 52 52 50)
    (.seq (.addE 56 56 52) (.seq (.stE 170 56) (.movE 52 54))))))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (ta + 2 * m) = if m < j then stv (x.e 48) t M m else t m) ∧
      y.e 52 = (if j = 0 then 0 else t (j - 1)) ∧ y.e 50 = t 15 ∧
      (∀ c, c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h5 r e1 e2 e3 e4 e5⟩)
    y3 ⟨fun m hm ↦ by
        have := az_zw hta hm
        rw [if_neg (by omega), f3 _ (by omega), f2 _ (by omega), e1, ht m hm],
      by rw [e3, if_pos rfl]; exact cst_zero, by rw [f3 50 (by decide), v2],
      fun c c1 c2 c3 c4 c5 ↦ by rw [f3 c c2, f2 c c1, e1],
      fun r r1 r2 r3 r4 r5 ↦ by rw [i3, i2, f1 r r2]⟩ ?_)
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], H.1.2.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨zj, ej, aj⟩ := az_zw hta hj
  obtain ⟨zj', ej', aj'⟩ := az_zw htm hj
  refine sq (F_adr y hy (d := 170) (base := ta) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 54 170 i1 (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 56 54 48) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_addE y3 56 56 52) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  have hy4 : y4.i 164 = toWord j := by rw [i4, i3, i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y4 hy4 (d := 167) (base := tm) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 52 167 i5 (by omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 52 52 50) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_addE y7 56 56 52) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have hy8 : y8.i 170 = toWord (2 * j + ta) := by
    rw [i8, i7, i6, f5 170 (by decide) (by decide) (by decide), i4, i3, i2, i1]
  refine sq (F_stE y8 170 56 hy8 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  refine sq1 (F_movE y9 52 54) fun y10 ⟨i10, e10, f10⟩ ↦ ?_
  have tj : ∀ m < 16, ¬ (2 * j + ta = ta + 2 * m) → m ≠ j := fun m _ h e ↦ h (by omega)
  have v2 : y2.e 54 = t j := by
    rw [e2, ldv_zone (by rw [add_comm]; exact zj) (by omega), e1, add_comm, h1 j hj, if_neg (by omega)]
  have v6 : y6.e 52 = M j := by
    have hne : ¬ (ta ≤ 2 * j + tm ∧ 2 * j + tm < ta + 32) := by omega
    rw [e6, ldv_zone (by rw [add_comm]; exact zj') (by omega), e5, f4 _ (by omega), f3 _ (by omega), f2 _ (by omega),
      e1, h4 _ (by omega) (by omega) (by omega) (by omega) hne, add_comm, hM j hj]
  have v8 : y8.e 56 = stv (x.e 48) t M j := by
    have x48 : y2.e 48 = x.e 48 := by
      rw [f2 48 (by decide), e1, h4 48 (by decide) (by decide) (by decide) (by decide)
        (by unfold AZ at hta; omega)]
    rw [e8, f7 56 (by decide), e7, f6 56 (by decide), f6 50 (by decide), v6, e5, e4, f4 50 (by decide), e3,
      f3 52 (by decide), f3 50 (by decide), v2, x48, f2 52 (by decide), f2 50 (by decide), e1, h2, h3, stv]
    split_ifs <;> ring
  refine ⟨fun m hm ↦ ?_, ?_, ?_, fun c c1 c2 c3 c4 c5 ↦ ?_, fun r r1 r2 r3 r4 r5 ↦ ?_⟩
  · have := az_zw hta hm
    rw [f10 _ (by omega)]
    by_cases e : m = j
    · subst e; rw [add_comm, e9, v8, if_pos (by omega)]
    · rw [f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), e5, f4 _ (by omega),
        f3 _ (by omega), f2 _ (by omega), e1, h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [e10, f9 54 (by omega), f8 54 (by decide), f7 54 (by decide), f6 54 (by decide), e5, f4 54 (by decide),
      f3 54 (by decide), v2, if_neg (by omega), Nat.add_sub_cancel]
  · rw [f10 50 (by decide), f9 50 (by omega), f8 50 (by decide), f7 50 (by decide), f6 50 (by decide), e5,
      f4 50 (by decide), f3 50 (by decide), f2 50 (by decide), e1, h3]
  · rw [f10 c c2, f9 c (by omega), f8 c c4, f7 c c2, f6 c c2, e5, f4 c c4, f3 c c4, f2 c c3, e1, h4 c c1 c2 c3 c4 c5]
  · rw [i10, i9, i8, i7, i6, f5 r r3 r4 r5, i4, i3, i2, f1 r r2 r4 r5, h5 r r1 r2 r3 r4 r5]


/-! ## The step's algebra -/


theorem coeff_Xmul (p : E2[X]) (m : ℕ) : (X * p).coeff m = if m = 0 then 0 else p.coeff (m - 1) := by
  rcases m with _ | m
  · simp
  · simp [coeff_X_mul]

/-- **The mod step**: `((X − c)·t) mod N` coefficient `m < 16` (`deg t < 16`). -/
theorem step_mod (z c : E2) {t : E2[X]} (ht : t.natDegree < 16) (m : ℕ) :
    (((X - C c) * t) %ₘ Nz z).coeff m = stv c t.coeff (Nz z).coeff m := by
  rw [mulXsub_mod z c ht, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_Xmul, stv, CharTwo.sub_eq_add,
    CharTwo.sub_eq_add]

theorem step_deg (z c : E2) (t : E2[X]) : (((X - C c) * t) %ₘ Nz z).natDegree < 16 := by
  have := natDegree_modByMonic_lt ((X - C c) * t) (Nz_monic z) (fun h ↦ by
    have := natDegree_Nz z; rw [h, natDegree_one] at this; omega)
  rwa [natDegree_Nz] at this

/-- **The product step**: `(X + c)·p` coefficient `m`. -/
theorem step_mul (c : E2) (p : E2[X]) (m : ℕ) : ((X + C c) * p).coeff m = stv c p.coeff (fun _ ↦ 0) m := by
  rw [add_mul, coeff_add, coeff_C_mul, coeff_Xmul, stv, mul_zero, add_zero]

/-! ## Small routines -/

/-- `ta := 0`. -/
def sZero (ta : ℕ) : Q := .seq (.cstE 58 0 0) (forQ 164 16 (.seq (adr 170 ta 2 164) (.stE 170 58)))

theorem sZero_spec (x : QS) {ta : ℕ} (hta : AZ ta) :
    At (fun y ↦ Arr y ta (fun _ ↦ 0) ∧ (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sZero ta) x) := by
  unfold sZero
  have hA := hta; unfold AZ at hA
  refine sq (F_cstE x 58 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 ta 2 164) (.stE 170 58))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (ta + 2 * m) = 0) ∧ y.e 58 = 0 ∧
      (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e4]; exact h4 r e1 e2 e3 e4⟩)
    y1 ⟨fun m h ↦ absurd h (by omega), by rw [e1]; exact cst_zero, fun c c1 c2 ↦ f1 c c1,
      fun r _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact ⟨H.1.1, H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  obtain ⟨zj, ej, aj⟩ := az_zw hta hj
  refine sq (F_adr y hy (d := 170) (base := ta) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq1 (F_stE y1 170 58 i1 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, by rw [f2 58 (by omega), e1, h2], fun c c1 c2 ↦ by rw [f2 c (by omega), e1, h3 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i2, f1 r r2 r3 r4, h4 r r1 r2 r3 r4]⟩
  by_cases e : m = j
  · subst e; rw [add_comm, e2, e1, h2]
  · rw [f2 _ (by omega), e1, h1 m (by omega)]

/-- `ta := [1, 0, …]`. -/
def sOneA (ta : ℕ) : Q := .seq (sZero ta) (.seq (.cstE 58 1 0) (.seq (.setI 170 (toWord ta)) (.stE 170 58)))

theorem sOneA_spec (x : QS) {ta : ℕ} (hta : AZ ta) :
    At (fun y ↦ Arr y ta (fun m ↦ if m = 0 then 1 else 0) ∧ (∀ c, c ≠ 58 → ¬ (ta ≤ c ∧ c < ta + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sOneA ta) x) := by
  unfold sOneA
  have hA := hta; unfold AZ at hA
  refine sq (sZero_spec x hta) fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  refine sq (F_cstE y1 58 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_setI y2 170 (toWord ta)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  obtain ⟨z0, e0, a0⟩ := az_zw hta (show 0 < 16 by omega)
  simp only [mul_zero, add_zero] at z0 e0 a0
  refine sq1 (F_stE y3 170 58 i3 a0 z0 e0) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ by rw [f4 c (by omega), e3, f2 c c1, f1 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i4, f3 r r2, i2, g1 r r1 r2 r3 r4]⟩
  by_cases e : m = 0
  · subst e; dsimp only; rw [if_pos rfl, mul_zero, add_zero, e4, e3, e2]; exact cst_one
  · dsimp only; rw [if_neg e, f4 _ (by omega), e3, f2 _ (by omega), a1 m hm]

/-- The machine's `point v` in `E2`. -/
def ptM (v : ℕ) : E2 := ⟨Lvm6.Subfield32.point v, 0⟩

/-- `d := Π_{v < n} (a + point v)` (counter `163`, scratch `58`). -/
def sProd (a n d : ℕ) : Q := .seq (.cstE d 1 0) (forQ 163 n (.seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58))))

theorem sProd_spec (x : QS) {a n d : ℕ} (hn : n ≤ 2 ^ 32) (ha : a ≠ 58) (hd : d ≠ 58) (had : a ≠ d) :
    At (fun y ↦ y.e d = ∏ v ∈ range n, (x.e a + ptM v) ∧ (∀ c, c ≠ 58 → c ≠ d → y.e c = x.e c) ∧
      ∀ r, r ≠ 163 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sProd a n d) x) := by
  unfold sProd
  refine sq (F_cstE x d 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := n) (b := .seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58)))
    (by simp [wrI]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e d = ∏ v ∈ range j, (x.e a + ptM v) ∧ (∀ c, c ≠ 58 → c ≠ d → y.e c = x.e c) ∧
      ∀ r, r ≠ 163 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e2]; exact h3 r e1 e2⟩)
    y1 ⟨by rw [e1, prod_range_zero]; exact cst_one, fun c c1 c2 ↦ f1 c c2, fun r _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_ptE y 58 163 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (F_addE y1 58 58 a) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq1 (F_mulE y2 d d 58) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine ⟨?_, fun c c1 c2 ↦ by rw [f3 c c2, f2 c c1, f1 c c1, h2 c c1 c2],
    fun r r1 r2 ↦ by rw [i3, i2, i1, h3 r r1 r2]⟩
  rw [e3, f2 d hd, e2, f1 d hd, e1, f1 a ha, h1, h2 a ha had, prod_range_succ]
  exact congrArg (HMul.hMul _) (add_comm _ _)

/-! ## `W_4 = Π_{v < 16} (X + point v)` -/

/-- The zero array. -/ def tZ : ℕ := 1910304000
/-- `N`. -/ def tN : ℕ := 1910304200

/-- The machine's `W_4`. -/
noncomputable def W4m : E2[X] := ∏ v ∈ range 16, (X + C (ptM v))

/-- `tZ := 0`, `tN := W_4` (below degree `16`). -/
def sW4 : Q := .seq (sZero tZ) (.seq (sOneA tN) (forQ 161 16 (.seq (.ptE 48 161) (sSt tN tZ))))

theorem sW4_spec (x : QS) :
    At (fun y ↦ Arr y tN W4m.coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, c < 1910300000 → c ≠ 48 → c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → c ≠ 58 → y.e c = x.e c))
      (evalQ inp sW4 x) := by
  unfold sW4
  have hZ : AZ tZ := by unfold AZ tZ; omega
  have hN : AZ tN := by unfold AZ tN; omega
  refine sq (sZero_spec x hZ) fun y1 ⟨a1, f1, _⟩ ↦ ?_
  refine sq (sOneA_spec y1 hN) fun y2 ⟨a2, f2, _⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 161) (n := 16) (b := .seq (.ptE 48 161) (sSt tN tZ))
    (by simp [wrI, sSt, forQ, adr, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tN (∏ v ∈ range j, (X + C (ptM v)) : E2[X]).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, c < 1910300000 → c ≠ 48 → c ≠ 50 → c ≠ 52 → c ≠ 54 → c ≠ 56 → c ≠ 58 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y2 ⟨fun m hm ↦ by rw [a2 m hm, prod_range_zero, coeff_one],
      fun m hm ↦ by rw [f2 _ (by unfold tZ; omega) (by unfold tN tZ; omega), a1 m hm],
      fun c c0 _ _ _ _ _ c6 ↦ by rw [f2 c c6 (by unfold tN; omega), f1 c c6 (by unfold tZ; omega)]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_ptE y 48 161 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have t1 : Arr y1 tN (∏ v ∈ range j, (X + C (ptM v)) : E2[X]).coeff := fun m hm ↦ by
    rw [f1 _ (by unfold tN; omega), h1 m hm]
  have t2 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [f1 _ (by unfold tZ; omega), h2 m hm]
  refine sq1 (sSt_spec y1 hN hZ (by unfold tN tZ; omega) t1 t2) fun y2 ⟨a3, f3, _⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c0 c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · rw [a3 m hm, e1, prod_range_succ, mul_comm, ← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tN tZ; omega), t2 m hm]
  · rw [f3 c c2 c3 c4 c5 (by unfold tN; omega), f1 c c1, h3 c c0 c1 c2 c3 c4 c5 c6]


/-! ## `N = W_4 + ζ'`, `ζ' = c_E ζ` -/

/-- The level-2 log (`bL2`). -/ def aL : ℕ := 33602000

/-- The machine's `c_E = W_4(point 16)`. -/
def cEm : E2 := ∏ v ∈ range 16, (ptM 16 + ptM v)

/-- The machine's `ζ` (event `65`). -/
def zM (inp : ℕ → Word) : E2 := inE inp (aL + 170)

/-- The machine's `N`. -/
noncomputable def Nm (inp : ℕ → Word) : E2[X] := W4m + C (cEm * zM inp)

def sNz : Q := .seq sW4 (.seq (.setI 172 16) (.seq (.ptE 44 172) (.seq (sProd 44 16 28)
  (.seq (.setI 166 (toWord (aL + 170))) (.seq (.ldE 24 166) (.seq (.mulE 26 28 24) (.seq (.setI 170 (toWord tN))
  (.seq (.ldE 58 170) (.seq (.addE 58 58 26) (.stE 170 58))))))))))

theorem sNz_spec (x : QS) :
    At (fun y ↦ Arr y tN (Nm inp).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧ y.e 24 = zM inp ∧ y.e 28 = cEm ∧
      (∀ c, c < 1910300000 → 64 ≤ c → y.e c = x.e c)) (evalQ inp sNz x) := by
  unfold sNz
  have hN : AZ tN := by unfold AZ tN; omega
  refine sq (sW4_spec x) fun y1 ⟨a1, z1, f1⟩ ↦ ?_
  refine sq (F_setI y1 172 16) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_ptE y2 44 172 (a := 16) i2 (by omega)) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (sProd_spec y3 (by omega) (by decide) (by decide) (by decide)) fun y4 ⟨e4, f4, _⟩ ↦ ?_
  refine sq (F_setI y4 166 (toWord (aL + 170))) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq (F_ldE y5 24 166 i5 (by unfold aL; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 26 28 24) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_setI y7 170 (toWord tN)) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  obtain ⟨z0, ez0, a0⟩ := az_zw hN (show 0 < 16 by omega)
  simp only [mul_zero, add_zero] at z0 ez0 a0
  refine sq (F_ldE y8 58 170 i8 a0) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  refine sq (F_addE y9 58 58 26) fun y10 ⟨i10, e10, f10⟩ ↦ ?_
  refine sq1 (F_stE y10 170 58 (by rw [i10, i9]; exact i8) a0 z0 ez0) fun y11 ⟨i11, e11, f11⟩ ↦ ?_
  have v28 : y6.e 28 = cEm := by
    rw [f6 28 (by decide), e5, e4, e3, cEm]; rfl
  have v24 : y6.e 24 = zM inp := by
    rw [e6, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega), zM]
  -- the frame from `y1` to `y10`, away from `tN`'s first cell and the registers
  have fr : ∀ c, c ≠ 24 → c ≠ 26 → c ≠ 44 → c ≠ 58 → c ≠ 28 → y10.e c = y1.e c := fun c c1 c2 c3 c4 c5 ↦ by
    rw [f10 c c4, f9 c c4, e8, f7 c c2, f6 c c1, e5, f4 c c4 c5, f3 c c3, e2]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, ?_, fun c c0 c1 ↦ ?_⟩
  · by_cases e : m = 0
    · subst e
      rw [mul_zero, add_zero, e11, e10, f9 26 (by decide), e9, ldv_zone z0 ez0, e8, e7, v28, v24, f7 tN (by unfold tN; omega),
        f6 tN (by unfold tN; omega), e5, f4 _ (by unfold tN; omega) (by unfold tN; omega),
        f3 _ (by unfold tN; omega), e2, (by simpa using a1 0 (by omega) : y1.e tN = W4m.coeff 0), Nm, coeff_add,
        coeff_C_zero]
    · rw [f11 _ (by unfold tN; omega), fr _ (by unfold tN; omega) (by unfold tN; omega) (by unfold tN; omega)
        (by unfold tN; omega) (by unfold tN; omega), a1 m hm, Nm, coeff_add, coeff_C, if_neg e, add_zero]
  · rw [f11 _ (by unfold tN tZ; omega), fr _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tZ; omega) (by unfold tZ; omega), z1 m hm]
  · rw [f11 24 (by unfold tN; omega), f10 24 (by decide), f9 24 (by decide), e8, f7 24 (by decide), v24]
  · rw [f11 28 (by unfold tN; omega), f10 28 (by decide), f9 28 (by decide), e8, f7 28 (by decide), v28]
  · rw [f11 c (by unfold tN; omega), fr c (by omega) (by omega) (by omega) (by omega) (by omega),
      f1 c c0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

end

section
-- MF

/- KFIX-5: prefer cheap instances, as in `HPQ2P1`: finite-field normality from `HPQ2P1` over
`GaloisField.instIsGaloisOfFinite`, and direct field instances over the routes through regular
local rings, Dedekind domains and flatness. All of these classes are propositions. -/
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
-- ===== module MF2 =====
section

/-!
# CN-MATSF phase F, part 2: the eq tables, `Y_k`, `V_15`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

theorem bit_flag {l i : ℕ} (hl : l < 2 ^ 64) (hi : i < 64) :
    XOp.and.eval (XOp.shr.eval (toWord l) (toWord i)) 1 = 0 ↔ l.testBit i = false := by
  rw [shr_toWord hl hi, and_one_toWord (by
    have := Nat.div_le_self l (2 ^ i); omega), bit_eq]
  split <;> simp_all <;> decide

/-- The eq weight `Π_{i<4} (bit i of ℓ ? r_i : 1 + r_i)`. -/
def eqm (r : ℕ → E2) (l : ℕ) : E2 := ∏ i ∈ range 4, if l.testBit i then r i else 1 + r i

/-- `tab[ℓ] := eqm r ℓ`, `r_i` at `base + 8i`. -/
def sEqI (base : ℕ) : Q := forQ 164 4 (.seq (adr 170 base 8 164) (.seq (.ldE 60 170)
  (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
  (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))

def sEq (base tab : ℕ) : Q := forQ 163 16 (.seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))

/-- The input cells below the zones. -/
def Inp (a : ℕ) : Prop := 256 ≤ a ∧ a + 32 < 1910004096

theorem sEqI_spec (x : QS) {base l : ℕ} (hb : Inp base) (hl : l < 16) (hx : x.i 163 = toWord l) :
    At (fun y ↦ y.e 58 = x.e 58 * eqm (fun i ↦ inE inp (base + 8 * i)) l ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sEqI base) x) := by
  unfold sEqI
  have hB := hb; unfold Inp at hB
  have H := forQ_spec (inp := inp) (r := 164) (n := 4) (b := .seq (adr 170 base 8 164) (.seq (.ldE 60 170)
    (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
    (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 58 = x.e 58 * ∏ i ∈ range j, (if l.testBit i then inE inp (base + 8 * i) else
        1 + inE inp (base + 8 * i)) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero, mul_one], fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := base) (m := 8) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 60 170 i1 (by omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_opI y2 .shr 172 163 164 (by decide) (by decide)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_setI y3 173 1) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_opI y4 .and 172 172 173 (by decide) (by decide)) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  have hl5 : y2.i 163 = toWord l := by
    rw [i2, f1 163 (by decide) (by decide) (by decide), h3 163 (by decide) (by decide) (by decide) (by decide)
      (by decide), hx]
  have hj5 : y2.i 164 = toWord j := by rw [i2, f1 164 (by decide) (by decide) (by decide), hy]
  have fl : y5.i 172 = XOp.and.eval (XOp.shr.eval (toWord l) (toWord j)) 1 := by
    rw [i5, f4 172 (by decide), i3, i4, hl5, hj5]
  have v60 : y5.e 60 = inE inp (base + 8 * j) := by
    rw [e5, e4, e3, e2, ldv_inp (by unfold Gd; omega) (by unfold Zw; omega) (by unfold Zw; omega),
      show 8 * j + base = base + 8 * j by omega]
  have v58 : y5.e 58 = y.e 58 := by rw [e5, e4, e3, f2 58 (by decide), e1]
  have fe : ∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → y5.e c = x.e c := fun c c1 c2 c3 ↦ by
    rw [e5, e4, e3, f2 c c2, e1, h2 c c1 c2 c3]
  have fi : ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y5.i r = x.i r := fun r r1 r2 r3 r4 r5 ↦ by
    rw [f5 r r3, f4 r r4, f3 r r3, i2, f1 r r2 r4 r5, h3 r r1 r2 r3 r4 r5]
  refine F_ite (fun h ↦ sq1 (F_mulE y5 58 58 60) fun y6 ⟨i6, e6, f6⟩ ↦ ?_) fun h ↦ ?_
  · rw [fl, ne_eq, bit_flag (by omega) (by omega)] at h
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f6 c c1, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e6, v58, v60, h1, prod_range_succ, if_pos (by simpa using h), mul_assoc]
  · rw [fl, bit_flag (by omega) (by omega)] at h
    refine sq (F_cstE y5 62 1 0) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine sq (F_addE y6 62 62 60) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    refine sq1 (F_mulE y7 58 58 62) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 c3 ↦ by rw [f8 c c1, f7 c c3, f6 c c3, fe c c1 c2 c3], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i8, i7, i6, fi r r1 r2 r3 r4 r5]⟩
    rw [e8, e7, f7 58 (by decide), f6 58 (by decide), f6 60 (by decide), e6, v58, v60, h1, prod_range_succ,
      if_neg (by simp [h]), cst_one, mul_assoc]

theorem sEq_spec (x : QS) {base tab : ℕ} (hb : Inp base) (htab : AZ tab) :
    At (fun y ↦ Arr y tab (eqm (fun i ↦ inE inp (base + 8 * i))) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 32) → y.e c = x.e c))
      (evalQ inp (sEq base tab) x) := by
  unfold sEq
  have hA := htab; unfold AZ at hA
  have H := forQ_spec (inp := inp) (r := 163) (n := 16)
    (b := .seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))
    (by simp [wrI, adr, sEqI, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (tab + 2 * m) = eqm (fun i ↦ inE inp (base + 8 * i)) m) ∧
      (∀ c, c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tab ≤ c ∧ c < tab + 32) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2⟩
  obtain ⟨zj, ej, aj⟩ := az_zw htab hj
  refine sq (F_cstE y 58 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (sEqI_spec y1 hb hj (by rw [i1]; exact hy)) fun y2 ⟨e2, f2, g2⟩ ↦ ?_
  have hy2 : y2.i 163 = toWord j := by
    rw [g2 163 (by decide) (by decide) (by decide) (by decide) (by decide), i1, hy]
  refine sq (F_adr y2 hy2 (d := 170) (base := tab) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq1 (F_stE y3 170 58 i3 (by omega) (by rw [add_comm]; exact zj) (by omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun c c1 c2 c3 c4 ↦ by
    rw [f4 c (by omega), e3, f2 c c1 c2 c3, f1 c c1, h2 c c1 c2 c3 c4]⟩
  by_cases e : m = j
  · subst e; rw [add_comm, e4, e3, e2, e1, cst_one, one_mul]
  · rw [f4 _ (by omega), e3, f2 _ (by omega) (by omega) (by omega), f1 _ (by omega), h1 m (by omega)]

/-! ## `Y_k = Σ_ℓ eq(r_1..4; ℓ) G(xs k, ℓ)` -/

/-- The eq table of `r_1..r_4`. -/ def tE : ℕ := 1910304400
/-- The eq table of `r_5..r_8`. -/ def tE2 : ℕ := 1910304600
/-- `Y_k`. -/ def tY : ℕ := 1910306000


end Lvm6.Whir.PQ.BLD.MQ
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module MF3 =====
section

/-!
# CN-MATSF phase F, part 3: `V_15 = (h(ζ) + Σ_{u<15} eq(r_5..8; u) V_u) / (r_5 r_6 r_7 r_8)`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- A bit test of `rv` at `ri` (flag `172`, scratch `173`). -/
def sBit (rv ri : ℕ) (p q : Q) : Q :=
  .seq (.opI .shr 172 rv ri) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173) (.ite 172 p q)))

/-- The facts of a bit test. -/
def FB (x y : QS) : Prop := y.e = x.e ∧ ∀ r, r ≠ 172 → r ≠ 173 → y.i r = x.i r

theorem F_bit {P : QS → Prop} (x : QS) {rv ri v i : ℕ} {p q : Q} (hv : x.i rv = toWord v) (hi : x.i ri = toWord i)
    (hv' : v < 2 ^ 64) (hi' : i < 64) (h1 : 4 ≤ rv) (h2 : 4 ≤ ri) (h3 : rv ≠ 172) (h4 : ri ≠ 172)
    (hp : ∀ y, FB x y → v.testBit i = true → At P (evalQ inp p y))
    (hq : ∀ y, FB x y → v.testBit i = false → At P (evalQ inp q y)) : At P (evalQ inp (sBit rv ri p q) x) := by
  unfold sBit
  refine sq (F_opI x .shr 172 rv ri h1 h2) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_setI y1 173 1) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_opI y2 .and 172 172 173 (by decide) (by decide)) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  have fl : y3.i 172 = XOp.and.eval (XOp.shr.eval (toWord v) (toWord i)) 1 := by
    rw [i3, f2 172 (by decide), i1, i2, hv, hi]
  have fb : FB x y3 := ⟨by rw [e3, e2, e1], fun r r1 r2 ↦ by rw [f3 r r1, f2 r r2, f1 r r1]⟩
  refine F_ite (fun h ↦ hp y3 fb ?_) fun h ↦ hq y3 fb ?_
  · rw [fl, ne_eq, bit_flag hv' hi'] at h; simpa using h
  · rwa [fl, bit_flag hv' hi'] at h

/-! ## `γ'_j` -/

/-- `γ'_j` (`j < 6`). -/ def tG : ℕ := 1910304800
/-- `P_k(ζ)` (`k < 6`). -/ def tPk : ℕ := 1910305000

/-- The machine's `γ'_j`. -/
def gM (j : ℕ) : E2 := (∏ v ∈ range 16, (ptM (2 ^ (4 + j)) + ptM v)) * cEm⁻¹

def sGj (j : ℕ) : Q := .seq (.setI 172 (toWord (2 ^ (4 + j)))) (.seq (.ptE 44 172) (.seq (sProd 44 16 46)
  (.seq (.mulE 46 46 40) (.seq (.setI 170 (toWord (tG + 2 * j))) (.stE 170 46)))))

theorem sGj_spec (x : QS) {j : ℕ} (hj : j < 6) (h40 : x.e 40 = cEm⁻¹) :
    At (fun y ↦ y.e (tG + 2 * j) = gM j ∧ (∀ c, c ≠ 44 → c ≠ 46 → c ≠ 58 → c ≠ tG + 2 * j → y.e c = x.e c))
      (evalQ inp (sGj j) x) := by
  unfold sGj
  have hp : 2 ^ (4 + j) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have ha : tG + 2 * j < 2 ^ 64 := by unfold tG; omega
  refine sq (F_setI x 172 _) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ptE y1 44 172 i1 hp) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (sProd_spec y2 (by omega) (by decide) (by decide) (by decide)) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  refine sq (F_mulE y3 46 46 40) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_setI y4 170 _) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  refine sq1 (F_stE y5 170 46 i5 ha (by unfold Zw tG; omega) (by unfold tG; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine ⟨?_, fun c c1 c2 c3 c4 ↦ by rw [f6 c c4, e5, f4 c c2, f3 c c3 c2, f2 c c1, e1]⟩
  rw [e6, e5, e4, e3, e2, f3 40 (by decide) (by decide), f2 40 (by decide), e1, h40, gM]; rfl

def sGam : Q := .seq (.invE 40 28) (.seq (sGj 0) (.seq (sGj 1) (.seq (sGj 2) (.seq (sGj 3) (.seq (sGj 4) (sGj 5))))))

theorem sGam_spec (x : QS) (h28 : x.e 28 = cEm) :
    At (fun y ↦ (∀ j < 6, y.e (tG + 2 * j) = gM j) ∧
      (∀ c, c ≠ 40 → c ≠ 44 → c ≠ 46 → c ≠ 58 → ¬ (tG ≤ c ∧ c < tG + 12) → y.e c = x.e c))
      (evalQ inp sGam x) := by
  unfold sGam
  refine sq (F_invE x 40 28) fun y0 ⟨i0, e0, f0⟩ ↦ ?_
  rw [h28] at e0
  refine sq (sGj_spec y0 (j := 0) (by omega) e0) fun y1 ⟨a1, f1⟩ ↦ ?_
  have e1 : y1.e 40 = cEm⁻¹ := by rw [f1 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e0]
  refine sq (sGj_spec y1 (j := 1) (by omega) e1) fun y2 ⟨a2, f2⟩ ↦ ?_
  have e2 : y2.e 40 = cEm⁻¹ := by rw [f2 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e1]
  refine sq (sGj_spec y2 (j := 2) (by omega) e2) fun y3 ⟨a3, f3⟩ ↦ ?_
  have e3 : y3.e 40 = cEm⁻¹ := by rw [f3 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e2]
  refine sq (sGj_spec y3 (j := 3) (by omega) e3) fun y4 ⟨a4, f4⟩ ↦ ?_
  have e4 : y4.e 40 = cEm⁻¹ := by rw [f4 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e3]
  refine sq (sGj_spec y4 (j := 4) (by omega) e4) fun y5 ⟨a5, f5⟩ ↦ ?_
  have e5 : y5.e 40 = cEm⁻¹ := by rw [f5 40 (by decide) (by decide) (by decide) (by unfold tG; omega), e4]
  refine sq1 (sGj_spec y5 (j := 5) (by omega) e5) fun y6 ⟨a6, f6⟩ ↦ ⟨fun j hj ↦ ?_, fun c c1 c2 c3 c4 c5 ↦ ?_⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f2 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a1]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a2]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f4 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a3]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), f5 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a4]
    · rw [f6 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega), a5]
    · rw [a6]
  · rw [f6 c c2 c3 c4 (by omega), f5 c c2 c3 c4 (by omega), f4 c c2 c3 c4 (by omega), f3 c c2 c3 c4 (by omega), f2 c c2 c3 c4 (by omega), f1 c c2 c3 c4 (by omega),
      f0 c c1]


/-! ## `P_k(ζ)` -/

/-- The machine's `spanPt k v`. -/
def spanM (k v : ℕ) : E2 := ∑ j ∈ range k, if v.testBit j then gM j else 0

/-- `46 := spanPt k v` (`v` in `163`). -/
def sSpan (k : ℕ) : Q := .seq (.cstE 46 0 0) (forQ 164 k (sBit 163 164
  (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0)))

theorem sSpan_spec (x : QS) {k v : ℕ} (hk : k ≤ 6) (hv : v < 2 ^ 64) (hx : x.i 163 = toWord v)
    (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ y.e 46 = spanM k v ∧ (∀ c, c ≠ 32 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sSpan k) x) := by
  unfold sSpan
  refine sq (F_cstE x 46 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := k) (b := sBit 163 164
    (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0))
    (by simp [wrI, adr, sBit]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e 46 = spanM j v ∧ (∀ c, c ≠ 32 → c ≠ 46 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    y1 ⟨by rw [e1, spanM, sum_range_zero]; exact cst_zero, fun c c1 c2 ↦ f1 c c2, fun r _ _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  have hv' : y.i 163 = toWord v := by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide), hx]
  refine F_bit y hv' hy hv (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1, b2⟩ hb ↦ ?_) fun y0 ⟨b1, b2⟩ hb ↦ ?_
  · have hy0 : y0.i 164 = toWord j := by rw [b2 164 (by decide) (by decide), hy]
    refine sq (F_adr y0 hy0 (d := 170) (base := tG) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldE y4 32 170 i4 (by unfold tG; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_addE y5 46 46 32) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [f6 c c2, f5 c c1, e4, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, i5, f4 r r2 r4 r5, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, f5 46 (by decide), e5, e4, b1, h1, ldv_zone (by unfold Zw tG; omega) (by unfold tG; omega), e4, b1,
      h2 _ (by unfold tG; omega) (by unfold tG; omega), show 2 * j + tG = tG + 2 * j by omega, hG j (by omega),
      spanM, spanM, sum_range_succ, if_pos hb]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [e6, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, b1, h1, spanM, spanM, sum_range_succ, if_neg (by simp [hb]), add_zero]

/-- The machine's `P_k(y)`. -/
def PkM (k : ℕ) (y : E2) : E2 :=
  (∏ v ∈ range (2 ^ k), (y + spanM k v)) * (∏ v ∈ range (2 ^ k), (gM k + spanM k v))⁻¹

def sPkk (k : ℕ) : Q := .seq (.cstE 40 1 0) (.seq (.cstE 42 1 0) (.seq (.setI 170 (toWord (tG + 2 * k)))
  (.seq (.ldE 44 170) (.seq (forQ 163 (2 ^ k) (.seq (sSpan k) (.seq (.addE 32 24 46) (.seq (.mulE 40 40 32)
  (.seq (.addE 32 44 46) (.mulE 42 42 32)))))) (.seq (.invE 42 42) (.seq (.mulE 40 40 42)
  (.seq (.setI 170 (toWord (tPk + 2 * k))) (.stE 170 40))))))))

theorem sPkk_spec (x : QS) {k : ℕ} (hk : k < 6) (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ y.e (tPk + 2 * k) = PkM k (x.e 24) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → c ≠ tPk + 2 * k → y.e c = x.e c))
      (evalQ inp (sPkk k) x) := by
  unfold sPkk
  have hpk : 2 ^ k ≤ 32 := by
    have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  refine sq (F_cstE y1 42 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_setI y2 170 _) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 44 170 i3 (by unfold tG; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  have v44 : y4.e 44 = gM k := by
    rw [e4, ldv_zone (by unfold Zw tG; omega) (by unfold tG; omega), e3, f2 _ (by unfold tG; omega),
      f1 _ (by unfold tG; omega), hG k hk]
  have H := forQ_spec (inp := inp) (r := 163) (n := 2 ^ k) (b := .seq (sSpan k) (.seq (.addE 32 24 46)
    (.seq (.mulE 40 40 32) (.seq (.addE 32 44 46) (.mulE 42 42 32)))))
    (by simp [wrI, adr, sSpan, sBit, forQ, inc]) (by decide) (by decide) (by omega)
    (fun j y ↦ y.e 40 = ∏ v ∈ range j, (x.e 24 + spanM k v) ∧ y.e 42 = ∏ v ∈ range j, (gM k + spanM k v) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧ y.e 44 = gM k)
    (fun j y w1 w2 h ↦ h) y4 ⟨by rw [f4 40 (by decide), e3, f2 40 (by decide), e1, prod_range_zero]; exact cst_one,
      by rw [f4 42 (by decide), e3, e2, prod_range_zero]; exact cst_one,
      fun c c1 c2 c3 c4 c5 ↦ by rw [f4 c c4, e3, f2 c c3, f1 c c2], v44⟩ ?_
  · refine sq (R := fun y ↦ y.e 40 = ∏ v ∈ range (2 ^ k), (x.e 24 + spanM k v) ∧
      y.e 42 = ∏ v ∈ range (2 ^ k), (gM k + spanM k v) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → y.e c = x.e c) ∧ y.e 44 = gM k) H.1
      fun y5 ⟨a5, b5, f5, g5⟩ ↦ ?_
    refine sq (F_invE y5 42 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine sq (F_mulE y6 40 40 42) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
    refine sq (F_setI y7 170 _) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
    refine sq1 (F_stE y8 170 40 i8 (by unfold tPk; omega) (by unfold Zw tPk; omega) (by unfold tPk; omega))
      fun y9 ⟨i9, e9, f9⟩ ↦ ⟨?_, fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
    · rw [e9, e8, e7, f6 40 (by decide), e6, a5, b5, PkM]
    · rw [f9 c c6, e8, f7 c c2, f6 c c3, f5 c c1 c2 c3 c4 c5]
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  have hG' : ∀ j < 6, y.e (tG + 2 * j) = gM j := fun j hj ↦ by
    rw [h3 _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega)
      (by unfold tG; omega), hG j hj]
  refine sq (sSpan_spec y (by omega) (by omega) hy hG') fun y1 ⟨a1, f1, _⟩ ↦ ?_
  refine sq (F_addE y1 32 24 46) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 32) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_addE y3 32 44 46) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq1 (F_mulE y4 42 42 32) fun y5 ⟨i5, e5, f5⟩ ↦ ⟨?_, ?_, fun c c1 c2 c3 c4 c5 ↦ ?_, ?_⟩
  · rw [f5 40 (by decide), f4 40 (by decide), e3, f2 40 (by decide), e2, f1 40 (by decide) (by decide), a1,
      f1 24 (by decide) (by decide), h1, h3 24 (by decide) (by decide) (by decide) (by decide) (by decide),
      prod_range_succ]
  · rw [e5, f4 42 (by decide), e4, f3 42 (by decide), f3 44 (by decide), f3 46 (by decide), f2 42 (by decide), f2 44 (by decide),
      f2 46 (by decide), a1, f1 42 (by decide) (by decide), f1 44 (by decide) (by decide), h2, h4, prod_range_succ]
  · rw [f5 c c3, f4 c c1, f3 c c2, f2 c c1, f1 c c1 c5, h3 c c1 c2 c3 c4 c5]
  · rw [f5 44 (by decide), f4 44 (by decide), f3 44 (by decide), f2 44 (by decide), f1 44 (by decide) (by decide), h4]

def sPks : Q := .seq (sPkk 0) (.seq (sPkk 1) (.seq (sPkk 2) (.seq (sPkk 3) (.seq (sPkk 4) (sPkk 5)))))

theorem sPks_spec (x : QS) (hG : ∀ j < 6, x.e (tG + 2 * j) = gM j) :
    At (fun y ↦ (∀ k < 6, y.e (tPk + 2 * k) = PkM k (x.e 24)) ∧
      (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y.e c = x.e c))
      (evalQ inp sPks x) := by
  unfold sPks
  have fG : ∀ y : QS, (∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) →
      y.e c = x.e c) → ∀ j < 6, y.e (tG + 2 * j) = gM j := fun y h j hj ↦ by
    rw [h _ (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega) (by unfold tG; omega)
      (by unfold tG; omega) (by unfold tG tPk; omega), hG j hj]
  refine sq (sPkk_spec x (k := 0) (by omega) hG) fun y1 ⟨a1, f1⟩ ↦ ?_
  have g1 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y1.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ f1 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega)
  have z1 : y1.e 24 = x.e 24 := g1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y1 (k := 1) (by omega) (fG y1 g1)) fun y2 ⟨a2, f2⟩ ↦ ?_
  have g2 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y2.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f2 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g1 c c1 c2 c3 c4 c5 c6]
  have z2 : y2.e 24 = x.e 24 := g2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y2 (k := 2) (by omega) (fG y2 g2)) fun y3 ⟨a3, f3⟩ ↦ ?_
  have g3 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y3.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f3 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g2 c c1 c2 c3 c4 c5 c6]
  have z3 : y3.e 24 = x.e 24 := g3 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y3 (k := 3) (by omega) (fG y3 g3)) fun y4 ⟨a4, f4⟩ ↦ ?_
  have g4 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y4.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f4 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g3 c c1 c2 c3 c4 c5 c6]
  have z4 : y4.e 24 = x.e 24 := g4 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq (sPkk_spec y4 (k := 4) (by omega) (fG y4 g4)) fun y5 ⟨a5, f5⟩ ↦ ?_
  have g5 : ∀ c, c ≠ 32 → c ≠ 40 → c ≠ 42 → c ≠ 44 → c ≠ 46 → ¬ (tPk ≤ c ∧ c < tPk + 12) → y5.e c = x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f5 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g4 c c1 c2 c3 c4 c5 c6]
  have z5 : y5.e 24 = x.e 24 := g5 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; omega)
  refine sq1 (sPkk_spec y5 (k := 5) (by omega) (fG y5 g5)) fun y6 ⟨a6, f6⟩ ↦ ⟨fun k hk ↦ ?_, fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f3 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f2 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a1]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f3 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a2, z1]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f4 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a3, z2]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), f5 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a4, z3]
    · rw [f6 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega), a5, z4]
    · rw [a6, z5]
  · rw [f6 c c1 c2 c3 c4 c5 (by unfold tPk at *; omega), g5 c c1 c2 c3 c4 c5 c6]


/-! ## `h(ζ)`, the eq sum, `r_5 r_6 r_7 r_8` -/

/-- The machine's `X'_c(ζ)` from the table `P`. -/
def XpM (P : ℕ → E2) (c : ℕ) : E2 := ∏ k ∈ range 5, if c.testBit k then P k else 1

def sXpI : Q := forQ 164 5 (sBit 163 164 (.seq (adr 170 tPk 2 164) (.seq (.ldE 42 170) (.mulE 40 40 42)))
  (.setI 173 0))

theorem sXpI_spec (x : QS) {c : ℕ} {P : ℕ → E2} (hc : c < 32) (hx : x.i 163 = toWord c)
    (hP : ∀ k < 6, x.e (tPk + 2 * k) = P k) :
    At (fun y ↦ y.e 40 = x.e 40 * XpM P c ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp sXpI x) := by
  unfold sXpI
  have H := forQ_spec (inp := inp) (r := 164) (n := 5) (b := sBit 163 164 (.seq (adr 170 tPk 2 164)
    (.seq (.ldE 42 170) (.mulE 40 40 42))) (.setI 173 0))
    (by simp [wrI, adr, sBit]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = x.e 40 * ∏ k ∈ range j, (if c.testBit k then P k else 1) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c) ∧
      ∀ r, r ≠ 164 → r ≠ 170 → r ≠ 172 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero, mul_one], fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  have hv' : y.i 163 = toWord c := by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide), hx]
  refine F_bit y hv' hy (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1, b2⟩ hb ↦ ?_) fun y0 ⟨b1, b2⟩ hb ↦ ?_
  · have hy0 : y0.i 164 = toWord j := by rw [b2 164 (by decide) (by decide), hy]
    refine sq (F_adr y0 hy0 (d := 170) (base := tPk) (m := 2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4, i4, f4⟩ ↦ ?_
    refine sq (F_ldE y4 42 170 i4 (by unfold tPk; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [f6 c c1, f5 c c2, e4, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6, i5, f4 r r2 r4 r5, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, f5 40 (by decide), e5, e4, b1, h1, ldv_zone (by unfold Zw tPk; omega) (by unfold tPk; omega), e4, b1,
      h2 _ (by unfold tPk; omega) (by unfold tPk; omega), show 2 * j + tPk = tPk + 2 * j by omega, hP j (by omega),
      prod_range_succ, if_pos hb, mul_assoc]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
    refine ⟨?_, fun c c1 c2 ↦ by rw [e6, b1, h2 c c1 c2], fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4, b2 r r3 r4, h3 r r1 r2 r3 r4 r5]⟩
    rw [e6, b1, h1, prod_range_succ, if_neg (by simp [hb]), mul_one]

/-- `h_c` (event `48 + c`). -/
def hM (inp : ℕ → Word) (c : ℕ) : E2 := inE inp (aL + 104 + 2 * c)

def sHat : Q := .seq (.cstE 30 0 0) (forQ 163 32 (.seq (.cstE 40 1 0) (.seq sXpI (.seq (adr 166 (aL + 104) 2 163)
  (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))

theorem sHat_spec (x : QS) {P : ℕ → E2} (hP : ∀ k < 6, x.e (tPk + 2 * k) = P k) :
    At (fun y ↦ y.e 30 = ∑ c ∈ range 32, XpM P c * hM inp c ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
      (evalQ inp sHat x) := by
  unfold sHat
  refine sq (F_cstE x 30 0 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 32) (b := .seq (.cstE 40 1 0) (.seq sXpI
    (.seq (adr 166 (aL + 104) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI, adr, sXpI, sBit, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = ∑ c ∈ range j, XpM P c * hM inp c ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1, sum_range_zero]; exact cst_zero, fun c c1 c2 c3 ↦ f1 c c1⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2⟩
  refine sq (F_cstE y 40 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have hP2 : ∀ k < 6, y2.e (tPk + 2 * k) = P k := fun k hk ↦ by
    rw [f2 _ (by unfold tPk; omega), h2 _ (by unfold tPk; omega) (by unfold tPk; omega) (by unfold tPk; omega),
      hP k hk]
  refine sq (sXpI_spec y2 hj (by rw [i2]; exact hy) hP2) fun y3 ⟨e3, f3, g3⟩ ↦ ?_
  have hy3 : y3.i 163 = toWord j := by
    rw [g3 163 (by decide) (by decide) (by decide) (by decide) (by decide), i2, hy]
  refine sq (F_adr y3 hy3 (d := 166) (base := aL + 104) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 166 i4 (by unfold aL; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq1 (F_addE y6 30 30 40) fun y7 ⟨i7, e7, f7⟩ ↦ ⟨?_, fun c c1 c2 c3 ↦ ?_⟩
  · rw [e7, f6 30 (by decide), e6, f5 40 (by decide), f5 30 (by decide), e5, e4, e3, f3 30 (by decide) (by decide),
      f2 30 (by decide), e2, h1, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega),
      cst_one, one_mul, sum_range_succ, hM, show 2 * j + (aL + 104) = aL + 104 + 2 * j by omega]
  · rw [f7 c c1, f6 c c2, f5 c c3, e4, f3 c c2 c3, f2 c c2, h2 c c1 c2 c3]

/-- The `r_5..r_8` (events `19, 23, 27, 31`). -/
def rM (inp : ℕ → Word) (i : ℕ) : E2 := inE inp (aL + 38 + 8 * i)

/-- `V_u` (event `66 + u`). -/
def VM (inp : ℕ → Word) (u : ℕ) : E2 := inE inp (aL + 172 + 2 * u)

def sSV : Q := .seq (sEq (aL + 38) tE2) (forQ 163 15 (.seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
  (.seq (adr 166 (aL + 172) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))

theorem sSV_spec (x : QS) :
    At (fun y ↦ y.e 30 = x.e 30 + ∑ u ∈ range 15, eqm (rM inp) u * VM inp u ∧
      (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tE2 ≤ c ∧ c < tE2 + 32) → y.e c = x.e c))
      (evalQ inp sSV x) := by
  unfold sSV
  have hE : AZ tE2 := by unfold AZ tE2; omega
  refine sq (sEq_spec x (base := aL + 38) (by unfold Inp aL; omega) hE) fun y1 ⟨a1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 15) (b := .seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
    (.seq (adr 166 (aL + 172) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = x.e 30 + ∑ u ∈ range j, eqm (rM inp) u * VM inp u ∧
      (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → c ≠ 58 → c ≠ 60 → c ≠ 62 → ¬ (tE2 ≤ c ∧ c < tE2 + 32) → y.e c = x.e c) ∧
      Arr y tE2 (eqm (rM inp)))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [sum_range_zero, add_zero, f1 30 (by decide) (by decide) (by decide)
      (by unfold tE2; omega)],
      fun c c1 c2 c3 c4 c5 c6 c7 ↦ f1 c c4 c5 c6 c7, fun m hm ↦ by rw [a1 m hm]; rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2.1⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tE2) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 40 170 i4 (by unfold tE2; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have hy5 : y5.i 163 = toWord j := by rw [i5, f4 163 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y5 hy5 (d := 166) (base := aL + 172) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y6 ⟨e6, i6, f6⟩ ↦ ?_
  refine sq (F_ldE y6 42 166 i6 (by unfold aL; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_mulE y7 40 40 42) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  refine sq1 (F_addE y8 30 30 40) fun y9 ⟨i9, e9, f9⟩ ↦ ⟨?_, fun c c1 c2 c3 c4 c5 c6 c7 ↦ ?_, fun m hm ↦ ?_⟩
  · rw [e9, f8 30 (by decide), e8, f7 30 (by decide), f7 40 (by decide), e7, e6, f5 30 (by decide), e5, e4, h1,
      ldv_zone (by unfold Zw tE2; omega) (by unfold tE2; omega), e4, show 2 * j + tE2 = tE2 + 2 * j by omega,
      h3 j (by omega), ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega),
      sum_range_succ, VM, add_assoc, show 2 * j + (aL + 172) = aL + 172 + 2 * j by omega]
  · rw [f9 c c1, f8 c c2, f7 c c3, e6, f5 c c2, e4, h2 c c1 c2 c3 c4 c5 c6 c7]
  · rw [f9 _ (by unfold tE2; omega), f8 _ (by unfold tE2; omega), f7 _ (by unfold tE2; omega), e6,
      f5 _ (by unfold tE2; omega), e4, h3 m hm]

def sR58 : Q := .seq (.cstE 40 1 0) (.seq (forQ 164 4 (.seq (adr 170 (aL + 38) 8 164) (.seq (.ldE 42 170)
  (.mulE 40 40 42)))) (.seq (.invE 40 40) (.mulE 30 30 40)))

theorem sR58_spec (x : QS) :
    At (fun y ↦ y.e 30 = x.e 30 * (∏ i ∈ range 4, rM inp i)⁻¹ ∧ (∀ c, c ≠ 30 → c ≠ 40 → c ≠ 42 → y.e c = x.e c))
      (evalQ inp sR58 x) := by
  unfold sR58
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 164) (n := 4) (b := .seq (adr 170 (aL + 38) 8 164) (.seq (.ldE 42 170)
    (.mulE 40 40 42))) (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = ∏ i ∈ range j, rM inp i ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1, prod_range_zero]; exact cst_one, fun c c1 c2 ↦ f1 c c1⟩ ?_
  · refine sq (R := fun y ↦ y.e 40 = ∏ i ∈ range 4, rM inp i ∧ (∀ c, c ≠ 40 → c ≠ 42 → y.e c = x.e c)) H.1
      fun y2 ⟨a2, f2⟩ ↦ ?_
    refine sq (F_invE y2 40 40) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    refine sq1 (F_mulE y3 30 30 40) fun y4 ⟨i4, e4, f4⟩ ↦ ⟨?_, fun c c1 c2 c3 ↦ ?_⟩
    · rw [e4, e3, f3 30 (by decide), a2, f2 30 (by decide) (by decide)]
    · rw [f4 c c1, f3 c c2, f2 c c2 c3]
  rintro j hj y hy ⟨h1, h2⟩
  refine sq (F_adr y hy (d := 170) (base := aL + 38) (m := 8) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 170 i4 (by unfold aL; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6, e6, f6⟩ ↦ ⟨?_, fun c c1 c2 ↦ ?_⟩
  · rw [e6, e5, f5 40 (by decide), e4, h1, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega)
      (by unfold Zw aL; omega), prod_range_succ, rM, show 8 * j + (aL + 38) = aL + 38 + 8 * j by omega]
  · rw [f6 c c1, f5 c c2, e4, h2 c c1 c2]

/-- The machine's `V_15`. -/
def V15M (inp : ℕ → Word) (ζ : E2) : E2 :=
  (∑ c ∈ range 32, XpM (fun k ↦ PkM k ζ) c * hM inp c + ∑ u ∈ range 15, eqm (rM inp) u * VM inp u) *
    (∏ i ∈ range 4, rM inp i)⁻¹

def sV15 : Q := .seq sGam (.seq sPks (.seq sHat (.seq sSV sR58)))

/-- SF's prep scratch for `V_15`. -/
def InV (c : ℕ) : Prop := (tG ≤ c ∧ c < tG + 12) ∨ (tPk ≤ c ∧ c < tPk + 12) ∨ (tE2 ≤ c ∧ c < tE2 + 32)

theorem sV15_spec (x : QS) (h28 : x.e 28 = cEm) :
    At (fun y ↦ y.e 30 = V15M inp (x.e 24) ∧ (∀ c, 64 ≤ c → ¬ InV c → y.e c = x.e c)) (evalQ inp sV15 x) := by
  unfold sV15
  refine sq (sGam_spec x h28) fun y1 ⟨a1, f1⟩ ↦ ?_
  refine sq (sPks_spec y1 a1) fun y2 ⟨a2, f2⟩ ↦ ?_
  refine sq (sHat_spec y2 a2) fun y3 ⟨a3, f3⟩ ↦ ?_
  refine sq (sSV_spec y3) fun y4 ⟨a4, f4⟩ ↦ ?_
  refine sq1 (sR58_spec y4) fun y5 ⟨a5, f5⟩ ↦ ⟨?_, fun c c0 c1 ↦ ?_⟩
  · rw [a5, a4, a3, V15M, f1 24 (by decide) (by decide) (by decide) (by decide) (by unfold tG; omega)]
  · unfold InV at c1
    rw [f5 c (by omega) (by omega) (by omega), f4 c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), f3 c (by omega) (by omega) (by omega), f2 c (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), f1 c (by omega) (by omega) (by omega) (by omega) (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- `Y_k := ∑_{ℓ<16} Gw(QK k, ℓ) * E[ℓ]` (`sDot tE` on 16 lanes). -/
def sYk : Q :=
  forQ 163 1024 (.seq (adr 166 aXs 1 163) (.seq (.ldI 169 166) (.seq (sDot tE)
    (.seq (adr 166 tY 2 163) (.stE 166 34)))))

theorem sYk_spec (x : QS) {E : ℕ → E2} (hq : ∀ k < 1024, QK inp k < 2 ^ 17) (hE : Arr x tE E) :
    At (fun y ↦ (∀ k < 1024, y.e (tY + 2 * k) = ∑ ℓ ∈ range 16, Gw inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → ¬ (tY ≤ c ∧ c < tY + 2048) → y.e c = x.e c)) (evalQ inp sYk x) := by
  unfold sYk
  have H := forQ_spec (inp := inp) (r := 163) (n := 1024)
    (b := .seq (adr 166 aXs 1 163) (.seq (.ldI 169 166) (.seq (sDot tE) (.seq (adr 166 tY 2 163) (.stE 166 34)))))
    (by simp [wrI, adr, adr2, sDot, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, y.e (tY + 2 * k) = ∑ ℓ ∈ range 16, Gw inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c, c ≠ 34 → c ≠ 36 → c ≠ 38 → ¬ (tY ≤ c ∧ c < tY + 2048) → y.e c = x.e c))
    (fun _ _ _ _ h ↦ h) x ⟨fun _ h ↦ absurd h (by omega), fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2⟩
  refine sq (F_adr y hy (d := 166) (base := aXs) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldI y4 169 166 i4 (by unfold aXs; omega)) fun y5 ⟨e5, i5, f5⟩ ↦ ?_
  have hq5 : y5.i 169 = toWord (QK inp j) := by
    rw [i5, ldw_inp (by unfold Gd aXs; omega) (by unfold Zw aXs; omega), QK, show 1 * j + aXs = aXs + j by omega,
      toWord_toNat]
  have hz : Zw tE ∧ Zw (tE + 31) ∧ tE % 2 = 0 := by unfold Zw tE; omega
  refine sq (sDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6, f6, g6⟩ ↦ ?_
  have hy6 : y6.i 163 = toWord j := by
    rw [g6 163 (by decide) (by decide) (by decide) (by decide) (by decide), f5 163 (by decide),
      f4 163 (by decide) (by decide) (by decide), hy]
  have a3 : 2 * j + tY < 2 ^ 64 := by unfold tY; omega
  refine sq (F_adr y6 hy6 (d := 166) (base := tY) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  refine sq1 (F_stE y8 166 34 i8 a3 (by unfold Zw tY; omega) (by unfold tY; omega)) fun y9 ⟨i9, e9, f9⟩ ↦ ?_
  have hval : y8.e 34 = ∑ ℓ ∈ range 16, Gw inp (QK inp j) ℓ * E ℓ := by
    rw [e8, e6]
    refine sum_congr rfl fun ℓ hℓ ↦ congrArg _ ?_
    have hℓ' : ℓ < 16 := mem_range.1 hℓ
    rw [e5, e4, h2 _ (by unfold tE; omega) (by unfold tE; omega) (by unfold tE; omega) (by unfold tE tY; omega),
      hE ℓ hℓ']
  refine ⟨fun k hk ↦ ?_, fun c c1 c2 c3 c4 ↦ ?_⟩
  · rw [show tY + 2 * k = 2 * k + tY by omega]
    by_cases e : k = j
    · subst e; rw [e9, hval]
    · rw [f9 _ (by omega), e8, f6 _ (by unfold tY; omega) (by unfold tY; omega) (by unfold tY; omega), e5, e4,
        show 2 * k + tY = tY + 2 * k by omega, h1 k (by omega)]
  · rw [f9 _ (by omega), e8, f6 c c1 c2 c3, e5, e4, h2 c c1 c2 c3 c4]

end Lvm6.Whir.PQ.BLD.MQ
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module MF4 =====
section

/-!
# CN-MATSF phase F, part 4: `V(X) = Σ_u V_u X_u` (`X_u` the novel basis)
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The novel polynomial scratch. -/ def tP : ℕ := 1910305200
/-- `V`'s coefficients. -/ def tV : ℕ := 1910305400

/-- The machine's `W_i`. -/
noncomputable def WiM (i : ℕ) : E2[X] := ∏ v ∈ range (2 ^ i), (X + C (ptM v))

/-- The machine's `W_i(β_i)`. -/
def cBM (i : ℕ) : E2 := ∏ v ∈ range (2 ^ i), (ptM (2 ^ i) + ptM v)

/-- `tP := (X + point v)·tP` for `v < n` (`M = tZ`). -/
def sPW (n : ℕ) : Q := forQ 161 n (.seq (.ptE 48 161) (sSt tP tZ))

/-- The `E2` cells `42..58`. -/
def Rg (c : ℕ) : Prop := 42 ≤ c ∧ c ≤ 58

/-- The `E2` cells `48..56` (the step's). -/
def RgS (c : ℕ) : Prop := 48 ≤ c ∧ c ≤ 56

theorem sPW_spec (x : QS) {n : ℕ} {p : E2[X]} (hn : n ≤ 2 ^ 32) (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((∏ v ∈ range n, (X + C (ptM v))) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, ¬ RgS c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r) (evalQ inp (sPW n) x) := by
  unfold sPW
  have hZ' : AZ tZ := by unfold AZ tZ; omega
  have hP' : AZ tP := by unfold AZ tP; omega
  have H := forQ_spec (inp := inp) (r := 161) (n := n) (b := .seq (.ptE 48 161) (sSt tP tZ))
    (by simp [wrI, sSt, forQ, adr, inc]) (by decide) (by decide) (by omega)
    (fun j y ↦ Arr y tP ((∏ v ∈ range j, (X + C (ptM v)) : E2[X]) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, ¬ RgS c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧
      ∀ r, r ≠ 161 → r ≠ 164 → r ≠ 170 → r ≠ 167 → r ≠ 173 → r ≠ 174 → y.i r = x.i r)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun r e1 e2 e3 e4 e5 e6 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1, Function.update_of_ne e6]; exact h4 r e1 e2 e3 e4 e5 e6⟩)
    x ⟨by rw [prod_range_zero, one_mul]; exact hP, hZ, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  refine sq (F_ptE y 48 161 hy (by omega)) fun y1 ⟨i1, e1, f1⟩ ↦ ?_
  have t1 : Arr y1 tP ((∏ v ∈ range j, (X + C (ptM v)) : E2[X]) * p).coeff := fun m hm ↦ by
    rw [f1 _ (by unfold tP; omega), h1 m hm]
  have t2 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [f1 _ (by unfold tZ; omega), h2 m hm]
  refine sq1 (sSt_spec y1 hP' hZ' (by unfold tP tZ; omega) t1 t2) fun y2 ⟨a3, f3, g3⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, fun r r1 r2 r3 r4 r5 r6 ↦ ?_⟩
  · rw [a3 m hm, e1, prod_range_succ, mul_comm _ (X + C _), mul_assoc, ← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ; omega)
      (by unfold tP tZ; omega), t2 m hm]
  · unfold RgS at c1
    rw [f3 c (by omega) (by omega) (by omega) (by omega) c2, f1 c (by omega), h3 c (by unfold RgS; omega) c2]
  · rw [g3 r r2 r3 r4 r5 r6, i1, h4 r r1 r2 r3 r4 r5 r6]

/-- Bit `i` of `u` (`162`): `tP := W_i·tP`, `44 := 44·W_i(β_i)`. -/
def sNb (i : ℕ) : Q := .seq (.setI 175 (toWord i)) (sBit 162 175
  (.seq (sPW (2 ^ i)) (.seq (.setI 172 (toWord (2 ^ i))) (.seq (.ptE 46 172) (.seq (sProd 46 (2 ^ i) 42)
    (.mulE 44 44 42))))) (.setI 173 0))

theorem sNb_spec (x : QS) {i u : ℕ} {p : E2[X]} (hi : i < 4) (hu : u < 16) (hx : x.i 162 = toWord u)
    (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP (if u.testBit i then WiM i * p else p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      y.e 44 = x.e 44 * (if u.testBit i then cBM i else 1) ∧
      (∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162) (evalQ inp (sNb i) x) := by
  unfold sNb
  have hpi : 2 ^ i ≤ 8 := by
    have : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  refine sq (F_setI x 175 (toWord i)) fun y0 ⟨e0, i0, f0⟩ ↦ ?_
  have hu0 : y0.i 162 = toWord u := by rw [f0 162 (by decide), hx]
  refine F_bit y0 hu0 i0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (fun y1 ⟨b1, b2⟩ hb ↦ ?_) fun y1 ⟨b1, b2⟩ hb ↦ ?_
  · have hP1 : Arr y1 tP p.coeff := fun m hm ↦ by rw [b1, e0, hP m hm]
    have hZ1 : Arr y1 tZ (fun _ ↦ 0) := fun m hm ↦ by rw [b1, e0, hZ m hm]
    refine sq (sPW_spec y1 (by omega) hP1 hZ1) fun y2 ⟨a2, z2, f2, g2⟩ ↦ ?_
    refine sq (F_setI y2 172 _) fun y3 ⟨e3, i3, f3⟩ ↦ ?_
    refine sq (F_ptE y3 46 172 i3 (by omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
    refine sq (sProd_spec y4 (by omega) (by decide) (by decide) (by decide)) fun y5 ⟨e5, f5, g5⟩ ↦ ?_
    refine sq1 (F_mulE y5 44 44 42) fun y6 ⟨i6, e6, f6⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [f6 _ (by unfold tP; omega), f5 _ (by unfold tP; omega) (by unfold tP; omega), f4 _ (by unfold tP; omega),
        e3, a2 m hm, if_pos hb]; rfl
    · rw [f6 _ (by unfold tZ; omega), f5 _ (by unfold tZ; omega) (by unfold tZ; omega), f4 _ (by unfold tZ; omega),
        e3, z2 m hm]
    · rw [e6, e5, f5 44 (by decide) (by decide), f4 44 (by decide), e4, e3,
        f2 44 (by unfold RgS; omega) (by unfold tP; omega), b1, e0, if_pos hb, cBM]; rfl
    · unfold Rg at c1
      rw [f6 c (by omega), f5 c (by omega) (by omega), f4 c (by omega), e3, f2 c (by unfold RgS; omega) c2, b1, e0]
    · rw [i6, g5 162 (by decide) (by decide), i4, f3 162 (by decide),
        g2 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), b2 162 (by decide) (by decide),
        f0 162 (by decide)]
  · refine sq1 (F_setI y1 173 0) fun y6 ⟨e6, i6, f6⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [e6, b1, e0, if_neg (by simp [hb]), hP m hm]
    · rw [e6, b1, e0, hZ m hm]
    · rw [e6, b1, e0, if_neg (by simp [hb]), mul_one]
    · rw [e6, b1, e0]
    · rw [f6 162 (by decide), b2 162 (by decide) (by decide), f0 162 (by decide)]


theorem sNb_spec' (x : QS) {i u : ℕ} {p : E2[X]} (hi : i < 4) (hu : u < 16) (hx : x.i 162 = toWord u)
    (hP : Arr x tP p.coeff) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((if u.testBit i then WiM i else 1) * p).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      y.e 44 = (if u.testBit i then cBM i else 1) * x.e 44 ∧
      (∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162) (evalQ inp (sNb i) x) := by
  refine sq1 (sNb_spec x hi hu hx hP hZ) fun y ⟨a, b, c, d, e⟩ ↦ ⟨fun m hm ↦ ?_, b, ?_, d, e⟩
  · rw [a m hm]; split_ifs <;> simp
  · rw [c, mul_comm]

/-- `tV += w·tP` (`w` in `44`). -/
def sAcV : Q := forQ 164 16 (.seq (adr 170 tP 2 164) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr 167 tV 2 164) (.seq (.ldE 42 167) (.seq (.addE 42 42 40) (.stE 167 42)))))))

theorem sAcV_spec (x : QS) {a P : ℕ → E2} (hV : Arr x tV a) (hP : Arr x tP P) :
    At (fun y ↦ Arr y tV (fun m ↦ a m + x.e 44 * P m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162)
      (evalQ inp sAcV x) := by
  unfold sAcV
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 tP 2 164) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr 167 tV 2 164) (.seq (.ldE 42 167) (.seq (.addE 42 42 40) (.stE 167 42)))))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (tV + 2 * m) = if m < j then a m + x.e 44 * P m else a m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.i 162 = x.i 162)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by omega), hV m hm], fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], H.1.2⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tP) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tP; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have hy3 : y3.i 164 = toWord j := by rw [i3, i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y3 hy3 (d := 167) (base := tV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 167 i4 (by unfold tV; omega)) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  refine sq (F_addE y5 42 42 40) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  have hy6 : y6.i 167 = toWord (2 * j + tV) := by rw [i6, i5]; exact i4
  refine sq1 (F_stE y6 167 42 hy6 (by unfold tV; omega) (by unfold Zw tV; omega)
    (by unfold tV; omega)) fun y7 ⟨i7, e7, f7⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 c3 ↦ ?_, ?_⟩
  · by_cases e : m = j
    · subst e
      have v40 : y5.e 40 = P m * x.e 44 := by
        rw [f5 40 (by decide), e4, e3, e2, ldv_zone (by unfold Zw tP; omega) (by unfold tP; omega), f2 44 (by decide),
          e1, add_comm (2 * m), h2 _ (by unfold tP; omega) (by unfold tP; omega) (by unfold tP tV; omega),
          h2 44 (by decide) (by decide) (by unfold tV; omega), hP m hm]
      have v42 : y5.e 42 = a m := by
        rw [e5, ldv_zone (by unfold Zw tV; omega) (by unfold tV; omega), e4, f3 _ (by unfold tV; omega),
          f2 _ (by unfold tV; omega), e1, add_comm (2 * m), h1 m hm, if_neg (by omega)]
      rw [add_comm, e7, e6, v40, v42, if_pos (by omega), mul_comm (P m)]
    · rw [f7 _ (by omega), f6 _ (by unfold tV; omega), f5 _ (by unfold tV; omega), e4, f3 _ (by unfold tV; omega),
        f2 _ (by unfold tV; omega), e1, h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [f7 c (by omega), f6 c c2, f5 c c2, e4, f3 c c1, f2 c c1, e1, h2 c c1 c2 c3]
  · rw [i7, i6, i5, f4 162 (by decide) (by decide) (by decide), i3, i2, f1 162 (by decide) (by decide) (by decide), h3]

theorem F_iteS {P : QS → Prop} {r : ℕ} {p q t : Q} {x : QS} (h1 : x.i r ≠ 0 → At P (evalQ inp (.seq p t) x))
    (h2 : x.i r = 0 → At P (evalQ inp (.seq q t) x)) : At P (evalQ inp (.seq (.ite r p q) t) x) := by
  unfold At at *; rw [ev_seq, ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›

theorem sqL {P : QS → Prop} {a b t : Q} {x : QS} (h : At P (evalQ inp (.seq a (.seq b t)) x)) :
    At P (evalQ inp (.seq (.seq a b) t) x) := h

/-- The machine's novel polynomial `X_u` (up to its scalar). -/
noncomputable def NovM (u : ℕ) : E2[X] := ∏ i ∈ range 4, if u.testBit i then WiM i else 1

/-- The machine's scalar `Π_{bits} W_i(β_i)⁻¹`. -/
def scM (u : ℕ) : E2 := (∏ i ∈ range 4, if u.testBit i then cBM i else 1)⁻¹

/-- The machine's `V_u`. -/
def VuM (inp : ℕ → Word) (v15 : E2) (u : ℕ) : E2 := if u = 15 then v15 else VM inp u

def sVu : Q := .seq (sOneA tP) (.seq (.cstE 44 1 0) (.seq (sNb 0) (.seq (sNb 1) (.seq (sNb 2) (.seq (sNb 3)
  (.seq (.invE 44 44) (.seq (.setI 172 15) (.seq (.opI .xor 165 162 172)
  (.seq (.ite 165 (.seq (adr 166 (aL + 172) 2 162) (.ldE 46 166)) (.movE 46 30))
  (.seq (.mulE 44 44 46) sAcV))))))))))

theorem prod4 (g : ℕ → E2[X]) (p : E2[X]) : g 3 * (g 2 * (g 1 * (g 0 * p))) = (∏ i ∈ range 4, g i) * p := by
  simp only [prod_range_succ, prod_range_zero]; ring

theorem prod4' (g : ℕ → E2) (p : E2) : g 3 * (g 2 * (g 1 * (g 0 * p))) = (∏ i ∈ range 4, g i) * p := by
  simp only [prod_range_succ, prod_range_zero]; ring

theorem sVu_spec (x : QS) {u : ℕ} {A : E2[X]} (hu : u < 16) (hx : x.i 162 = toWord u) (hV : Arr x tV A.coeff)
    (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧
      y.e 30 = x.e 30 ∧ y.i 162 = x.i 162) (evalQ inp sVu x) := by
  unfold sVu
  have hP' : AZ tP := by unfold AZ tP; omega
  refine sq (sOneA_spec x hP') fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  refine sq (F_cstE y1 44 1 0) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have hu2 : y2.i 162 = toWord u := by
    rw [i2, g1 162 (by decide) (by decide) (by decide) (by decide), hx]
  have P2 : Arr y2 tP (1 : E2[X]).coeff := fun m hm ↦ by
    rw [f2 _ (by unfold tP; omega), a1 m hm, coeff_one]
  have Z2 : Arr y2 tZ (fun _ ↦ 0) := fun m hm ↦ by
    rw [f2 _ (by unfold tZ; omega), f1 _ (by unfold tZ; omega) (by unfold tZ tP; omega), hZ m hm]
  refine sq (sNb_spec' y2 (i := 0) (by omega) hu hu2 P2 Z2) fun y3 ⟨P3, Z3, c3, f3, g3⟩ ↦ ?_
  refine sq (sNb_spec' y3 (i := 1) (by omega) hu (g3.trans hu2) P3 Z3) fun y4 ⟨P4, Z4, c4, f4, g4⟩ ↦ ?_
  refine sq (sNb_spec' y4 (i := 2) (by omega) hu (g4.trans (g3.trans hu2)) P4 Z4) fun y5 ⟨P5, Z5, c5, f5, g5⟩ ↦ ?_
  refine sq (sNb_spec' y5 (i := 3) (by omega) hu (g5.trans (g4.trans (g3.trans hu2))) P5 Z5)
    fun y6 ⟨P6, Z6, c6, f6, g6⟩ ↦ ?_
  have fr6 : ∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → y6.e c = y2.e c := fun c h1 h2 ↦ by
    rw [f6 c h1 h2, f5 c h1 h2, f4 c h1 h2, f3 c h1 h2]
  refine sq (F_invE y6 44 44) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  refine sq (F_setI y7 172 15) fun y8 ⟨e8, i8, f8⟩ ↦ ?_
  refine sq (F_opI y8 .xor 165 162 172 (by decide) (by decide)) fun y9 ⟨e9, i9, f9⟩ ↦ ?_
  have hu9 : y9.i 165 = XOp.xor.eval (toWord u) (toWord 15) := by
    rw [i9, i8, f8 162 (by decide), i7, g6, g5, g4, g3, hu2]; rfl
  have x30 : y9.e 30 = x.e 30 := by
    rw [e9, e8, f7 30 (by decide), fr6 30 (by unfold Rg; omega) (by unfold tP; omega), f2 30 (by decide),
      f1 30 (by decide) (by unfold tP; omega)]
  have w9 : y9.e 44 = scM u := by
    rw [e9, e8, e7, c6, c5, c4, c3, e2, cst_one, scM]; simp only [prod_range_succ, prod_range_zero]; ring
  have P9 : Arr y9 tP (NovM u).coeff := fun m hm ↦ by
    have : ((if u.testBit 3 then WiM 3 else 1) * ((if u.testBit 2 then WiM 2 else 1) *
        ((if u.testBit 1 then WiM 1 else 1) * ((if u.testBit 0 then WiM 0 else 1) * 1))) : E2[X]) = NovM u := by
      simp only [NovM, prod_range_succ, prod_range_zero]; ring
    rw [e9, e8, f7 _ (by unfold tP; omega), P6 m hm, this]
  have V9 : Arr y9 tV A.coeff := fun m hm ↦ by
    rw [e9, e8, f7 _ (by unfold tV; omega), fr6 _ (by unfold Rg tV; omega) (by unfold tP tV; omega),
      f2 _ (by unfold tV; omega), f1 _ (by unfold tV; omega) (by unfold tP tV; omega), hV m hm]
  have fr9 : ∀ c, ¬ Rg c → ¬ (tP ≤ c ∧ c < tP + 32) → c ≠ 58 → y9.e c = x.e c := fun c h1 h2 h3 ↦ by
    rw [e9, e8, f7 c (by unfold Rg at h1; omega), fr6 c h1 h2, f2 c (by unfold Rg at h1; omega), f1 c h3 h2]
  have k : ∀ y10 : QS, (∀ c, c ≠ 46 → y10.e c = y9.e c) → y10.e 46 = VuM inp (x.e 30) u → y10.i 162 = y9.i 162 →
      At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧
      y.e 30 = x.e 30 ∧ y.i 162 = x.i 162) (evalQ inp (.seq (.mulE 44 44 46) sAcV) y10) := fun y10 f10 v10 g10 ↦ by
    refine sq (F_mulE y10 44 44 46) fun y11 ⟨i11, e11, f11⟩ ↦ ?_
    have V11 : Arr y11 tV A.coeff := fun m hm ↦ by
      rw [f11 _ (by unfold tV; omega), f10 _ (by unfold tV; omega), V9 m hm]
    have P11 : Arr y11 tP (NovM u).coeff := fun m hm ↦ by
      rw [f11 _ (by unfold tP; omega), f10 _ (by unfold tP; omega), P9 m hm]
    refine sq1 (sAcV_spec y11 V11 P11) fun y12 ⟨a12, f12, g12⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_,
      fun c c0 c1 c2 ↦ ?_, ?_, ?_⟩
    · rw [a12 m hm, e11, v10, f10 44 (by decide), w9, coeff_add, coeff_C_mul, mul_comm (scM u)]
    · rw [f12 _ (by unfold tZ; omega) (by unfold tZ; omega) (by unfold tZ tV; omega), f11 _ (by unfold tZ; omega),
        f10 _ (by unfold tZ; omega), e9, e8, f7 _ (by unfold tZ; omega), Z6 m hm]
    · rw [f12 c (by omega) (by omega) c2, f11 c (by omega), f10 c (by omega),
        fr9 c (by unfold Rg; omega) c1 (by omega)]
    · rw [f12 30 (by decide) (by decide) (by unfold tV; omega), f11 30 (by decide), f10 30 (by decide), x30]
    · rw [g12, i11, g10, f9 162 (by decide), f8 162 (by decide), i7, g6, g5, g4, g3, hu2, hx]
  refine F_iteS (fun h ↦ ?_) fun h ↦ ?_
  · rw [hu9, ne_eq, xor_ne (by omega) (by omega)] at h
    refine sqL (sq (F_adr y9 (j := u) (d := 166) (base := aL + 172) (m := 2) (by
      rw [f9 162 (by decide), f8 162 (by decide), i7, g6, g5, g4, g3, hu2]) (by decide) (by decide) (by decide)
      (by decide)) fun y10 ⟨e10, i10, f10⟩ ↦ ?_)
    refine sq (F_ldE y10 46 166 i10 (by unfold aL; omega)) fun y11 ⟨i11, e11, f11⟩ ↦ k y11 (fun c hc ↦ by
      rw [f11 c hc, e10]) ?_ (by rw [i11, f10 162 (by decide) (by decide) (by decide)])
    rw [e11, ldv_inp (by unfold Gd aL; omega) (by unfold Zw aL; omega) (by unfold Zw aL; omega), VuM, if_neg h, VM,
      show 2 * u + (aL + 172) = aL + 172 + 2 * u by omega]
  · rw [hu9, xor_ne (by omega) (by omega)] at h
    refine sq (F_movE y9 46 30) fun y10 ⟨i10, e10, f10⟩ ↦ k y10 f10 ?_ (by rw [i10])
    rw [e10, x30, VuM, if_pos h]


/-- The machine's `V(X)`. -/
noncomputable def VcM (inp : ℕ → Word) (v15 : E2) : E2[X] :=
  ∑ u ∈ range 16, C (VuM inp v15 u * scM u) * NovM u

def sVc : Q := .seq (sZero tV) (forQ 162 16 sVu)

theorem sVc_spec (x : QS) (hZ : Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (VcM inp (x.e 30)).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c)) (evalQ inp sVc x) := by
  unfold sVc
  have hV' : AZ tV := by unfold AZ tV; omega
  refine sq (sZero_spec x hV') fun y1 ⟨a1, f1, _⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := sVu)
    (by simp [wrI, sVu, sOneA, sZero, sNb, sBit, sPW, sSt, sProd, sAcV, forQ, adr, inc]) (by decide) (by decide)
    (by decide)
    (fun j y ↦ Arr y tV (∑ u ∈ range j, C (VuM inp (x.e 30) u * scM u) * NovM u).coeff ∧ Arr y tZ (fun _ ↦ 0) ∧
      (∀ c, 64 ≤ c → ¬ (tP ≤ c ∧ c < tP + 32) → ¬ (tV ≤ c ∧ c < tV + 32) → y.e c = x.e c) ∧ y.e 30 = x.e 30)
    (fun j y w1 w2 h ↦ h) y1 ⟨fun m hm ↦ by rw [a1 m hm, sum_range_zero, coeff_zero],
      fun m hm ↦ by rw [f1 _ (by unfold tZ; omega) (by unfold tZ tV; omega), hZ m hm],
      fun c c0 c1 c2 ↦ f1 c (by omega) c2, f1 30 (by decide) (by unfold tV; omega)⟩ ?_
  · exact ⟨H.1.1, H.1.2.1, H.1.2.2.1⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  refine sq1 (sVu_spec y hj hy h1 h2) fun z ⟨a, b, c, d, _⟩ ↦ ⟨fun m hm ↦ ?_, b, fun c' c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a m hm, h4, sum_range_succ]
  · rw [c c' c0 c1 c2, h3 c' c0 c1 c2]
  · rw [d, h4]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF5 =====
section

/-!
# CN-MATSF phase F, part 5: the residues `L_k = (w_k Π_{k'≠k} (X − X_k')) mod N`, `T_k = Y_k L_k`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The residue. -/ def tR : ℕ := 1910305600
/-- `T_k[m]` at `tT + 32k + 2m`. -/ def tT : ℕ := 1910310000

theorem mod_deg (z : E2) (p : E2[X]) : (p %ₘ Nz z).natDegree < 16 := by
  have := natDegree_modByMonic_lt p (Nz_monic z) (fun h ↦ by
    have := natDegree_Nz z; rw [h, natDegree_one] at this; omega)
  rwa [natDegree_Nz] at this

theorem C_mod (z w : E2) : (C w) %ₘ Nz z = C w := by
  rw [(modByMonic_eq_self_iff (Nz_monic z)).2]
  rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
  exact (degree_C_le).trans_lt (by exact_mod_cast (show (0 : ℕ) < 16 by omega))

theorem prod_stepP (f : ℕ → E2[X]) (k j : ℕ) : ∏ k' ∈ (range (j + 1)).erase k, f k' =
    if j = k then ∏ k' ∈ (range j).erase k, f k' else f j * ∏ k' ∈ (range j).erase k, f k' := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h, prod_insert (by simp)]

/-- The residue after `j` factors. -/
noncomputable def Rj (inp : ℕ → Word) (z : E2) (k j : ℕ) : E2[X] :=
  (C (WK inp k) * ∏ k' ∈ (range j).erase k, (X - C (XK inp k'))) %ₘ Nz z

def sRk : Q := forQ 161 1024 (.seq (.opI .xor 165 160 161)
  (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))

theorem sRk_spec (x : QS) {k : ℕ} {z : E2} (hk : k < 1024) (hx : x.i 160 = toWord k) (hN : Arr x tN (Nz z).coeff)
    (hR : Arr x tR (Rj inp z k 0).coeff) :
    At (fun y ↦ Arr y tR (Rj inp z k 1024).coeff ∧
      (∀ c, ¬ RgS c → ¬ (tR ≤ c ∧ c < tR + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160) (evalQ inp sRk x) := by
  unfold sRk
  have hR' : AZ tR := by unfold AZ tR; omega
  have hN' : AZ tN := by unfold AZ tN; omega
  have H := forQ_spec (inp := inp) (r := 161) (n := 1024) (b := .seq (.opI .xor 165 160 161)
    (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))
    (by simp [wrI, adr, sSt, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tR (Rj inp z k j).coeff ∧
      (∀ c, ¬ RgS c → ¬ (tR ≤ c ∧ c < tR + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨hR, fun _ _ _ ↦ rfl, rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_opI y .xor 165 160 161 (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  have fl : y1.i 165 = XOp.xor.eval (toWord k) (toWord j) := by rw [i1, h3, hx, hy]
  refine F_ite (fun h ↦ ?_) fun h ↦ ?_
  · rw [fl, ne_eq, xor_ne (by omega) (by omega)] at h
    have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
    refine sq (F_adr y1 (j := j) (d := 166) (base := aX) (m := 1) (by rw [f1 161 (by decide)]; exact hy)
      (by decide) (by decide) (by decide) (by decide)) fun y2 ⟨e2, i2, f2⟩ ↦ ?_
    refine sq (F_ldK y2 48 166 i2 a2) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
    have R3 : Arr y3 tR (Rj inp z k j).coeff := fun m hm ↦ by
      rw [f3 _ (by unfold tR; omega), e2, e1, h1 m hm]
    have N3 : Arr y3 tN (Nz z).coeff := fun m hm ↦ by
      rw [f3 _ (by unfold tN; omega), e2, e1, h2 _ (by unfold RgS tN; omega) (by unfold tN tR; omega), hN m hm]
    refine sq1 (sSt_spec y3 hR' hN' (by unfold tR tN; omega) R3 N3) fun y4 ⟨a4, f4, g4⟩ ↦
      ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · have hd : (Rj inp z k j).natDegree < 16 := mod_deg z _
      rw [a4 m hm, e3, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), ← step_mod z _ hd,
        Rj, Rj, mul_modByMonic_right, prod_stepP, if_neg (Ne.symm h), show 1 * j + aX = aX + j by omega]
      rw [mul_left_comm]; rfl
    · unfold RgS at c1
      rw [f4 c (by omega) (by omega) (by omega) (by omega) c2, f3 c (by omega), e2, e1, h2 c (by unfold RgS; omega) c2]
    · rw [g4 160 (by decide) (by decide) (by decide) (by decide) (by decide), i3,
        f2 160 (by decide) (by decide) (by decide), f1 160 (by decide), h3]
  · rw [fl, xor_ne (by omega) (by omega)] at h
    refine sq1 (F_setI y1 173 0) fun y2 ⟨e2, i2, f2⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
    · rw [e2, e1, h1 m hm, Rj, Rj, prod_stepP, if_pos h.symm]
    · rw [e2, e1, h2 c c1 c2]
    · rw [f2 160 (by decide), f1 160 (by decide), h3]


/-- `T_k[m] := Y_k·R[m]`. -/
def sTk : Q := forQ 162 16 (.seq (adr 170 tR 2 162) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr2 167 tT 32 160 2 162) (.stE 167 40)))))

theorem sTk_spec (x : QS) {k : ℕ} {R : ℕ → E2} (hk : k < 1024) (hx : x.i 160 = toWord k) (hR : Arr x tR R) :
    At (fun y ↦ (∀ m < 16, y.e (tT + 32 * k + 2 * m) = x.e 44 * R m) ∧
      (∀ c, c ≠ 40 → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
      (evalQ inp sTk x) := by
  unfold sTk
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr 170 tR 2 162) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr2 167 tT 32 160 2 162) (.stE 167 40)))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j, y.e (tT + 32 * k + 2 * m) = x.e 44 * R m) ∧
      (∀ c, c ≠ 40 → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧ y.i 160 = x.i 160)
    (fun j y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro j hj y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tR) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tR; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  have k3 : y3.i 160 = toWord k := by rw [i3, i2, f1 160 (by decide) (by decide) (by decide), h3, hx]
  have j3 : y3.i 162 = toWord j := by rw [i3, i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr2 y3 k3 j3 (d := 167) (base := tT) (m1 := 32) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq1 (F_stE y4 167 40 i4 (by unfold tT; omega) (by unfold Zw tT; omega) (by unfold tT; omega))
    fun y5 ⟨i5, e5, f5⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_, ?_⟩
  · by_cases e : m = j
    · subst e
      rw [show tT + 32 * k + 2 * m = 32 * k + tT + 2 * m by omega, e5, e4, e3, e2, f2 44 (by decide), e1,
        ldv_zone (by unfold Zw tR; omega) (by unfold tR; omega), e1, show 2 * m + tR = tR + 2 * m by omega,
        h2 _ (by unfold tR; omega) (by unfold tR tT; omega), hR m hj, h2 44 (by decide) (by unfold tT; omega),
        mul_comm]
    · rw [f5 _ (by omega), e4, f3 _ (by unfold tT; omega), f2 _ (by unfold tT; omega), e1, h1 m (by omega)]
  · rw [f5 c (by omega), e4, f3 c c1, f2 c c1, e1, h2 c c1 c2]
  · rw [i5, f4 160 (by decide) (by decide) (by decide), i3, i2, f1 160 (by decide) (by decide) (by decide), h3]

def sMk : Q := .seq (sZero tR) (.seq (adr 166 aW 1 160) (.seq (.ldK 58 166) (.seq (.setI 170 (toWord tR))
  (.seq (.stE 170 58) (.seq sRk (.seq (adr 166 tY 2 160) (.seq (.ldE 44 166) sTk)))))))

theorem sMk_spec (x : QS) {k : ℕ} {z : E2} {Y : ℕ → E2} (hk : k < 1024) (hx : x.i 160 = toWord k)
    (hN : Arr x tN (Nz z).coeff) (hY : x.e (tY + 2 * k) = Y k) :
    At (fun y ↦ (∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1024).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT + 32 * k ≤ c ∧ c < tT + 32 * k + 32) → y.e c = x.e c) ∧
      y.i 160 = x.i 160) (evalQ inp sMk x) := by
  unfold sMk
  have hR' : AZ tR := by unfold AZ tR; omega
  refine sq (sZero_spec x hR') fun y1 ⟨a1, f1, g1⟩ ↦ ?_
  have k1 : y1.i 160 = toWord k := by rw [g1 160 (by decide) (by decide) (by decide) (by decide), hx]
  have a2 : 1 * k + aW < 2 ^ 64 := by unfold aW; omega
  refine sq (F_adr y1 k1 (d := 166) (base := aW) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y2 ⟨e2, i2, f2⟩ ↦ ?_
  refine sq (F_ldK y2 58 166 i2 a2) fun y3 ⟨i3, e3, f3⟩ ↦ ?_
  refine sq (F_setI y3 170 (toWord tR)) fun y4 ⟨e4, i4, f4⟩ ↦ ?_
  refine sq (F_stE y4 170 58 (a := tR) i4 (by unfold tR; omega) (by unfold Zw tR; omega) (by unfold tR; omega))
    fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have k5 : y5.i 160 = toWord k := by
    rw [i5, f4 160 (by decide), i3, f2 160 (by decide) (by decide) (by decide), k1]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by unfold tN tR; omega), e4, f3 _ (by unfold tN; omega), e2, f1 _ (by unfold tN; omega)
      (by unfold tN tR; omega), hN m hm]
  have R5 : Arr y5 tR (Rj inp z k 0).coeff := fun m hm ↦ by
    rw [Rj, Finset.range_zero, erase_empty, prod_empty, mul_one, C_mod, coeff_C]
    by_cases e : m = 0
    · subst e; rw [if_pos rfl, mul_zero, add_zero, e5, e4, e3, ldk_inp (by unfold Gd aW; omega)
        (by unfold Zw aW; omega), WK, show 1 * k + aW = aW + k by omega]
    · rw [if_neg e, f5 _ (by omega), e4, f3 _ (by unfold tR; omega), e2, a1 m hm]
  refine sq (sRk_spec y5 hk k5 N5 R5) fun y6 ⟨a6, f6, g6⟩ ↦ ?_
  have k6 : y6.i 160 = toWord k := by rw [g6, k5]
  have a7 : 2 * k + tY < 2 ^ 64 := by unfold tY; omega
  refine sq (F_adr y6 k6 (d := 166) (base := tY) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y7 ⟨e7, i7, f7⟩ ↦ ?_
  refine sq (F_ldE y7 44 166 i7 a7) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have k8 : y8.i 160 = toWord k := by rw [i8, f7 160 (by decide) (by decide) (by decide), k6]
  have R8 : Arr y8 tR (Rj inp z k 1024).coeff := fun m hm ↦ by
    rw [f8 _ (by unfold tR; omega), e7, a6 m hm]
  -- the frame up to `y6`, away from the registers, `tR`
  have fr6 : ∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → y6.e c = x.e c := fun c c0 c1 ↦ by
    rw [f6 c (by unfold RgS; omega) c1, f5 c (by unfold tR at *; omega), e4, f3 c (by omega), e2, f1 c (by omega) c1]
  refine sq1 (sTk_spec y8 hk k8 R8) fun y9 ⟨a9, f9, g9⟩ ↦ ⟨fun m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a9 m hm, e8, ldv_zone (by unfold Zw tY; omega) (by unfold tY; omega), e7,
      fr6 _ (by unfold tY; omega) (by unfold tY tR; omega), show 2 * k + tY = tY + 2 * k by omega, hY]
  · rw [f9 c (by omega) c2, f8 c (by omega), e7, fr6 c c0 c1]
  · rw [g9, k8, hx]

/-- **The residues**: `T_k = Y_k · L_k` for `k < 1024`. -/
def sMain : Q := forQ 160 1024 sMk

theorem sMain_spec (x : QS) {z : E2} {Y : ℕ → E2} (hN : Arr x tN (Nz z).coeff)
    (hY : ∀ k < 1024, x.e (tY + 2 * k) = Y k) :
    At (fun y ↦ (∀ k < 1024, ∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1024).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT ≤ c ∧ c < tT + 32768) → y.e c = x.e c))
      (evalQ inp sMain x) := by
  unfold sMain
  have H := forQ_spec (inp := inp) (r := 160) (n := 1024) (b := sMk)
    (by simp [wrI, sMk, sZero, sRk, sSt, sTk, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j, ∀ m < 16, y.e (tT + 32 * k + 2 * m) = Y k * (Rj inp z k 1024).coeff m) ∧
      (∀ c, 64 ≤ c → ¬ (tR ≤ c ∧ c < tR + 32) → ¬ (tT ≤ c ∧ c < tT + 32 * j) → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun k h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, fun c c0 c1 c2 ↦ H.1.2 c c0 c1 (by omega)⟩
  rintro j hj y hy ⟨h1, h2⟩
  have hN' : Arr y tN (Nz z).coeff := fun m hm ↦ by
    rw [h2 _ (by unfold tN; omega) (by unfold tN tR; omega) (by unfold tN tT; omega), hN m hm]
  have hY' : y.e (tY + 2 * j) = Y j := by
    rw [h2 _ (by unfold tY; omega) (by unfold tY tR; omega) (by unfold tY tT; omega), hY j hj]
  refine sq1 (sMk_spec y hj hy hN' hY') fun y1 ⟨a1, f1, _⟩ ↦ ⟨fun k hk m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_⟩
  · by_cases e : k = j
    · subst e; exact a1 m hm
    · rw [f1 _ (by unfold tT; omega) (by unfold tT tR; omega) (by omega), h1 k (by omega) m hm]
  · rw [f1 c c0 c1 (by omega), h2 c c0 c1 (by omega)]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF6 =====
section

/-!
# CN-MATSF phase F, part 6: the fold rows `Σ_k X_k^j T_k[m] + ((X^j V) mod N)[m]`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- `(X^j V) mod N`. -/ def tU : ℕ := 1910305800
/-- The row accumulator. -/ def tAc : ℕ := 1910309200

/-- `T_k[m]`'s cell. -/
def tTc (k m : ℕ) : ℕ := tT + 32 * k + 2 * m

theorem tTc_lt {k m : ℕ} (hk : k < 1024) (hm : m < 16) : tT ≤ tTc k m ∧ tTc k m < tT + 32768 ∧ tTc k m % 2 = 0 := by
  unfold tTc tT; omega

theorem tTc_inj {k m k' m' : ℕ} (hm : m < 16) (hm' : m' < 16) (h : tTc k m = tTc k' m') : k = k' ∧ m = m' := by
  unfold tTc at h; omega

def sAk : Q := forQ 162 16 (.seq (adr2 167 tT 32 160 2 162) (.seq (.ldE 40 167) (.seq (adr 170 tAc 2 162)
  (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44) (.stE 167 40))))))))

theorem sAk_spec (x : QS) {k : ℕ} {a T : ℕ → E2} (hk : k < 1024) (hx : x.i 160 = toWord k) (hA : Arr x tAc a)
    (hT : ∀ m < 16, x.e (tTc k m) = T m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + T m) ∧ (∀ m < 16, y.e (tTc k m) = T m * x.e 44) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ (∃ m < 16, c = tTc k m) → y.e c = x.e c) ∧
      y.i 160 = x.i 160 ∧ y.i 163 = x.i 163) (evalQ inp sAk x) := by
  unfold sAk
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr2 167 tT 32 160 2 162) (.seq (.ldE 40 167)
    (.seq (adr 170 tAc 2 162) (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44)
    (.stE 167 40))))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16, y.e (tAc + 2 * m) = if m < j then a m + T m else a m) ∧
      (∀ m < 16, y.e (tTc k m) = if m < j then T m * x.e 44 else T m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ (∃ m < 16, c = tTc k m) → y.e c = x.e c) ∧
      y.i 160 = x.i 160 ∧ y.i 163 = x.i 163)
    (fun j y w1 w2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by omega), hA m hm], fun m hm ↦ by rw [if_neg (by omega), hT m hm],
      fun _ _ _ _ _ ↦ rfl, rfl, rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm, if_pos hm], fun m hm ↦ by rw [H.1.2.1 m hm, if_pos hm], H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  have k0 : y.i 160 = toWord k := by rw [h4, hx]
  obtain ⟨t1, t2, t3⟩ := tTc_lt hk hj
  refine sq (F_adr2 y k0 hy (d := 167) (base := tT) (m1 := 32) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 167 i1 (by unfold tT; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have j2 : y2.i 162 = toWord j := by rw [i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 j2 (d := 170) (base := tAc) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 170 i3 (by unfold tAc; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_addE y4 42 42 40) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have i5' : y5.i 170 = toWord (2 * j + tAc) := by rw [i5, i4]; exact i3
  refine sq (F_stE y5 170 42 i5' (by unfold tAc; omega) (by unfold Zw tAc; omega)
    (by unfold tAc; omega)) fun y6 ⟨i6, e6, f6⟩ ↦ ?_
  refine sq (F_mulE y6 40 40 44) fun y7 ⟨i7, e7, f7⟩ ↦ ?_
  have i7' : y7.i 167 = toWord (32 * k + tT + 2 * j) := by
    rw [i7, i6, i5, i4, f3 167 (by decide) (by decide) (by decide), i2, i1]
  have z7 : Zw (32 * k + tT + 2 * j) := by unfold Zw tT; omega
  refine sq1 (F_stE y7 167 40 i7' (by unfold tT; omega) z7 (by unfold tT; omega)) fun y8 ⟨i8, e8, f8⟩ ↦ ?_
  have ce : 32 * k + tT + 2 * j = tTc k j := by unfold tTc; omega
  have v40 : y2.e 40 = T j := by
    rw [e2, ldv_zone z7 (by unfold tT; omega), e1, ce, h2 j hj, if_neg (by omega)]
  have v42 : y4.e 42 = a j := by
    rw [e4, ldv_zone (by unfold Zw tAc; omega) (by unfold tAc; omega), e3, f2 _ (by unfold tAc; omega), e1,
      show 2 * j + tAc = tAc + 2 * j by omega, h1 j hj, if_neg (by omega)]
  have s5 : y5.e 42 = a j + T j := by rw [e5, v42, f4 40 (by decide), e3, v40]
  have x44 : y.e 44 = x.e 44 := h3 44 (by decide) (by decide) (by unfold tAc; omega)
    (fun ⟨m', _, h⟩ ↦ by unfold tTc tT at h; omega)
  have s7 : y7.e 40 = T j * x.e 44 := by
    rw [e7, f6 40 (by unfold tAc; omega), f6 44 (by unfold tAc; omega), f5 40 (by decide), f5 44 (by decide),
      f4 40 (by decide), f4 44 (by decide), e3, v40, f2 44 (by decide), e1, x44]
  have fr8 : ∀ c, c ≠ 40 → c ≠ 42 → c ≠ 2 * j + tAc → c ≠ tTc k j → y8.e c = y.e c := fun c c1 c2 c3 c4 ↦ by
    rw [f8 c (by rw [ce]; exact c4), f7 c c1, f6 c c3, f5 c c2, f4 c c2, e3, f2 c c1, e1]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun c c1 c2 c3 c4 ↦ ?_, ?_, ?_⟩
  · have := tTc_lt hk hj
    by_cases e : m = j
    · subst e
      rw [f8 _ (by rw [ce]; unfold tTc tAc tT; omega), f7 _ (by unfold tAc; omega),
        show tAc + 2 * m = 2 * m + tAc by omega, e6, s5, if_pos (by omega)]
    · rw [fr8 _ (by unfold tAc; omega) (by unfold tAc; omega) (by omega) (by unfold tTc tAc tT; omega), h1 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · have := tTc_lt hk hm
    by_cases e : m = j
    · subst e
      rw [← ce, e8, s7, if_pos (by omega)]
    · rw [fr8 _ (by unfold tT at this; omega) (by unfold tT at this; omega) (by unfold tTc tAc tT; omega) (fun h ↦ e (tTc_inj hm hj h).2), h2 m hm]
      by_cases e' : m < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [fr8 c c1 c2 (fun h ↦ c3 (by unfold tAc at *; omega)) (fun h ↦ c4 ⟨j, hj, h⟩), h3 c c1 c2 c3 c4]
  · rw [i8, i7, i6, i5, i4, f3 160 (by decide) (by decide) (by decide), i2, f1 160 (by decide) (by decide)
      (by decide), h4]
  · rw [i8, i7, i6, i5, i4, f3 163 (by decide) (by decide) (by decide), i2, f1 163 (by decide) (by decide)
      (by decide), h5]


def sAll : Q := forQ 160 1024 (.seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))

/-- The `T` region. -/
def InT (c : ℕ) : Prop := tT ≤ c ∧ c < tT + 32768

theorem sAll_spec (x : QS) {a : ℕ → E2} {T : ℕ → ℕ → E2} (hA : Arr x tAc a)
    (hT : ∀ k < 1024, ∀ m < 16, x.e (tTc k m) = T k m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + ∑ k ∈ range 1024, T k m) ∧
      (∀ k < 1024, ∀ m < 16, y.e (tTc k m) = T k m * XK inp k) ∧
      (∀ c, 64 ≤ c → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ InT c → y.e c = x.e c) ∧ y.i 163 = x.i 163)
      (evalQ inp sAll x) := by
  unfold sAll
  have H := forQ_spec (inp := inp) (r := 160) (n := 1024) (b := .seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))
    (by simp [wrI, adr, adr2, sAk, forQ, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tAc (fun m ↦ a m + ∑ k ∈ range j, T k m) ∧
      (∀ k < 1024, ∀ m < 16, y.e (tTc k m) = if k < j then T k m * XK inp k else T k m) ∧
      (∀ c, 64 ≤ c → ¬ (tAc ≤ c ∧ c < tAc + 32) → ¬ InT c → y.e c = x.e c) ∧ y.i 163 = x.i 163)
    (fun j y w1 w2 ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4⟩)
    x ⟨fun m hm ↦ by simp only [sum_range_zero, add_zero]; exact hA m hm, fun k hk m hm ↦ by rw [if_neg (by omega), hT k hk m hm],
      fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, fun k hk m hm ↦ by rw [H.1.2.1 k hk m hm, if_pos hk], H.1.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4⟩
  have a2 : 1 * j + aX < 2 ^ 64 := by unfold aX; omega
  refine sq (F_adr y hy (d := 166) (base := aX) (m := 1) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldK y1 44 166 i1 a2) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have A2 : Arr y2 tAc (fun m ↦ a m + ∑ k ∈ range j, T k m) := fun m hm ↦ by
    rw [f2 _ (by unfold tAc; omega), e1, h1 m hm]
  have T2 : ∀ m < 16, y2.e (tTc j m) = T j m := fun m hm ↦ by
    have := tTc_lt hj hm
    rw [f2 _ (by unfold tT at this; omega), e1, h2 j hj m hm, if_neg (by omega)]
  refine sq1 (sAk_spec y2 hj (by rw [i2, f1 160 (by decide) (by decide) (by decide)]; exact hy) A2 T2)
    fun y3 ⟨a3, t3, f3, g3, k3⟩ ↦ ⟨fun m hm ↦ ?_, fun k hk m hm ↦ ?_, fun c c0 c1 c2 ↦ ?_, ?_⟩
  · rw [a3 m hm]; dsimp only; rw [sum_range_succ, add_assoc]
  · have := tTc_lt hk hm
    by_cases e : k = j
    · subst e
      rw [t3 m hm, e2, ldk_inp (by unfold Gd aX; omega) (by unfold Zw aX; omega), if_pos (by omega), XK,
        show 1 * k + aX = aX + k by omega]
    · rw [f3 _ (by unfold tT at this; omega) (by unfold tT at this; omega) (by unfold tT at this; unfold tAc; omega)
        (fun ⟨m', hm', h⟩ ↦ e (tTc_inj hm hm' h).1), f2 _ (by unfold tT at this; omega), e1, h2 k hk m hm]
      by_cases e' : k < j
      · rw [if_pos e', if_pos (by omega)]
      · rw [if_neg e', if_neg (by omega)]
  · rw [f3 c (by omega) (by omega) c1 (fun ⟨m', hm', h⟩ ↦ c2 (by have := tTc_lt hj hm'; rw [h]; exact ⟨this.1,
      this.2.1⟩)), f2 c (by omega), e1, h3 c c0 c1 c2]
  · rw [k3, i2, f1 163 (by decide) (by decide) (by decide), h4]

/-- The fold rows' base `mStage + 2·513·116`. -/ def aR : ℕ := 1910086176

/-- The stage cell of fold row `m`, column `j`. -/
def stc (m j : ℕ) : ℕ := aR + 1026 * m + 2 * j

def sOut : Q := forQ 162 16 (.seq (adr 170 tAc 2 162) (.seq (.ldE 40 170) (.seq (adr 167 tU 2 162)
  (.seq (.ldE 42 167) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 1026 162 2 163) (.stE 168 40)))))))

theorem sOut_spec (x : QS) {j : ℕ} {A U : ℕ → E2} (hj : j < 513) (hx : x.i 163 = toWord j) (hA : Arr x tAc A)
    (hU : Arr x tU U) :
    At (fun y ↦ (∀ m < 16, y.e (stc m j) = A m + U m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (∃ m < 16, c = stc m j) → y.e c = x.e c) ∧ y.i 163 = x.i 163)
      (evalQ inp sOut x) := by
  unfold sOut
  have H := forQ_spec (inp := inp) (r := 162) (n := 16) (b := .seq (adr 170 tAc 2 162) (.seq (.ldE 40 170)
    (.seq (adr 167 tU 2 162) (.seq (.ldE 42 167) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 1026 162 2 163)
    (.stE 168 40)))))))
    (by simp [wrI, adr, adr2]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i, y.e (stc m j) = A m + U m) ∧
      (∀ c, c ≠ 40 → c ≠ 42 → ¬ (∃ m < 16, c = stc m j) → y.e c = x.e c) ∧ y.i 163 = x.i 163)
    (fun i y w1 w2 ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ _ ↦ rfl, rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro i hi y hy ⟨h1, h2, h3⟩
  refine sq (F_adr y hy (d := 170) (base := tAc) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tAc; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have i2' : y2.i 162 = toWord i := by rw [i2, f1 162 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 i2' (d := 167) (base := tU) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 167 i3 (by unfold tU; omega)) fun y4 ⟨i4, e4, f4⟩ ↦ ?_
  refine sq (F_addE y4 40 40 42) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have i5a : y5.i 162 = toWord i := by rw [i5, i4, f3 162 (by decide) (by decide) (by decide), i2']
  have i5b : y5.i 163 = toWord j := by
    rw [i5, i4, f3 163 (by decide) (by decide) (by decide), i2, f1 163 (by decide) (by decide) (by decide), h3, hx]
  refine sq (F_adr2 y5 i5a i5b (d := 168) (base := aR) (m1 := 1026) (m2 := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y6 ⟨e6, i6, f6⟩ ↦ ?_
  have ce : 1026 * i + aR + 2 * j = stc i j := by unfold stc; omega
  refine sq1 (F_stE y6 168 40 i6 (by unfold aR; omega) (by unfold Zw aR; omega) (by unfold aR; omega))
    fun y7 ⟨i7, e7, f7⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 c3 ↦ ?_, ?_⟩
  · by_cases e : m = i
    · subst e
      have vA : y2.e 40 = A m := by
        rw [e2, ldv_zone (by unfold Zw tAc; omega) (by unfold tAc; omega), e1,
          h2 _ (by unfold tAc; omega) (by unfold tAc; omega) (fun ⟨m', _, h⟩ ↦ by unfold stc aR tAc at h; omega),
          show 2 * m + tAc = tAc + 2 * m by omega, hA m (by omega)]
      have vU : y4.e 42 = U m := by
        rw [e4, ldv_zone (by unfold Zw tU; omega) (by unfold tU; omega), e3, f2 _ (by unfold tU; omega), e1,
          h2 _ (by unfold tU; omega) (by unfold tU; omega) (fun ⟨m', _, h⟩ ↦ by unfold stc aR tU at h; omega),
          show 2 * m + tU = tU + 2 * m by omega, hU m (by omega)]
      rw [← ce, e7, e6, e5, vU, f4 40 (by decide), e3, vA]
    · rw [f7 _ (by unfold stc aR; omega), e6, f5 _ (by unfold stc aR; omega), f4 _ (by unfold stc aR; omega), e3,
        f2 _ (by unfold stc aR; omega), e1, h1 m (by omega)]
  · rw [f7 c (fun h ↦ c3 ⟨i, hi, h.trans ce⟩), e6, f5 c c1, f4 c c2, e3, f2 c c1, e1, h2 c c1 c2 c3]
  · rw [i7, f6 163 (by decide) (by decide) (by decide), i5b, hx]

def sCp : Q := forQ 164 16 (.seq (adr 170 tV 2 164) (.seq (.ldE 40 170) (.seq (adr 167 tU 2 164) (.stE 167 40))))

theorem sCp_spec (x : QS) {V : ℕ → E2} (hV : Arr x tV V) :
    At (fun y ↦ Arr y tU V ∧ (∀ c, c ≠ 40 → ¬ (tU ≤ c ∧ c < tU + 32) → y.e c = x.e c)) (evalQ inp sCp x) := by
  unfold sCp
  have H := forQ_spec (inp := inp) (r := 164) (n := 16) (b := .seq (adr 170 tV 2 164) (.seq (.ldE 40 170)
    (.seq (adr 167 tU 2 164) (.stE 167 40))))
    (by simp [wrI, adr]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i, y.e (tU + 2 * m) = V m) ∧ (∀ c, c ≠ 40 → ¬ (tU ≤ c ∧ c < tU + 32) → y.e c = x.e c))
    (fun i y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by omega), fun _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1, H.1.2⟩
  rintro i hi y hy ⟨h1, h2⟩
  refine sq (F_adr y hy (d := 170) (base := tV) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1, i1, f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tV; omega)) fun y2 ⟨i2, e2, f2⟩ ↦ ?_
  have i2' : y2.i 164 = toWord i := by rw [i2, f1 164 (by decide) (by decide) (by decide), hy]
  refine sq (F_adr y2 i2' (d := 167) (base := tU) (m := 2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3, i3, f3⟩ ↦ ?_
  refine sq1 (F_stE y3 167 40 i3 (by unfold tU; omega) (by unfold Zw tU; omega) (by unfold tU; omega))
    fun y4 ⟨i4, e4, f4⟩ ↦ ⟨fun m hm ↦ ?_, fun c c1 c2 ↦ ?_⟩
  · by_cases e : m = i
    · subst e
      rw [show tU + 2 * m = 2 * m + tU by omega, e4, e3, e2, ldv_zone (by unfold Zw tV; omega) (by unfold tV; omega),
        e1, h2 _ (by unfold tV; omega) (by unfold tV tU; omega), show 2 * m + tV = tV + 2 * m by omega,
        hV m (by omega)]
    · rw [f4 _ (by omega), e3, f2 _ (by unfold tU; omega), e1, h1 m (by omega)]
  · rw [f4 c (by omega), e3, f2 c c1, e1, h2 c c1 c2]


-- (tactic `qo` expanded in place at its uses)

def sRF : Q := .seq sCp (forQ 163 513 (.seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN))))))

theorem stc_lt {m j : ℕ} (hm : m < 16) (hj : j < 513) : aR ≤ stc m j ∧ stc m j < 1910102592 ∧ stc m j % 2 = 0 := by
  unfold stc aR; omega

theorem stc_inj {m j m' j' : ℕ} (hj : j < 513) (hj' : j' < 513) (h : stc m j = stc m' j') : m = m' ∧ j = j' := by
  unfold stc at h; omega

theorem sRF_spec (x : QS) {V : E2[X]} {z : E2} {T : ℕ → ℕ → E2} (hVd : V.natDegree < 16) (hV : Arr x tV V.coeff)
    (hN : Arr x tN (Nz z).coeff) (hT : ∀ k < 1024, ∀ m < 16, x.e (tTc k m) = T k m) :
    At (fun y ↦ (∀ m < 16, ∀ j < 513, y.e (stc m j) =
        ∑ k ∈ range 1024, XK inp k ^ j * T k m + ((X ^ j * V) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c)) (evalQ inp sRF x) := by
  unfold sRF
  have hAc : AZ tAc := by unfold AZ tAc; omega
  have hU' : AZ tU := by unfold AZ tU; omega
  have hN' : AZ tN := by unfold AZ tN; omega
  refine sq (sCp_spec x hV) fun y1 ⟨a1, f1⟩ ↦ ?_
  have H := forQ_spec (inp := inp) (r := 163) (n := 513)
    (b := .seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN)))))
    (by simp [wrI, sZero, sAll, sAk, sOut, sSt, forQ, adr, adr2, inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 1024, ∀ m < 16, y.e (tTc k m) = XK inp k ^ j * T k m) ∧
      Arr y tU ((X ^ j * V) %ₘ Nz z).coeff ∧ Arr y tN (Nz z).coeff ∧
      (∀ j' < j, ∀ m < 16, y.e (stc m j') =
        ∑ k ∈ range 1024, XK inp k ^ j' * T k m + ((X ^ j' * V) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨fun k hk m hm ↦ by
        have := tTc_lt hk hm
        rw [f1 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), pow_zero, one_mul, hT k hk m hm],
      fun m hm ↦ by
        rw [a1 m hm, pow_zero, one_mul, (modByMonic_eq_self_iff (Nz_monic z)).2]
        rw [degree_eq_natDegree (Nz_monic z).ne_zero, natDegree_Nz]
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast hVd),
      fun m hm ↦ by rw [f1 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), hN m hm],
      fun j h ↦ absurd h (by omega), fun c c0 c1 ↦ f1 c (by omega) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))⟩ ?_
  · exact ⟨fun m hm j hj ↦ H.1.2.2.2.1 j hj m hm, H.1.2.2.2.2⟩
  rintro j hj y hy ⟨h1, h2, h3, h4, h5⟩
  refine sq (sZero_spec y hAc) fun y2 ⟨a2, f2, g2⟩ ↦ ?_
  have T2 : ∀ k < 1024, ∀ m < 16, y2.e (tTc k m) = XK inp k ^ j * T k m := fun k hk m hm ↦ by
    have := tTc_lt hk hm
    rw [f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h1 k hk m hm]
  refine sq (sAll_spec y2 a2 T2) fun y3 ⟨a3, t3, f3, g3⟩ ↦ ?_
  have j3 : y3.i 163 = toWord j := by rw [g3, g2 163 (by decide) (by decide) (by decide) (by decide), hy]
  have U3 : Arr y3 tU ((X ^ j * V) %ₘ Nz z).coeff := fun m hm ↦ by
    rw [f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h2 m hm]
  refine sq (sOut_spec y3 hj j3 a3 U3) fun y4 ⟨a4, f4, g4⟩ ↦ ?_
  refine sq (F_cstE y4 48 0 0) fun y5 ⟨i5, e5, f5⟩ ↦ ?_
  have nst : ∀ c, (64 ≤ c ∧ c < aR) ∨ 1910102592 ≤ c → ¬ (∃ m < 16, c = stc m j) := fun c hc ⟨m, hm, h⟩ ↦ by
    have := stc_lt hm hj; unfold aR at *; omega
  have U5 : Arr y5 tU ((X ^ j * V) %ₘ Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      U3 m hm]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h3 m hm]
  refine sq1 (sSt_spec y5 hU' hN' (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) U5 N5) fun y6 ⟨a6, f6, g6⟩ ↦
    ⟨fun k hk m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun j' hj' m hm ↦ ?_, fun c c0 c1 ↦ ?_⟩
  · have := tTc_lt hk hm
    rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (nst _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))),
      t3 k hk m hm, pow_succ]; ring
  · rw [a6 m hm, e5, show (⟨wK 0, wK 0⟩ : E2) = 0 from cst_zero, ← step_mod z 0 (mod_deg z _), map_zero, sub_zero,
      mul_modByMonic_right, ← mul_assoc, ← pow_succ']
  · rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), N5 m hm]
  · have := stc_lt hm (show j' < 513 by omega)
    rw [f6 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))]
    by_cases e : j' = j
    · subst e; rw [a4 m hm]; simp only [zero_add]
    · rw [f4 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
        (fun ⟨m', hm', h⟩ ↦ e (stc_inj (by omega) hj h).2),
        f3 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
        f2 _ (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h4 j' (by omega) m hm]
  · rw [f6 c (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega)))
      (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), f5 c (by omega),
      f4 c (by omega) (by omega) (nst c (Or.inl ⟨c0, c1⟩)),
      f3 c c0 (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))),
      f2 c (by omega) (by (((try simp only [tT, tU, tN, tAc, aR, InT, tTc, stc, tV] at *); omega))), h5 c c0 c1]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module MF7 =====
section

/-! # CN-MATSF phase F, assembled -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

variable {inp : ℕ → Word}

/-- The machine's `Y_k`. -/
def YM (inp : ℕ → Word) (k : ℕ) : E2 :=
  ∑ ℓ ∈ range 16, Gw inp (QK inp k) ℓ * eqm (fun i ↦ inE inp (aL + 6 + 8 * i)) ℓ

/-- **Phase F**. -/
def sF : Q := .seq sNz (.seq (sEq (aL + 6) tE) (.seq sYk (.seq sV15 (.seq sVc (.seq sMain sRF)))))

theorem sF_spec (x : QS) {z : E2} (hq : ∀ k < 1024, QK inp k < 2 ^ 17) (hNz : Nm inp = Nz z)
    (hVd : (VcM inp (V15M inp (zM inp))).natDegree < 16) :
    At (fun y ↦ (∀ m < 16, ∀ j < 513, y.e (stc m j) = ∑ k ∈ range 1024, XK inp k ^ j * (YM inp k *
        (Rj inp z k 1024).coeff m) + ((X ^ j * VcM inp (V15M inp (zM inp))) %ₘ Nz z).coeff m) ∧
      (∀ c, 64 ≤ c → c < aR → y.e c = x.e c)) (evalQ inp sF x) := by
  unfold sF
  have hE : AZ tE := by unfold AZ tE; omega
  refine sq (sNz_spec x) fun y1 ⟨N1, Z1, z1, c1, f1⟩ ↦ ?_
  rw [hNz] at N1
  refine sq (sEq_spec y1 (base := aL + 6) (by unfold Inp aL; omega) hE) fun y2 ⟨E2', f2⟩ ↦ ?_
  refine sq (sYk_spec y2 hq E2') fun y3 ⟨Y3, f3⟩ ↦ ?_
  have g3 : ∀ c, 64 ≤ c → ¬ (tE ≤ c ∧ c < tE + 32) → ¬ (tY ≤ c ∧ c < tY + 2048) → y3.e c = y1.e c :=
    fun c c0 c1 c2 ↦ by rw [f3 c (by omega) (by omega) (by omega) c2, f2 c (by omega) (by omega) (by omega) c1]
  have r3 : ∀ c, c < 64 → c ≠ 34 → c ≠ 36 → c ≠ 38 → c ≠ 58 → c ≠ 60 → c ≠ 62 → y3.e c = y1.e c :=
    fun c c0 c1 c2 c3 c4 c5 c6 ↦ by
      rw [f3 c c1 c2 c3 (by unfold tY; omega), f2 c c4 c5 c6 (by unfold tE; omega)]
  have h28 : y3.e 28 = cEm := by rw [r3 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega), c1]
  refine sq (sV15_spec y3 h28) fun y4 ⟨v4, f4⟩ ↦ ?_
  rw [r3 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), z1] at v4
  have Z4 : Arr y4 tZ (fun _ ↦ 0) := fun m hm ↦ by
    rw [f4 _ (by unfold tZ; omega) (by unfold InV tZ tG tPk tE2; omega), g3 _ (by unfold tZ; omega)
      (by unfold tZ tE; omega) (by unfold tZ tY; omega), Z1 m hm]
  refine sq (sVc_spec y4 Z4) fun y5 ⟨V5, _, f5⟩ ↦ ?_
  rw [v4] at V5
  have g5 : ∀ c, 64 ≤ c → c < 1910305200 ∨ 1910305464 ≤ c → ¬ InV c → ¬ (tE ≤ c ∧ c < tE + 32) →
      ¬ (tY ≤ c ∧ c < tY + 2048) → y5.e c = y1.e c := fun c c0 c1 c2 c3 c4 ↦ by
    rw [f5 c c0 (by unfold tP; omega) (by unfold tV; omega), f4 c c0 c2, g3 c c0 c3 c4]
  have N5 : Arr y5 tN (Nz z).coeff := fun m hm ↦ by
    rw [g5 _ (by unfold tN; omega) (by unfold tN; omega) (by unfold InV tN tG tPk tE2; omega)
      (by unfold tN tE; omega) (by unfold tN tY; omega), N1 m hm]
  have Y5 : ∀ k < 1024, y5.e (tY + 2 * k) = YM inp k := fun k hk ↦ by
    rw [f5 _ (by unfold tY; omega) (by unfold tY tP; omega) (by unfold tY tV; omega),
      f4 _ (by unfold tY; omega) (by unfold InV tY tG tPk tE2; omega), Y3 k hk]
    rfl
  refine sq (sMain_spec y5 N5 Y5) fun y6 ⟨T6, f6⟩ ↦ ?_
  have V6 : Arr y6 tV (VcM inp (V15M inp (zM inp))).coeff := fun m hm ↦ by
    rw [f6 _ (by unfold tV; omega) (by unfold tV tR; omega) (by unfold tV tT; omega), V5 m hm]
  have N6 : Arr y6 tN (Nz z).coeff := fun m hm ↦ by
    rw [f6 _ (by unfold tN; omega) (by unfold tN tR; omega) (by unfold tN tT; omega), N5 m hm]
  refine sq1 (sRF_spec y6 hVd V6 N6 (fun k hk m hm ↦ T6 k hk m hm)) fun y7 ⟨a7, f7⟩ ↦ ⟨a7, fun c c0 c1 ↦ ?_⟩
  have := c1; unfold aR at this
  rw [f7 c c0 c1, f6 c c0 (by unfold tR; omega) (by unfold tT; omega), g5 c c0 (by omega)
    (by unfold InV tG tPk tE2; omega) (by unfold tE; omega) (by unfold tY; omega), f1 c (by omega) c0]

end Lvm6.Whir.PQ.BLD.MQ

end

end

end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.Rep

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

def BuildOK (b : Module.Basis (Fin 4) Lvm6.PQFields.B32 E2) (bld : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (159 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 31 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 b) s.M cs ss vv l2 →
      SysOKPQ (Lvm6.Whir.PQ.TermP1.V2 b) Lvm6.Whir.PQ.Int.layD (semXIR I bld s) cs ss vv l2 ∧
      Inv (semXIR I bld s).M ∧ (semXIR I bld s).o = s.o ∧
      ∀ x, regs ≤ x → x < Lvm6.X.bDep →
        ¬ (Lvm6.Whir.PQ.Int.layD.mA ≤ x ∧
          x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mX ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mX + 1024) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY ≤ x ∧ x < Lvm6.Whir.PQ.Int.layD.mY + 1024 * 32) →
        rd (semXIR I bld s).M x = rd s.M x

end Lvm6.Whir.PQ.Rep
namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
noncomputable def wordOf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Wd E2 (2 ^ 17) (0 + 4) :=
  (Lvm6.Whir.PQ.TermP1.V2 bFmt).word (cs.take ((Lvm6.Whir.PQ.TermP1.V2 bFmt).i + 1))

/-- The agreement set of the decoded run (`SysOKPQ`'s). -/
noncomputable def agreeOf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (159 + 1) → E2) (vv : List E2) (l2 : List Ev) : Finset (Fin (2 ^ 17)) :=
  agreeSet (Lvm6.Whir.PQ.TermP1.V2 bFmt).N.dom ((Lvm6.Whir.PQ.TermP1.V2 bFmt).N.Resp (decRv (l2Val l2)))
    ((Lvm6.Whir.PQ.TermP1.V2 bFmt).N.qw (wordOf cs) ss vv (decBo (l2Val l2)) (gv (decGam (l2Val l2))))

/-- **Item 2 (`scan`)**: from `Inv`, the extractor's size and the builder's inputs it keeps `Inv`, the output and
every cell of `[regs, scB)`; for a decodable log with an admissible output, when at least `1024` columns agree, it
holds `1024` agreeing columns in increasing order at `xsB`. -/
def ScanOK (scan : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (159 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 31 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I scan s).M ∧ (semXIR I scan s).o = s.o ∧
        ∀ x, regs ≤ x → x < scB → rd (semXIR I scan s).M x = rd s.M x) ∧
      (LogRS l2 → Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) → 1024 ≤ (agreeOf cs ss vv l2).card →
        ∃ xs : ℕ → Fin (2 ^ 17), (∀ k < 1024, xs k ∈ agreeOf cs ss vv l2) ∧ XsAt (semXIR I scan s).M xs)

/-- **Item 4 (`mat`)**: from `Inv`, the extractor's size and the builder's inputs it keeps `Inv`, the output and
every cell of `[regs, scM)` outside the window `mA`; for a decodable log with an admissible output and columns at
`xsB` it writes `AmatK` on `S = xs[0, 1024)` to the whole window. -/
def MatOK (mat : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (159 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 31 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I mat s).M ∧ (semXIR I mat s).o = s.o ∧
        ∀ x, regs ≤ x → x < scM →
          ¬ (Lvm6.Whir.PQ.Int.layD.mA ≤ x ∧
            x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
          rd (semXIR I mat s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 17), LogRS l2 → Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) → XsAt s.M xs →
        ∀ i < Lvm6.Whir.PQ.Int.layD.nr, ∀ j ≤ Lvm6.Whir.PQ.Int.layD.dD,
          rdK (semXIR I mat s).M (Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * i + j) =
            AmatK bFmt (wordOf cs) ss vv (decBo (l2Val l2)) ((range 1024).image xs) i j

/-! ## The composition (item 5) -/

/-- The cells `BldIn` constrains. -/
def InCells (x : ℕ) : Prop := x < 2 ^ 26 ∨ (Lvm6.X.wB6 2 ≤ x ∧ x < Lvm6.X.wB6 2 + 2 * (2 ^ 17 * 2 ^ 4))

theorem bldIn_frame {V : FinPQ Lvm6.Subfield32.Deployed.WtEB32 (2 ^ 17) 4 159} {M M' : Mem}
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {ss : Fin (159 + 1) → E2} {vv : List E2}
    {l2 : List Ev} (hB : BldIn V M cs ss vv l2) (hf : ∀ x, regs ≤ x → InCells x → rd M' x = rd M x) :
    BldIn V M' cs ss vv l2 := by
  have hw : Lvm6.X.wB6 2 = 301989888 := rfl
  have hr : regs = 256 := rfl
  have e : ∀ a, regs ≤ a → InCells a → InCells (a + 1) → rdE2 M' a = rdE2 M a := fun a h1 h2 h3 ↦
    rdE2_congr (hf a h1 h2) (hf (a + 1) (by omega) h3)
  refine ⟨fun p u ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ev hev ↦ ?_⟩
  · have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hp := p.isLt
    rw [e _ (by omega) (Or.inr ⟨by omega, by simp only [hw] at *; norm_num at hu hp ⊢; omega⟩)
      (Or.inr ⟨by omega, by simp only [hw] at *; norm_num at hu hp ⊢; omega⟩)]
    exact hB.word p u
  · have := k.isLt
    rw [e _ (by simp only [Rep.bS, hr]; omega) (Or.inl (by simp only [Rep.bS]; omega)) (Or.inl (by simp only [Rep.bS]; omega))]
    exact hB.smp k
  · rw [e _ (by simp only [Rep.bV, hr]; omega) (Or.inl (by simp only [Rep.bV]; omega)) (Or.inl (by simp only [Rep.bV]; omega))]
    exact hB.ans k hk
  · have h := hB.evs k hk ev hev
    have ee := e (bL2 + 2 * k) (by simp only [Rep.bL2, hr]; omega) (Or.inl (by simp only [Rep.bL2, Rep.nL2] at hk ⊢; omega))
      (Or.inl (by simp only [Rep.bL2, Rep.nL2] at hk ⊢; omega))
    cases ev <;> simp only [EvCell] at h ⊢ <;> first | trivial | rw [ee]; exact h

theorem rdK_congr {M M' : Mem} {a : ℕ} (h : rd M' a = rd M a) : rdK M' a = rdK M a := by
  unfold rdK; rw [h]

/-- **Item 5: the composition.** The three part specifications and `DecodeL2 bFmt` give the builder's
obligation. -/
theorem buildOK_bldOf (hdec : DecodeL2 bFmt) {scan wr mat : XIR} (h2 : ScanOK scan) (h3 : WriteOK wr)
    (h4 : MatOK mat) : BuildOK bFmt (bldOf scan wr mat) := by
  intro I s cs ss vv l2 hInv hsz hB
  have hw : Lvm6.X.wB6 2 = 301989888 := rfl
  have hr : regs = 256 := rfl
  have hbD : Lvm6.X.bDep = 331350016 := rfl
  have hmA : Lvm6.Whir.PQ.Int.layD.mA = 1700000000 := rfl
  have hmX : Lvm6.Whir.PQ.Int.layD.mX = 1705000000 := rfl
  have hmY : Lvm6.Whir.PQ.Int.layD.mY = 1706000000 := rfl
  have hnr : Lvm6.Whir.PQ.Int.layD.nr = 384 := rfl
  have hdD : Lvm6.Whir.PQ.Int.layD.dD = 512 := rfl
  have hscB : scB = 1900000000 := rfl
  have hscM : scM = 1910000000 := rfl
  obtain ⟨⟨i1, o1, f1⟩, r1⟩ := h2 I s cs ss vv l2 hInv hsz hB
  set s1 := semXIR I scan s with hs1
  have hsz1 : 2 ^ 31 ≤ s1.M.size := by rw [hs1, size_sem]; exact hsz
  obtain ⟨⟨i2, o2, f2⟩, r2⟩ := h3 I s1 i1 hsz1
  set s2 := semXIR I wr s1 with hs2
  have hsz2 : 2 ^ 31 ≤ s2.M.size := by rw [hs2, size_sem]; exact hsz1
  have hB1 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s1.M cs ss vv l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have hB2 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s2.M cs ss vv l2 :=
    bldIn_frame hB1 fun x hx hc ↦ f2 x hx (by unfold InCells at hc; omega) (by unfold InCells at hc; omega)
  obtain ⟨⟨i3, o3, f3⟩, r3⟩ := h4 I s2 cs ss vv l2 i2 hsz2 hB2
  set s3 := semXIR I mat s2 with hs3
  have hfin : semXIR I (bldOf scan wr mat) s = s3 := rfl
  rw [hfin]
  refine ⟨?_, i3, by rw [o3, o2, o1], fun x hx hx' hA hX hY ↦ ?_⟩
  swap
  · rw [f3 x hx (by omega) hA, f2 x hx hX hY, f1 x hx (by omega)]
  intro w σ bo γv rv hrun hΘ
  obtain ⟨hRS, hbo, hadm, hγ, hrv⟩ := hdec w σ ss vv l2 bo γv rv hrun
  subst hbo hγ hrv
  have hΘ' : 1024 ≤ (agreeOf cs ss vv l2).card := hΘ
  obtain ⟨xs, hxA, hxs⟩ := r1 hRS hadm hΘ'
  have hxs2 : XsAt s2.M xs := ⟨fun k hk ↦ by
    rw [f2 _ (by simp only [xsB, hscB, hr]; omega) (by simp only [xsB, hscB, hmX]; omega)
      (by simp only [xsB, hscB, hmY]; omega)]
    exact hxs.1 k hk, hxs.2⟩
  have hinj : Set.InjOn xs ((range 1024 : Finset ℕ) : Set ℕ) := by
    intro a ha c hc e
    simp only [coe_range, Set.mem_Iio] at ha hc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (ne_of_lt (hxs.2 a c h hc))
    · exact absurd e (ne_of_gt (hxs.2 c a h ha))
  have hcard : ((range 1024).image xs).card = 1024 := by
    rw [card_image_of_injOn hinj, card_range]
  obtain ⟨hX, hY⟩ := r2 (wordOf cs) xs hB1.word hxs
  refine ⟨(range 1024).image xs, fun x hx ↦ ?_, hcard, i3, by rw [hs3, size_sem]; exact hsz2,
    AmatK bFmt (wordOf cs) ss vv (decBo (l2Val l2)) ((range 1024).image xs), xs,
    r3 xs hRS hadm hxs2, rfl, fun k hk ↦ ?_, fun k hk u i ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact hxA k (mem_range.1 hk)
  · have hk' : k < 1024 := hk
    rw [rdK_congr (f3 _ (by simp only [hmX, hr]; omega) (by simp only [hmX, hscM]; omega)
      (by simp only [hmX, hmA, hdD, hnr]; omega))]
    exact hX k hk'
  · have hk' : k < 1024 := hk
    have hu := LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi := i.isLt
    have hΘv : (Lvm6.Whir.PQ.TermP1.V2 bFmt).N.Θ = 1024 := rfl
    rw [hΘv]
    rw [rdK_congr (f3 _ (by simp only [hmY, hr]; omega) (by simp only [hmY, hscM]; norm_num at hu ⊢; omega)
      (by simp only [hmY, hmA, hdD, hnr]; omega))]
    exact hY k hk' u i
  · exact span_kerD_K bFmt (wordOf cs) ss vv (decBo (l2Val l2)) (gv (decGam (l2Val l2)))
      ((range 1024).image xs) hcard hadm (by rw [hnr])

end Lvm6.Whir.PQ.BLD


end
-- ===== module BLDMatIface =====
section

/-!
# CN-BLD item 4: the interfaces of `mat`'s phases

`mat = W ; SF ; C ; Z`, all scratch in `[scM, scEnd)`:
* **W** (CN-BLD): the points `X_k` at `mXK + k` and the weights `w_k` at `mW + k` (`WOut`), one `K` word each;
* **SF** (CN-MATSF, `SFOK`): the `E2` row values at `mStage + 2·(513 r + j)` (`StageOK`): rows `r < 80` the sample
  rows `RsA`, rows `80 + kk` the fold coefficients `(RfA j).coeff kk`; its own scratch `[mSF, scEnd)`;
* **C** (CN-BLD): `AmatK` rows `4r + t` from the staging (`AmatK_eq`, `Rs_alg`, `Rf_alg`);
* **Z** (CN-BLD): rows `528 ≤ i < 2^19` zero.
Registers: W, C, Z use `128..159`; SF uses `160..191` (and `24..63` for `E2` operands).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
/-- **The staging**: the sample rows and the fold coefficients. -/
def StageOK (M : Mem) (g : Wd E2 (2 ^ 17) (0 + 4)) (xs : ℕ → Fin (2 ^ 17)) (s : Fin (159 + 1) → E2)
    (v : List E2) (bo : OutD) : Prop :=
  (∀ r (hr : r < 80), ∀ j < 513, rdE2 M (mStage + 2 * (513 * r + j)) =
      RsA g xs (coinD bFmt s ⟨r, hr⟩).1.1 (s (ixa ⟨r, hr⟩)) (v.getD r 0) j) ∧
    ∀ kk < 16, ∀ j < 513, rdE2 M (mStage + 2 * (513 * (80 + kk) + j)) = (RfA g xs bFmt bo j).coeff kk

/-- **SF's specification**: from `Inv`, the size and the builder's inputs it keeps `Inv`, the output and every
cell of `[regs, mStage)` and `[mStage + 2·96·513, mSF)`; for a decodable log with an admissible output, columns at
`xsB` and W's output, it leaves the staging. -/
def SFOK (sf : XIR) : Prop :=
  ∀ (I : Array RecursionFast.Word) (s : St) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (ss : Fin (159 + 1) → E2) (vv : List E2) (l2 : List Ev),
    Inv s.M → 2 ^ 31 ≤ s.M.size → BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) s.M cs ss vv l2 →
      (Inv (semXIR I sf s).M ∧ (semXIR I sf s).o = s.o ∧
        ∀ x, regs ≤ x → (x < mStage ∨ (mStage + 2 * (96 * 513) ≤ x ∧ x < mSF)) →
          rd (semXIR I sf s).M x = rd s.M x) ∧
      ∀ xs : ℕ → Fin (2 ^ 17), LogRS l2 → admD (decBo (l2Val l2)) → XsAt s.M xs → WOut s.M xs →
        StageOK (semXIR I sf s).M (wordOf cs) xs ss vv (decBo (l2Val l2))


end Lvm6.Whir.PQ.BLD
end
section

/-!
# CN-BLD item 4: `mat = W ; SF ; C ; Z` and `MatOK`

`matOK_of`: for any `sf` with `SFOK sf` (CN-MATSF), `MatOK (matOf sf)`; `checked_matOf`: its fuel.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1

/-- **The matrix builder**: the points and weights, the staging (`sf`), the conversion, the zero rows. -/
def matOf (sf : XIR) : XIR := .seq phW (.seq sf (.seq convC zeroZ))

theorem injOn_of_xsAt {M : Mem} {xs : ℕ → Fin (2 ^ 17)} (h : XsAt M xs) :
    Set.InjOn xs ((range 1024 : Finset ℕ) : Set ℕ) := by
  intro a ha b hb e
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact absurd e (ne_of_lt (h.2 a b h1 hb))
  · exact absurd e.symm (ne_of_lt (h.2 b a h1 ha))

theorem xsAt_frame {M M' : Mem} {xs : ℕ → Fin (2 ^ 17)} (h : XsAt M xs)
    (hf : ∀ k < 1024, rd M' (xsB + k) = rd M (xsB + k)) : XsAt M' xs :=
  ⟨fun k hk ↦ by rw [hf k hk]; exact h.1 k hk, h.2⟩

theorem o_phW (I : Array Word) (s : St) : (semXIR I phW s).o = s.o := sem_oF I _ s (by decide +kernel)
theorem o_convC (I : Array Word) (s : St) : (semXIR I convC s).o = s.o := sem_oF I _ s (by decide +kernel)
theorem o_zeroZ (I : Array Word) (s : St) : (semXIR I zeroZ s).o = s.o := sem_oF I _ s (by decide)

theorem matOK_of {sf : XIR} (hsf : SFOK sf) : MatOK (matOf sf) := by
  intro I s cs ss vv l2 hM hz hB
  have e1 : scM = 1910000000 := rfl
  have e2 : mStage = 1910004096 := rfl
  have e3 : regs = 256 := rfl
  have e4 : mSF = 1910300000 := rfl
  have e5 : xsB = 1900000000 := rfl
  have e6 : mA0 = 1700000000 := rfl
  have e7 : zS = 1700196992 := rfl
  have e8 : zCnt = 0 := rfl
  have e9 : mXK = 1910000000 := rfl
  have eA : Lvm6.Whir.PQ.Int.layD.mA = 1700000000 := rfl
  have eD : Lvm6.Whir.PQ.Int.layD.dD = 512 := rfl
  have eN : Lvm6.Whir.PQ.Int.layD.nr = 384 := rfl
  have hw : Lvm6.X.wB6 2 = 301989888 := rfl
  rw [matOf, semXIR_seq, semXIR_seq, semXIR_seq]
  -- W
  obtain ⟨i1, z1, f1, w1⟩ := phW_sem I s hM hz
  have hB1 : BldIn (Lvm6.Whir.PQ.TermP1.V2 bFmt) (semXIR I phW s).M cs ss vv l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have o1 := o_phW I s
  generalize semXIR I phW s = s1 at i1 z1 f1 w1 hB1 o1 ⊢
  -- SF
  obtain ⟨⟨i2, o2, f2⟩, h2⟩ := hsf I s1 cs ss vv l2 i1 z1 hB1
  have z2 : 2 ^ 31 ≤ (semXIR I sf s1).M.size := by rw [size_sem]; exact z1
  generalize semXIR I sf s1 = s2 at i2 o2 f2 h2 z2 ⊢
  -- C
  obtain ⟨i3, f3, v3⟩ := convC_sem I s2 i2 z2
  have z3 : 2 ^ 31 ≤ (semXIR I convC s2).M.size := by rw [size_sem]; exact z2
  have o3 := o_convC I s2
  generalize semXIR I convC s2 = s3 at i3 f3 v3 z3 o3 ⊢
  -- Z
  obtain ⟨i4, f4, v4⟩ := zeroZ_sem I s3 i3 z3
  have o4 := o_zeroZ I s3
  generalize semXIR I zeroZ s3 = s4 at i4 f4 v4 o4 ⊢
  refine ⟨⟨i4, by rw [o4, o3, o2, o1], fun x hx hx' hA ↦ ?_⟩, fun xs hL hadm hxs i hi j hj ↦ ?_⟩
  · rw [eA, eD, eN] at hA
    rw [f4 x hx (by omega), f3 x hx (by omega), f2 x hx (Or.inl (by omega)), f1 x hx (by omega)]
  · rw [eA, eD]
    rw [eN] at hi
    rw [eD] at hj
    have hxs1 : XsAt s1.M xs := xsAt_frame hxs fun k hk ↦ f1 _ (by omega) (by omega)
    have hst := h2 xs hL hadm hxs1 (w1 xs hxs)
    have hinj := injOn_of_xsAt hxs
    rw [AmatK_eq]
    by_cases hi5 : i < 384
    · have ad : 1700000000 + (512 + 1) * i + j = mA0 + 2052 * (i / 4) + j + 513 * ((⟨i % 4, Nat.mod_lt _
          (by norm_num)⟩ : Fin 4) : ℕ) := by
        simp only [Fin.val_mk]; omega
      rw [ad]
      unfold rdK
      rw [f4 _ (by omega) (by omega)]
      have v := v3 (i / 4) (by omega) j (by omega) ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩
      unfold rdK at v
      rw [v]
      by_cases hi4 : i < 320
      · rw [dif_pos hi4, Rs_alg (hinj := hinj), hst.1 (i / 4) (by omega) j (by omega)]
        rfl
      · rw [dif_neg hi4, if_pos hi5, RfK, Rf_alg (hinj := hinj),
          show i / 4 = 80 + (i - 320) / 4 by omega, hst.2 _ (by omega) j (by omega)]
    · omega

def cMat17 : ℕ := 1700000000000

theorem checked_matOf {sf : XIR} (h : Checked sf 170000000000 76000) : Checked (matOf sf) cMat17 zMat := by
  have hW : Checked phW 200000000 3014 := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have hC : Checked convC 3000000000 11347 := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have hZ : Checked zeroZ 10000000 24 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have := checked_seq hW (checked_seq h (checked_seq hC hZ))
  exact ⟨this.1, this.2.1, this.2.2.1, le_trans this.2.2.2.1 (by norm_num [cMat17]),
    le_trans this.2.2.2.2 (by norm_num [zMat])⟩

end Lvm6.Whir.PQ.BLD
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
-- ===== module ML1 =====
section

/-! # CN-MATSF links, part 1: constants, embeddings, lanes, the log cells -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir

theorem consts : Lvm6.Whir.PQ.Rep.bS = aS ∧ Lvm6.Whir.PQ.Rep.bV = aV ∧ Lvm6.Whir.PQ.Rep.bL2 = aL ∧
    Lvm6.X.wB6 2 = wB2 ∧ xsB = aXs ∧ mXK = aX ∧ mW = aW ∧ mStage = aSt := by decide +kernel

theorem am (x : K) : algebraMap K E2 x = ⟨x, 0⟩ := rfl

theorem ptM_eq (v : ℕ) : ptM v = algebraMap K E2 (Lvm6.Subfield32.point v) := rfl

theorem ptM_B {v : ℕ} (hv : v < 2 ^ 32) : ptM v = algebraMap B32 E2 (ptB v) := by
  rw [ptM_eq, ← ptB_coe hv]; rfl

theorem lanes_image : (univ : Finset (Fin (0 + 4) → Bool)).image CNPD.laneN = range 16 := by decide

theorem sum_lanes {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ u : Fin (0 + 4) → Bool, f (CNPD.laneN u) = ∑ ℓ ∈ range 16, f ℓ := by
  rw [← lanes_image, sum_image fun a _ b _ h ↦ CNPD.laneN_injective h]

theorem bits_lane (u : Fin (0 + 4) → Bool) : bitsToNat u = CNPD.laneN u := by revert u; decide


/-! ## The split's constants -/

theorem WiM_eq {i : ℕ} (hi : i ≤ 4) : WiM i = (vanB i).map (algebraMap B32 E2) := by
  have : 2 ^ i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hi
  rw [WiM, vanB, Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [Polynomial.map_add, map_X, map_C, ptM_B (by simp at hv; omega)]

theorem cBM_eq {i : ℕ} (hi : i ≤ 4) : cBM i = algebraMap B32 E2 (cB i) := by
  have : 2 ^ i ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hi
  rw [cBM, cB, vanB, eval_prod, map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [eval_add, eval_X, eval_C, map_add, ptM_B (by omega), ptM_B (by simp at hv; omega)]

theorem W4m_eq : W4m = W4B.map (algebraMap B32 E2) := WiM_eq (le_refl 4)

theorem cEm_eq : cEm = cE := by
  have : cEm = cBM 4 := by unfold cEm cBM; rw [show (2 : ℕ) ^ 4 = 16 from rfl]
  rw [this, cBM_eq (le_refl 4)]; rfl

theorem Nm_eq (inp : ℕ → Word) : Nm inp = Nz (cE * zM inp) := by
  rw [Nm, Nz, W4m_eq, cEm_eq, CharTwo.sub_eq_add]

theorem cBM_ne {i : ℕ} (hi : i ≤ 4) : cBM i ≠ 0 := by
  rw [cBM_eq hi]; exact (map_ne_zero (algebraMap B32 E2)).2 (cB_ne_zero hi)

theorem nov_eq {u : ℕ} : C (scM u) * NovM u = (novelB u).map (algebraMap B32 E2) := by
  rw [scM, NovM, novelB, Polynomial.map_prod, ← prod_inv_distrib, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi4 : i ≤ 4 := by simp at hi; omega
  split
  · rw [WhB, Polynomial.map_mul, Polynomial.map_C, map_inv₀ (algebraMap B32 E2), ← cBM_eq hi4, WiM_eq hi4]
  · rw [inv_one, map_one, mul_one, Polynomial.map_one]

theorem novelB_coe (u : Fin 16) : ((basisNovel u : degreeLT B32 16) : B32[X]) = novelB u := by
  rw [basisNovel, Module.Basis.coe_mk]


/-! ## `γ'`, the span points, `P_k`, `X'_c` -/

theorem vanK (a : ℕ) : algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point a)) =
    ∏ v ∈ range 16, (ptM a + ptM v) := by
  rw [vanishingAt, show (2 : ℕ) ^ 4 = 16 from rfl, map_prod]
  exact prod_congr rfl fun v _ ↦ by rw [map_add, ← ptM_eq, ← ptM_eq]

theorem cEm_K : cEm = algebraMap K E2 (vanishingAt 4 (basisVec 4)) := by
  rw [basisVec, vanK, show (2 : ℕ) ^ 4 = 16 from rfl]; rfl

theorem gM_eq (j : ℕ) : gM j = algebraMap K E2 (gam' j) := by
  rw [gM, gam', normVanishingAt, map_mul, map_inv₀, ← cEm_K, basisVec, vanK]

theorem spanM_eq (k v : ℕ) : spanM k v = algebraMap K E2 (spanPt k v) := by
  rw [spanM, spanPt, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  · rw [gM_eq]
  · rw [map_zero]

theorem PkM_eq (k : ℕ) (y : E2) : PkM k y = Pk k y := by
  rw [PkM, Pk, div_eq_mul_inv, map_prod]
  simp only [spanM_eq, gM_eq, map_add]

theorem XpM_eq (c : ℕ) (y : E2) : XpM (fun k ↦ PkM k y) c = CNPD.Xp c y := by
  rw [XpM, CNPD.Xp]
  exact prod_congr rfl fun k _ ↦ by rw [PkM_eq]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module ML2 =====
section

/-! # CN-MATSF links, part 2: the builder's inputs in memory -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)

variable {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {ss : Fin (159 + 1) → E2} {vv : List E2} {l2 : List Ev}

theorem inE_rd (a : ℕ) : inE (rd M) a = rdE2 M a := rfl

theorem ev_cell (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) {k : ℕ} (hk : k < 454) :
    inE (rd M) (aL + 2 * k) = l2Val l2 k := by
  rw [inE_rd, ← consts.2.2.1]
  rcases hL k hk with ⟨x, hx⟩ | ⟨x, hx⟩
  · have := hB.evs k hk _ hx
    rw [EvCell] at this; rw [this, l2Val, hx]
  · have := hB.evs k hk _ hx
    rw [EvCell] at this; rw [this, l2Val, hx]

theorem ofFn_getD {n : ℕ} (f : Fin n → E2) {i : ℕ} (hi : i < n) : (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [hi]

theorem take_getD (l : List E2) {i n : ℕ} (hi : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

theorem len_rs (e : ℕ → E2) : (decBo e).rs.length = 13 := by simp [decBo]

theorem rs_getD (e : ℕ → E2) {i : ℕ} (hi : i < 13) : (decBo e).rs.getD i 0 = e (4 * i + 3) := by
  simp only [decBo]; rw [ofFn_getD _ hi]

theorem eqm_eq (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 4, r i = e (4 * i + 3)) (ℓ : ℕ) :
    eqm r ℓ = eqAt ((decBo e).rs.take 4) ℓ := by
  rw [eqm, eqAt, List.length_take, len_rs, show min 4 13 = 4 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi : i < 4 := by simpa using hi
  rw [take_getD _ hi, rs_getD _ (by omega), hr i hi]

theorem eqm_eq' (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 4, r i = e (4 * (4 + i) + 3)) (ℓ : ℕ) :
    eqm r ℓ = eqAt (((decBo e).rs.drop 4).take 4) ℓ := by
  rw [eqm, eqAt, List.length_take, List.length_drop, len_rs, show min 4 (13 - 4) = 4 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi : i < 4 := by simpa using hi
  rw [take_getD _ hi, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    rs_getD _ (by omega), hr i hi]

theorem r58_eq (e : ℕ → E2) (r : ℕ → E2) (hr : ∀ i < 4, r i = e (4 * (4 + i) + 3)) :
    ∏ i ∈ range 4, r i = CNPD.r58 (decBo e).rs := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, CNPD.r58]
  rw [hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
      rs_getD e (by decide), rs_getD e (by decide), rs_getD e (by decide), rs_getD e (by decide)]

/-! ## `V_15` and the novel `V` -/

theorem decBo_ζ (e : ℕ → E2) : (decBo e).ζ = e 85 := rfl

theorem h_getD (e : ℕ → E2) {c : ℕ} (hc : c < 32) : (decBo e).h.getD c 0 = e (52 + c) := by
  simp only [decBo]; rw [ofFn_getD _ hc]

theorem V_getD (e : ℕ → E2) {u : ℕ} (hu : u < 15) : (decBo e).V.getD u 0 = e (86 + u) := by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hu), ← List.getD_eq_getElem?_getD,
    ofFn_getD _ hu]

theorem V_getD15 (e : ℕ → E2) : (decBo e).V.getD 15 0 = CNPD.v15 (decBo e).rs (decBo e).h
    (List.ofFn fun u : Fin 15 ↦ e (86 + u)) (e 85) := by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

variable (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2)
include hB hL

theorem zM_eq : zM (rd M) = (decBo (l2Val l2)).ζ := by
  rw [decBo_ζ, zM, show aL + 170 = aL + 2 * 85 from rfl, ev_cell hB hL (by omega)]

theorem rM_eq {i : ℕ} (hi : i < 4) : rM (rd M) i = l2Val l2 (4 * (4 + i) + 3) := by
  rw [rM, show aL + 38 + 8 * i = aL + 2 * (4 * (4 + i) + 3) by omega, ev_cell hB hL (by omega)]

theorem V15M_eq : V15M (rd M) (zM (rd M)) = (decBo (l2Val l2)).V.getD 15 0 := by
  rw [V_getD15, V15M, CNPD.v15, div_eq_mul_inv, r58_eq _ _ fun i hi ↦ rM_eq hB hL hi, zM_eq hB hL, decBo_ζ, CNPD.hAt]
  refine congrArg (· * _) (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun c hc ↦ ?_
    have hc : c < 32 := by simpa using hc
    rw [XpM_eq, h_getD _ hc, hM, show aL + 104 + 2 * c = aL + 2 * (52 + c) by omega, ev_cell hB hL (by omega),
      mul_comm]
  · refine sum_congr rfl fun u hu ↦ ?_
    have hu : u < 15 := by simpa using hu
    rw [eqm_eq' _ _ (fun i hi ↦ rM_eq hB hL hi), VM, ofFn_getD _ hu,
      show aL + 172 + 2 * u = aL + 2 * (86 + u) by omega, ev_cell hB hL (by omega)]

theorem VuM_eq {u : ℕ} (hu : u < 16) :
    VuM (rd M) (V15M (rd M) (zM (rd M))) u = (decBo (l2Val l2)).V.getD u 0 := by
  rw [VuM]
  split
  · subst_vars; exact V15M_eq hB hL
  · rw [V_getD _ (by omega), VM, show aL + 172 + 2 * u = aL + 2 * (86 + u) by omega, ev_cell hB hL (by omega)]

theorem VcM_eq : VcM (rd M) (V15M (rd M) (zM (rd M))) = VpolB (decBo (l2Val l2)) := by
  rw [VcM, VpolB, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← nov_eq, map_mul, mul_assoc, VuM_eq hB hL u.isLt]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module ML3 =====
section

/-! # CN-MATSF links, part 3: the points, weights, columns; the rows -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)

variable {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {ss : Fin (159 + 1) → E2} {vv : List E2} {l2 : List Ev} {xs : ℕ → Fin (2 ^ 17)}

theorem XK_eq (hW : WOut M xs) {k : ℕ} (hk : k < 1024) : XK (rd M) k = XA xs k := by
  rw [← (hW k hk).1, consts.2.2.2.2.2.1]; rfl

theorem WK_eq (hW : WOut M xs) {k : ℕ} (hk : k < 1024) : WK (rd M) k = wA xs k := by
  rw [← (hW k hk).2, consts.2.2.2.2.2.2.1]; rfl

theorem QK_eq (hX : XsAt M xs) {k : ℕ} (hk : k < 1024) : QK (rd M) k = xs k := by
  rw [QK, ← consts.2.2.2.2.1]; exact hX.1 k hk

theorem bits_lane' (u : Fin (0 + 4) → Bool) : LeanVM.Protocol.Whir.bitsToNat u = CNPD.laneN u := by revert u; decide
theorem Gw_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1024) (u : Fin (0 + 4) → Bool) :
    Gw (rd M) (QK (rd M) k) (CNPD.laneN u) = wordOf cs u (xs k) := by
  have := hB.word (xs k) u
  rw [bits_lane', consts.2.2.2.1, show (2 : ℕ) ^ (0 + 4) = 16 from rfl] at this
  rw [Gw, QK_eq hX hk, inE_rd]
  exact this

theorem dot_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1024) (f : ℕ → E2) :
    ∑ ℓ ∈ range 16, Gw (rd M) (QK (rd M) k) ℓ * f ℓ = ∑ u, f (CNPD.laneN u) * wordOf cs u (xs k) := by
  rw [← sum_lanes]
  exact sum_congr rfl fun u _ ↦ by rw [Gw_eq hB hX hk, mul_comm]

theorem prod_eq (hW : WOut M xs) {k : ℕ} (ξ : E2) :
    ∏ k' ∈ (range 1024).erase k, (ξ + XK (rd M) k') = ∏ k' ∈ (range 1024).erase k, (ξ - XA xs k') :=
  prod_congr rfl fun k' hk' ↦ by
    rw [XK_eq hW (by simp at hk'; omega), CharTwo.sub_eq_add]

theorem cS_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) (hW : WOut M xs) {k : ℕ} (hk : k < 1024)
    (ξ α : E2) : cS (rd M) ξ α k = cA (wordOf cs) xs ξ α k := by
  rw [cS, cA, WK_eq hW hk, prod_eq hW, dot_eq hB hX hk, SE]

theorem coin_val (s : Fin (159 + 1) → E2) (l : Fin 80) :
    ((coinD bFmt s l).1 : E2) = if (s (ixi l)).im ≠ 0 then s (ixi l) else gen0 := by
  unfold coinD; dsimp only; by_cases h : (s (ixi l)).im ≠ 0 <;> simp [h]

theorem RSl_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hX : XsAt M xs) (hW : WOut M xs) {l : ℕ} (hl : l < 80)
    (j : ℕ) : RSl (rd M) l j =
      RsA (wordOf cs) xs (coinD bFmt ss ⟨l, hl⟩).1.1 (ss (ixa ⟨l, hl⟩)) (vv.getD l 0) j := by
  have hs : ∀ i (hi : i < 160), inE (rd M) (aS + 2 * i) = ss ⟨i, hi⟩ := fun i hi ↦ by
    rw [inE_rd, ← consts.1]; exact hB.smp ⟨i, hi⟩
  have hξ : xiM (rd M) l = (coinD bFmt ss ⟨l, hl⟩).1.1 := by
    rw [xiM, show aS + 4 * l = aS + 2 * (2 * l) by omega, hs _ (by omega), coin_val]
    rfl
  have hα : inE (rd M) (aS + 2 * (2 * l + 1)) = ss (ixa ⟨l, hl⟩) := hs _ _
  have hv : inE (rd M) (aV + 2 * l) = vv.getD l 0 := by rw [inE_rd, ← consts.2.1]; exact hB.ans l hl
  have hsum : ∀ ξ α : E2, ∑ k ∈ range 1024, XK (rd M) k ^ j * cS (rd M) ξ α k =
      ∑ k ∈ range 1024, XA xs k ^ j * cA (wordOf cs) xs ξ α k := fun ξ α ↦ sum_congr rfl fun k hk ↦ by
    rw [XK_eq hW (by simpa using hk), cS_eq hB hX hW (by simpa using hk)]
  rw [RSl, RS, RsA, hξ, hα, hv, CharTwo.sub_eq_add, hsum]


/-! ## The fold rows -/


theorem YM_eq (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) (hX : XsAt M xs) {k : ℕ} (hk : k < 1024) :
    YM (rd M) k = LrE bFmt (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k)) := by
  have hr : ∀ i < 4, inE (rd M) (aL + 6 + 8 * i) = l2Val l2 (4 * i + 3) := fun i hi ↦ by
    rw [show aL + 6 + 8 * i = aL + 2 * (4 * i + 3) by omega, ev_cell hB hL (by omega)]
  rw [YM, dot_eq hB hX hk, LrE_eq_lanes]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [eqm_eq _ _ hr]

theorem Rj_eq (hW : WOut M xs) (z : E2) {k : ℕ} (hk : k < 1024) : Rj (rd M) z k 1024 = LbA xs (Nz z) k := by
  have : ∏ k' ∈ (range 1024).erase k, (X - C (XK (rd M) k')) = ∏ k' ∈ (range 1024).erase k, (X - C (XA xs k')) :=
    prod_congr rfl fun k' hk' ↦ by rw [XK_eq hW (by simp at hk'; omega)]
  rw [Rj, LbA, WK_eq hW hk, this]

theorem Frow (hB : BldIn (V2 bFmt) M cs ss vv l2) (hL : LogRS l2) (hX : XsAt M xs) (hW : WOut M xs) (m j : ℕ) :
    ∑ k ∈ range 1024, XK (rd M) k ^ j * (YM (rd M) k * (Rj (rd M) (zeta' (decBo (l2Val l2))) k 1024).coeff m) +
      ((X ^ j * VcM (rd M) (V15M (rd M) (zM (rd M)))) %ₘ Nz (zeta' (decBo (l2Val l2)))).coeff m =
      (RfA (wordOf cs) xs bFmt (decBo (l2Val l2)) j).coeff m := by
  have hsum : ∑ k ∈ range 1024, XK (rd M) k ^ j * (YM (rd M) k *
      (Rj (rd M) (zeta' (decBo (l2Val l2))) k 1024).coeff m) = ∑ k ∈ range 1024,
      (C (XA xs k ^ j * LrE bFmt (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k))) *
        LbA xs (Nz (zeta' (decBo (l2Val l2)))) k).coeff m := sum_congr rfl fun k hk ↦ by
    have hk : k < 1024 := by simpa using hk
    rw [coeff_C_mul, XK_eq hW hk, YM_eq hB hL hX hk, Rj_eq hW _ hk, mul_assoc]
  rw [RfA, coeff_sub, finsetSum_coeff, CharTwo.sub_eq_add, VcM_eq hB hL, hsum]

theorem natDeg_VpolB (bo : OutD) : (VpolB bo).natDegree < 16 := by
  have : (VpolB bo).natDegree ≤ 15 := by
    refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, natDegree_novelB u.isLt]; omega
  omega

end Lvm6.Whir.PQ.BLD.MQ

end

end
end

section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.BLD
open LeanVM.Parameters Lvm6.PQFields Lvm6.Subfield32
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem tau_re_eq_zero {z : E2} (hr : z.re = 0) : bFmt.coord 0 z = 0 := by
  apply Subtype.ext
  have h : ((bFmt.coord 0 z : B32) : E2) = ((bFmt.coord 0 0 : B32) : E2) := by
    rw [tau_fmt,tau_fmt,hr]; rfl
  rw [map_zero] at h
  exact h

theorem tau_mul_x (z : E2) :
    bFmt.coord 0 (xE * z) = bFmt.coord 1 z * bFmt.coord 0 (xE*xE) := by
  let T : E2 →ₗ[B32] B32 := (bFmt.coord 0).comp (LinearMap.mulLeft B32 xE)
  have h : T = (bFmt.coord 0 (xE*xE)) • bFmt.coord 1 := by
    apply bFmt.ext
    intro i
    change bFmt.coord 0 (xE * bFmt i) = _ * bFmt.coord 1 (bFmt i)
    rw [Module.Basis.coord_apply bFmt 1, bFmt.repr_self, Finsupp.single_apply]
    fin_cases i
    · rw [if_neg (by decide),mul_zero]
      have e : bFmt 0 = 1 := by rw [bFmt_apply]; rfl
      have e' : xE = bFmt 1 := by rw [bFmt_apply]; rfl
      change bFmt.coord 0 (xE * bFmt 0) = 0
      rw [e,mul_one,e',Module.Basis.coord_apply,bFmt.repr_self,Finsupp.single_apply,if_neg (by decide)]
    · rw [if_pos (by decide),mul_one]
      change bFmt.coord 0 (xE * bFmt 1) = bFmt.coord 0 (xE*xE)
      rw [show bFmt 1 = xE by rw [bFmt_apply]; rfl]
    · rw [if_neg (by decide),mul_zero]
      apply tau_re_eq_zero
      change (xE * bFmt 2).re = 0
      rw [show bFmt 2 = omega by rw [bFmt_apply]; rfl]
      exact (re_im_alg_mul_omega xK).1
    · rw [if_neg (by decide),mul_zero]
      apply tau_re_eq_zero
      change (xE * bFmt 3).re = 0
      rw [show bFmt 3 = xE * omega by rw [bFmt_apply]; rfl]
      rw [← mul_assoc,xE,← map_mul]
      exact (re_im_alg_mul_omega (xK*xK)).1
  rw [mul_comm (bFmt.coord 1 z)]
  have hh := congrArg (fun f : E2 →ₗ[B32] B32 ↦ f z) h
  simpa only [T, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul] using hh

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem tau_mul_x_ne : bFmt.coord 0 (xE*xE) ≠ 0 := by
  intro h
  have hz : xE = 0 := TermP1.tau_nondeg bFmt (fun e ↦ by
    change bFmt.coord 0 (xE * e) = 0
    rw [tau_mul_x,h,mul_zero])
  apply bFmt.ne_zero (1 : Fin 4)
  rw [bFmt_apply]; exact hz

theorem highHalf (z : E2) :
    ((bFmt.coord 0 (xE*z) : B32) : E2) * ((bFmt.coord 0 (xE*xE) : B32) : E2)⁻¹ =
      ((bFmt.coord 1 z : B32) : E2) := by
  exact congrArg (fun x : B32 ↦ (x : E2)) (show bFmt.coord 0 (xE*z) * (bFmt.coord 0 (xE*xE))⁻¹ =
    bFmt.coord 1 z by rw [tau_mul_x,mul_inv_cancel_right₀ tau_mul_x_ne])

end
end Lvm6.Whir.PQ.BLD
end

-- ===== module BLDFinal =====
section

/-!
# CN-BLD item 5: the builder `bld` and `BuildOK bFmt bld`, given `scan` (item 2) and `sf` (item 4's SF)

`buildOK_final`: `ScanOK scan → SFOK sf → BuildOK bFmt (bldOf scan wr (matOf sf))`;
`checked_final` combines the builder caps. The complete descent also includes the solver, fill and level 0.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep

/-- **`SysOKPQ` for the builder** with the write phase (CN-WR) and `mat`, from any scan and staging proved. -/
theorem buildOK_final {scan sf : XIR} (hscan : ScanOK scan) (hsf : SFOK sf) :
    BuildOK bFmt (bldOf scan wr (matOf sf)) :=
  buildOK_bldOf (decodeL2 bFmt) hscan wr_writeOK (matOK_of hsf)

theorem checked_final {scan sf : XIR} (hs : Checked scan cScan zScan) (hf : Checked sf 170000000000 76000) :
    Checked (bldOf scan wr (matOf sf)) (cScan + (cWr + cMat17 + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_seq hs (checked_seq wr_checked (checked_matOf hf))

end Lvm6.Whir.PQ.BLD


end

-- ===== module MatSF =====
section

/-!
# CN-MATSF: phases S and F of the builder's `mat`

`sf = comp 0 (sPh ; sF)`: phase S writes the sample rows `RsA` (rows `r < 80`), phase F the fold coefficients
`(RfA j).coeff kk` (rows `80 + kk`) at the staging. **`sfOK : SFOK sf`**, **`sf_checked`**: its static facts.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Lvm6.Whir.PQ.BLD.MQ

open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Rep Lvm6.PQFields
open LeanVM.Protocol.Compile (Ev)

/-- The two phases. -/
def sfQ : Q := .seq sPh sF

/-- **SF**: the compiled phases. -/
def sf : XIR := comp 0 sfQ

instance (a : ℕ) : Decidable (ER a) := by unfold ER; infer_instance
instance (a : ℕ) : Decidable (IR a) := by unfold IR; infer_instance

/-- The register discipline, as a Boolean. -/
def wfB : ℕ → Q → Bool
  | _, .mulE d a b => decide (ER d ∧ ER a ∧ ER b)
  | _, .addE d a b => decide (ER d ∧ ER a ∧ ER b)
  | _, .invE d a => decide (ER d ∧ ER a)
  | _, .movE d a => decide (ER d ∧ ER a)
  | _, .cstE d _ _ => decide (ER d)
  | _, .ptE d r => decide (ER d ∧ IR r)
  | _, .ldE d r => decide (ER d ∧ IR r)
  | _, .ldK d r => decide (ER d ∧ IR r)
  | _, .ldI d r => decide (IR d ∧ IR r)
  | _, .stE r d => decide (IR r ∧ ER d)
  | _, .setI d _ => decide (IR d)
  | _, .opI _ d a b => decide (IR d ∧ (IR a ∨ a < 4) ∧ (IR b ∨ b < 4))
  | _, .imI r d => decide (IR r ∧ ER d)
  | k, .seq p q => wfB k p && wfB k q
  | k, .ite r p q => decide (IR r) && wfB k p && wfB k q
  | k, .loop n b => decide (k < 5 ∧ n < 2 ^ 64) && wfB (k + 1) b


theorem wfB_sound : ∀ (c : Q) (k : ℕ), wfB k c = true → WFQ k c
  | .mulE .., _, h | .addE .., _, h | .invE .., _, h | .movE .., _, h | .cstE .., _, h | .ptE .., _, h
  | .ldE .., _, h | .ldK .., _, h | .ldI .., _, h | .stE .., _, h | .setI .., _, h | .opI .., _, h
  | .imI .., _, h => by simpa [wfB, WFQ] using h
  | .seq p q, k, h => by
    simp only [wfB, Bool.and_eq_true] at h
    exact ⟨wfB_sound p k h.1, wfB_sound q k h.2⟩
  | .ite r p q, k, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, wfB_sound p k h.1.2, wfB_sound q k h.2⟩
  | .loop n b, k, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wfB_sound b (k + 1) h.2⟩

theorem wf_sf : WFQ 0 sfQ := wfB_sound _ _ (by decide +kernel)

/-- **The static facts**: well formed, fixed, no output, cost `≤ 170000000000`, size `≤ 76000`. -/
theorem sf_checked : Checked sf 170000000000 76000 := by
  unfold Checked; decide +kernel

theorem regs_eq : regs = 256 := rfl

/-- **SF's specification.** -/
theorem sfOK : SFOK sf := by
  intro I s cs ss vv l2 hInv hsz hB
  have hR0 : Rel (rd s.M) s.M ⟨rdE2 s.M, rd s.M⟩ :=
    ⟨hInv, hsz, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hR : Rel (rd s.M) (semXIR I sf s).M (evalQ (rd s.M) sfQ ⟨rdE2 s.M, rd s.M⟩) := sim I sfQ 0 s _ wf_sf hR0
  refine ⟨⟨hR.inv, Lvm6.FD.sem_oF I sf s sf_checked.2.2.1, fun x hx1 hx2 ↦ ?_⟩, fun xs hL hadm hX hW ↦ ?_⟩
  · rw [regs_eq] at hx1
    refine hR.hp x hx1 ?_
    have := Lvm6.Whir.PQ.BLD.map_ok
    rw [zw_eq]; dsimp only; omega
  have hq : ∀ k < 1024, QK (rd s.M) k < 2 ^ 17 := fun k hk ↦ by rw [QK_eq hX hk]; exact (xs k).isLt
  have e1 : evalQ (rd s.M) sfQ ⟨rdE2 s.M, rd s.M⟩ = evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩) :=
    ev_seq sPh sF _
  obtain ⟨hS, -⟩ := sPh_spec (inp := rd s.M) ⟨rdE2 s.M, rd s.M⟩ hq
  have hF := sF_spec (inp := rd s.M) (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩) (z := zeta' (decBo (l2Val l2))) hq
    (by rw [Nm_eq, zM_eq hB hL]; rfl) (by rw [VcM_eq hB hL]; exact natDeg_VpolB _)
  unfold At at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hz : ∀ a, Zw a → a % 2 = 0 → rdE2 (semXIR I sf s).M a =
      (evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M, rd s.M⟩)).e a := fun a h1 h2 ↦ by
    rw [hR.ez a h1 h2, e1]
  refine ⟨fun r hr j hj ↦ ?_, fun kk hkk j hj ↦ ?_⟩
  · rw [consts.2.2.2.2.2.2.2, hz _ (by unfold Zw aSt; omega) (by unfold aSt; omega),
      hF2 _ (by unfold aSt; omega) (by unfold aSt aR; omega), hS r hr j hj, RSl_eq hB hX hW hr]
  · rw [consts.2.2.2.2.2.2.2, show aSt + 2 * (513 * (80 + kk) + j) = stc kk j by unfold stc aR aSt; omega,
      hz _ (by unfold stc aR Zw at *; omega) (by unfold stc aR; omega), hF1 kk hkk j hj, Frow hB hL hX hW]

end Lvm6.Whir.PQ.BLD.MQ

end

-- ===== module BLDFinalSF =====
section

/-! # CN-BLD: `mat` with CN-MATSF's staging; `BuildOK` from `ScanOK` alone -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Lvm6.Whir.PQ.BLD

open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep

/-- **The matrix builder**. -/ def matB : XIR := matOf MQ.sf

theorem matB_ok : MatOK matB := matOK_of MQ.sfOK

theorem matB_checked : Checked matB cMat17 zMat := checked_matOf MQ.sf_checked

/-- **`BuildOK` of the builder from the scan's specification**. -/
theorem buildOK_scan {scan : XIR} (hscan : ScanOK scan) : BuildOK bFmt (bldOf scan wr matB) :=
  buildOK_final hscan MQ.sfOK

theorem checked_scan {scan : XIR} (hs : Checked scan cScan zScan) :
    Checked (bldOf scan wr matB) (cScan + (cWr + cMat17 + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_final hs MQ.sf_checked

end Lvm6.Whir.PQ.BLD


end
