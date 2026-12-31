-- Modified by the submitting authors to compose the two-tree verifier, extractor and certificate.
import StepHVerifier

import StepHFD

import Subfield32GlueXBClose

/-! ### Five-bit novel basis: the 19 Step H masks at `2^25` use `X_0 .. X_18` (the 4-bit `novelB` stops at `X_15`). -/
section NovelB5
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNPD
open Polynomial Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Finset

/-- The novel basis polynomial `X_u = Π_{i < 5, bit i of u} Ŵ_i` over `B32` (`u < 32`). -/
noncomputable def novelB5 (u : ℕ) : B32[X] := ∏ i ∈ range 5, if u.testBit i then WhB i else 1

theorem novelB5_ne_zero (u : ℕ) : novelB5 u ≠ 0 := by
  rw [novelB5, Finset.prod_ne_zero_iff]
  intro i hi
  split_ifs
  · exact WhB_ne_zero (by simp at hi; omega)
  · exact one_ne_zero

theorem natDegree_novelB5 {u : ℕ} (hu : u < 32) : (novelB5 u).natDegree = u := by
  rw [novelB5, natDegree_prod _ _ fun i hi ↦ by
    split_ifs
    · exact WhB_ne_zero (by simp at hi; omega)
    · exact one_ne_zero]
  have : ∀ i ∈ range 5, (if u.testBit i then WhB i else 1).natDegree =
      if u.testBit i then 2 ^ i else 0 := fun i hi ↦ by
    split_ifs
    · exact natDegree_WhB (by simp at hi; omega)
    · exact natDegree_one
  rw [Finset.sum_congr rfl this]
  interval_cases u <;> decide
end Lvm6.Whir.PQ.CNPD

namespace Lvm6.Whir.PQ.Wide17
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.Subfield32.Deployed
  Lvm6.PQFields

theorem map_novelB5 {u : ℕ} (hu : u < 32) :
    (novelB5 u).map (algebraMap B32 E2) = (Lvm6.Subfield32.Deployed.novelF u : E2[X]) := by
  rw [novelB5, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Whir.novel, Polynomial.map_prod, Polynomial.map_prod,
    show 64 = 5 + 59 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 59, ((if u.testBit (5 + x) then normVanishing (5 + x) else 1).map
      (algebraMap K E2)) = 1 :=
    prod_eq_one fun i _ ↦ by
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (by
        calc (32 : ℕ) = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (5 + i) := Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  rw [h1, mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact map_WhB (by simp at hi; omega)
  · simp
end Lvm6.Whir.PQ.Wide17
end NovelB5

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
namespace Lvm6.Subfield32.Fast.StepH
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Deployed
open Lvm6.Subfield32.Whir (bitsToNat bitsToNat_lt testBit_bitsToNat)
open Finset

private theorem matchesUpper (u : Fin 17 → Bool) (a k : ℕ) (ha : a < 2^17) :
    bitsToNat u / 2^k = a / 2^k ↔ ∀ i : Fin 17, k ≤ i.val → u i = a.testBit i.val := by
  constructor
  · intro h i hi
    have he := congrArg (fun n : ℕ => n.testBit (i.val-k)) h
    simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi] at he
    exact (testBit_bitsToNat u i).symm.trans he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j+k < 17
    · exact (testBit_bitsToNat u ⟨j+k,hj⟩).trans (h _ (Nat.le_add_left _ _))
    · have hp : 2^17 ≤ 2^(j+k) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (bitsToNat_lt u) hp),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hp)]

private noncomputable def cubeProd (f : ℕ → FE2 × FE2) (u : Fin 17 → Bool) : E2 :=
  ∏ i : Fin 17, if u i then FE2.toE2 (f i).2 else FE2.toE2 (f i).1

private theorem factor_corner (p : Term) (i : ℕ) (b : Bool) :
    factorD p i (if b then 1 else 0) =
      if b then FE2.toE2 (p.coeff i).2 else FE2.toE2 (p.coeff i).1 := by
  cases b <;> simp [factorD]

private theorem block_eval (a : FE2) (f : ℕ → FE2 × FE2) (u : Fin 17 → Bool)
    (s k : ℕ) (hs : s < 2^17) :
    prodL (factorD (block a f s k)) 17 (bl u) =
      if bitsToNat u / 2^k = s / 2^k then cubeProd f u else 0 := by
  rw [prodL_bl]
  split_ifs with h
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [factor_corner]
    by_cases hi : i.val < k
    · simp only [block, if_pos hi]
    · have he := (matchesUpper u s k hs).mp h i (by omega)
      simp only [block, if_neg hi, he]
      cases s.testBit i.val <;> rfl
  · rw [matchesUpper u s k hs] at h
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [factor_corner]
    simp only [block, if_neg (not_lt.mpr hi)]
    cases h₁ : u i <;> cases h₂ : s.testBit i.val <;> simp_all only [hne, h₁, h₂, Bool.false_eq_true,
      if_true, if_false, toE2_zero', ne_eq, not_true_eq_false, false_implies]

private theorem addColumn_eval (a : FE2) (f : ℕ → FE2 × FE2) (u : Fin 17 → Bool) (ps : List Term) :
    wtD (addColumn a f ps) (bl u) =
      (if bitsToNat u < 69888 then FE2.toE2 a * cubeProd f u else 0) + wtD ps (bl u) := by
  rw [addColumn, wtD, wtD, wtD, block_eval _ _ _ _ _ (by decide),
    block_eval _ _ _ _ _ (by decide), block_eval _ _ _ _ _ (by decide)]
  have hx := bitsToNat_lt u
  simp only [show (block a f 0 16).scale = a from rfl, show (block a f 65536 12).scale = a from rfl,
    show (block a f 69632 8).scale = a from rfl, Nat.reducePow, Nat.reduceDiv]
  split_ifs <;> first | omega | simp

private def colAcc (g : FE2) (X : ℕ → Array FE2) (n : ℕ) : FE2 × Array (FE2 × Array FE2) :=
  (List.range n).foldl (fun b j => (b.1 * g, b.2.push (b.1, X j))) (g * g, #[])

private def colTerms (cs : Array (FE2 × Array FE2)) : List Term :=
  cs.foldl (fun ps c => addColumn c.1 (fun i => (1, c.2[i]?.getD 0)) ps) []

private noncomputable def basisProd (v : Array FE2) (u : Fin 17 → Bool) : E2 :=
  ∏ i : Fin 17, if u i then FE2.toE2 (v[i.val]?.getD 0) else 1

private theorem colAcc_spec (g : FE2) (X : ℕ → Array FE2) (n : ℕ) (u : Fin 17 → Bool) :
    FE2.toE2 (colAcc g X n).1 = FE2.toE2 g ^ (2+n) ∧
    wtD (colTerms (colAcc g X n).2) (bl u) =
      if bitsToNat u < 69888 then
        ∑ j ∈ range n, FE2.toE2 g ^ (2+j) * basisProd (X j) u else 0 := by
  induction n with
  | zero =>
    constructor
    · change FE2.toE2 (g * g) = _
      rw [toE2_mul', Nat.add_zero, pow_two]
    · change (0 : E2) = _
      simp
  | succ n ih =>
    have hn : colAcc g X (n+1) =
        ((colAcc g X n).1 * g, (colAcc g X n).2.push ((colAcc g X n).1, X n)) := by
      simp only [colAcc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hn]
    constructor
    · rw [toE2_mul', ih.1, ← Nat.add_assoc, pow_succ]
    · have hp : ∀ v : Array FE2, cubeProd (fun i => (1, v[i]?.getD 0)) u = basisProd v u := by
        intro v
        simp only [cubeProd, basisProd, toE2_one']
      simp only [colTerms, Array.foldl_push, addColumn_eval, hp, ih.1, Finset.sum_range_succ]
      unfold colTerms at ih
      rw [ih.2]
      split_ifs <;> simp [add_comm]

private def colBases (chi qv : List FE2) (j : ℕ) : Array FE2 :=
  basis base17 (if j < 8 then chi.getD j 0 else ptF (posNF 25 5 qv (j-8)))

private theorem columns_pair (chi qv : List FE2) :
    columns chi qv = (colAcc (qv.getD 5 0) (colBases chi qv) 32).swap := by
  simp only [columns, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, colAcc, List.range_eq_range', colBases]
  rfl

private theorem final_prod (r zs : List FE2) (u : Fin 17 → Bool) :
    cubeProd (fun i => if i < 10 then (1 - r.getD i 0,r.getD i 0)
      else (1,(basis base7 (zs.getD 0 0))[i-10]?.getD 0)) u =
    ∏ i : Fin 17, if i.val < 10 then
        (if u i then FE2.toE2 (r.getD i.val 0) else 1 - FE2.toE2 (r.getD i.val 0))
      else if u i then FE2.toE2 ((basis base7 (zs.getD 0 0))[i.val-10]?.getD 0) else 1 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < 10 <;> simp only [hi, if_true, if_false, toE2_sub', toE2_one']

/-- The actual 17-bit weight on a Boolean corner. The three aligned blocks remove
all indices beyond the 546 rows of 128 coefficients. -/
theorem wtD_nextTerms_cube (chi qv r zs : List FE2) (u : Fin 17 → Bool) :
    wtD (nextTerms (columns chi qv) r zs) (bl u) =
    if bitsToNat u < 69888 then
      (∑ j : Fin 32, FE2.toE2 (qv.getD 5 0) ^ (2 + j.val) *
        ∏ i : Fin 17, if u i then FE2.toE2 ((basis base17
          (if j.val < 8 then chi.getD j.val 0 else ptF (posNF 25 5 qv (j.val-8))))[i.val]?.getD 0)
          else 1) +
      FE2.toE2 (qv.getD 5 0) ^ 34 *
        (∏ i : Fin 17, if i.val < 10 then
            (if u i then FE2.toE2 (r.getD i.val 0) else 1 - FE2.toE2 (r.getD i.val 0))
          else if u i then FE2.toE2 ((basis base7 (zs.getD 0 0))[i.val-10]?.getD 0) else 1)
    else 0 := by
  have h := colAcc_spec (qv.getD 5 0) (colBases chi qv) 32 u
  rw [columns_pair]
  simp only [nextTerms, Prod.fst_swap, Prod.snd_swap, addColumn_eval, final_prod, h.1]
  unfold colTerms at h
  rw [h.2, Finset.sum_range]
  split_ifs
  · exact add_comm _ _
  · exact add_zero _

end Lvm6.Subfield32.Fast.StepH
end


section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast.StepH
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Deployed

theorem wr_nextTerms (chi qv r zs : List FE2) :
    WR 12 5 (wt (nextTerms (columns chi qv) r zs)) (weight (nextTerms (columns chi qv) r zs)) :=
  weight_ok (nextTerms (columns chi qv) r zs)

theorem wok_nextTerms (chi qv r zs : List FE2) :
    (Lvm6.Whir.PQ.TermP1.V2 Lvm6.Whir.PQ.BLD.bFmt).WOK (wt (nextTerms (columns chi qv) r zs)) :=
  (wr_nextTerms chi qv r zs).1

theorem tw_finPQ_nextTerms (chi qv r zs : List FE2) (σ : FE2) (sv v : List FE2)
    (hsv : smpOKF sv = true) :
    TwinF id
      (Lvm6.Whir.PQ.finPQP Lvm6.Whir.chalE2T (Lvm6.Whir.PQ.TermP1.V2 Lvm6.Whir.PQ.BLD.bFmt)
        (wt (nextTerms (columns chi qv) r zs)) (FE2.toE2 σ)
        (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2))
      (fFinPQ pvF respF (weight (nextTerms (columns chi qv) r zs)) σ sv v) :=
  tw_finPQ Lvm6.Whir.PQ.BLD.bFmt pvF respF pvOK (respOK _) _ _ σ sv v
    (wr_nextTerms chi qv r zs) hsv

end Lvm6.Subfield32.Fast.StepH
end


noncomputable section
namespace Lvm6.StepH.MathBridge
open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.PQFields Lvm6.Whir.PQ
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Whir Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH
open scoped Classical NNReal

abbrev D := DomB 25 (by decide)
abbrev Bit10 := Fin 10 → Bool
abbrev Bit17 := Fin 17 → Bool
abbrev Sp := Split B32 B32 Bit10 1024
abbrev Input := Table B32 (Fin 4 × Bit10) 64
abbrev Masks := Fin 19 → E2
abbrev Out (R : Type) [AddCommGroup R] [Module E2 R] := EndGen E2 R 4 19 8 10
def d : B32 := CNPD.cB 10
def xs (i : Fin 19) : B32[X] := C (d⁻¹ ^ 4) * CNPD.novelB5 i
def ψ (σ : Sp) (z : E2) (m : Masks) :=
  psiGen σ BLD.bFmt (BLD.bFmt.coord 0) xs z m
def scale (z : E2) := (d : E2) * z
def rawψ (z : E2) (m : Masks) (i : Fin 4) : B32[X] :=
  aeval (CNPD.WhB 10) (PolyMultLevels.rep B32 z (BLD.bFmt i)) +
  aeval (CNPD.WhB 10) (minpoly B32 z) *
    ∑ l, C (BLD.bFmt.coord 0 (m l * BLD.bFmt i)) * CNPD.novelB5 l

def ScaleStatement : Prop :=
  Function.Bijective scale ∧ (∀ z : E2, scale z ∈ P17aOne.GensIm ↔ z ∈ P17aOne.GensIm) ∧
  ∀ (σ : Sp), σ.sg = CNPD.vanB 10 → ∀ (z : E2), IsGenerator B32 z →
    ∀ (m : Masks) (i : Fin 4), ψ σ (scale z) m i = rawψ z m i ∧ (rawψ z m i).degree < 8192

def AtPointStatement : Prop :=
  ∀ (σ : Sp), σ.sg = CNPD.vanB 10 → ∀ (z : FE2), IsGenerator B32 z.toE2 →
  ∀ (m : Fin 19 → FE2) (x : FE2) (a : Fin 4 → FE2),
  ((projection (z :: List.ofFn m)).atPoint (StepH.basis base17 x) (Array.ofFn a)).toE2 =
    ∑ i, aeval x.toE2 (ψ σ (scale z.toE2) (fun j => (m j).toE2) i) * (a i).toE2

def TraceStatement : Prop :=
  ∀ (cl : StackClaim6) (l : List Ev), (whirStepH cl).after l = some (.ret true) →
  ∃ (rs : List Lvm6.V.RndF) (hi chi pins h r zs sv v qv : List FE2) (rows : List (List K))
    (σ : E2) (pre rest : List Ev),
    l = pre ++ rest ∧ validPins chi = true ∧
    (zs.getD 0 0).im ≠ 0 ∧ smpOKF sv = true ∧
    σ = (nextTarget (columns chi qv) pins h zs (valuesP rs hi qv rows)).toE2 ∧
    (finPQP chalE2T (TermP1.V2 BLD.bFmt) (wt (nextTerms (columns chi qv) r zs)) σ
      (gv (sv.map FE2.toE2)) (v.map FE2.toE2)).after rest = some (.ret true)

def eps1 : ℝ≥0 := 2023 * (2 : ℝ≥0)⁻¹ ^ 139
def eps2 : ℝ≥0 := 2023 * (2 : ℝ≥0) ^ 10 * (2 : ℝ≥0)⁻¹ ^ 139
def passes (V : D → E2) (σ : Sp) (z : E2) (m : Masks) (G : B32[X]) : Finset D :=
  passing univ (fun a x => BLD.bFmt.repr (V x) a) (ψ σ z m) G

def SoundStatement : Prop :=
  ∀ {R : Type} [AddCommGroup R] [Module E2 R] (σ : Sp) (V : D → E2)
    (ω : Bit10 → Dual E2 (E2[X] × R)) (p : Bit10 → R) (val : E2),
  ∃ f : (Fin 8 → E2) → (Fin 4 → Fin 8 → E2) → Input,
    (stepHGen (c := 4) (e := 19) (τ := 8) 64 P17aOne.GensIm ω val eps1 eps2).RBR fun o =>
      ∀ {Rn : Type} [AddCommGroup Rn] [Module E2 Rn] (x : NextGen σ p Rn o 17)
        {Q : Type} [Fintype Q] (pts : Q → Fin 24 → D) {εq : ℝ≥0},
        (∀ S : Finset D, S.card < 1563868 → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) →
      ∀ (T : Bit17 → B32[X]), (∑ b, x.cell b (T b)).degree < 69888 →
      (x.test BLD.bFmt (BLD.bFmt.coord 0) xs V pts (εq + (34 : ℕ) / Fintype.card E2)).RBR fun e =>
        e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B32 E2), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
        let G := ∑ b, x.cell b (T b)
        let U := σ.word BLD.bFmt (f o.χ o.π)
        let S := passes V σ o.ζ o.Z G
        o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) xs V p 69888 1563868 G ∧
        x.val (G.map (algebraMap B32 E2)) = x.v ∧
        (∑ u, ω u (PolyMultLevels.fold BLD.bFmt fun a => (f o.χ o.π (a,u) : B32[X]), p u)) = val ∧
        1563868 ≤ S.card ∧ U.degree < 65536 ∧ (S.filter fun y => ev U y ≠ V y).card ≤ 18

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem d_ne : d ≠ 0 := by
  have hp : ∀ v < 2 ^ 10, CNPD.ptB (2^10) ≠ CNPD.ptB v := by
    intro v hv h
    have e := congrArg (fun y : B32 => (y : E2)) h
    change (CNPD.ptB (2^10) : E2) = (CNPD.ptB v : E2) at e
    rw [CNPD.ptB_coe (by decide : 2^10 < 2^32), CNPD.ptB_coe (by omega : v < 2^32)] at e
    exact (ne_of_gt hv) (Lvm6.Subfield32.point_injOn (by change 2^10 < 2^64; decide)
      (by change v < 2^64; omega) ((algebraMap K E2).injective e))
  rw [d, CNPD.cB, CNPD.vanB, eval_prod]
  refine prod_ne_zero_iff.mpr fun v hv => ?_
  rw [eval_add, eval_X, eval_C]
  intro e
  have hh := eq_neg_of_add_eq_zero_left e
  exact hp v (mem_range.mp hv) (by simpa only [CharTwo.neg_eq] using hh)

theorem xs_degree (i : Fin 19) : (xs i).degree = (i : ℕ) := by
  have h : (i : ℕ) < 32 := by omega
  rw [xs, degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero d_ne)))
    (CNPD.novelB5_ne_zero _)), natDegree_C_mul (pow_ne_zero _ (inv_ne_zero d_ne)), CNPD.natDegree_novelB5 h]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem coord_ne : BLD.bFmt.coord 0 ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (BLD.bFmt 0)
  simp at e

theorem word_lt (σ : Sp) (f : Input) : (σ.word BLD.bFmt f).degree < 65536 := by
  unfold Split.word
  rw [← Nat.cast_ofNat (R := WithBot ℕ) (n := 65536)]
  refine deg_sum_lt (n := 65536) univ ?_
  intro a _
  refine deg_mul_lt (d := 0) (n := 1024*64) (natDegree_C _).le ?_ (by decide)
  exact lt_of_le_of_lt degree_map_le (σ.asm_deg (H := 64) fun u => mem_degreeLT.mp (f (a,u)).2)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
theorem sound_ok : SoundStatement := by
  intro R _ _ σ V ω p val
  obtain ⟨hce,hej,hN,hA,hn,hj,hJ,h1,h2⟩ := stepHC4Check_sound stepHC4_final_P1_546_dom25
  have hsize : D.card = 2 ^ 25 := card_DomB _ _
  have hc := folded_step_sound_gen (H := 64) (N := 69888) (As := 1563868) (j₁ := 18)
    (τ := 8) (Dom := D) (Z := P17aOne.GensIm) (εz := (2 : ℝ≥0)⁻¹ ^ 120)
    (εζ := (2 : ℝ≥0)⁻¹ ^ 120) (ε₁ := eps1) (ε₂ := eps2)
    σ BLD.bFmt coord_ne xs xs_degree (fun _ => P17aOne.gen_of_mem_GensIm)
    (by decide) hce hej (by decide) hN hA (by rw [hsize]; exact hn)
    (by rw [hsize,card_E2,card_B32]; exact hj) (by rw [hsize]; exact hJ)
    (by positivity) (by positivity) (by rw [hsize,P17aOne.card_GensIm]; exact h1)
    (by rw [P17aOne.card_GensIm]; exact h2) V ω p val
  obtain ⟨f,hf⟩ := hc
  refine ⟨f, hf.mono ?_⟩
  intro o ho Rn _ _ x Q _ pts εq cov T hT
  refine (stepFixedWord_gen BLD.bFmt (BLD.bFmt.coord 0) xs V x pts cov T hT).mono ?_
  intro e he ht
  obtain ⟨hvalid,hval⟩ := he ht
  obtain ⟨hclaim,herr⟩ := ho _ hvalid.1 hvalid.2.1 hvalid.2.2
  refine ⟨hvalid,hval,hclaim,hvalid.1.2.2,word_lt σ (f o.χ o.π),?_⟩
  dsimp only [passes, ψ]
  rw [filter_congr_decidable _ _ _] at herr
  exact herr


private theorem coe_map (u : B32) : (u : E2) = algebraMap B32 E2 u := rfl
theorem scale_def (z : E2) : scale z = algebraMap B32 E2 d * z := by
  unfold scale
  exact congrArg (fun x => x * z) (coe_map d)

theorem scale_ne : (d : E2) ≠ 0 := by exact_mod_cast d_ne

theorem scale_gen (z : E2) : scale z ∈ P17aOne.GensIm ↔ z ∈ P17aOne.GensIm := by
  have hd : (d : E2).im = 0 := im_of_mem_B32 d.2
  have hr : (d : E2).re ≠ 0 := by
    intro e
    apply scale_ne
    exact QuadraticAlgebra.ext e hd
  rw [P17aOne.mem_GensIm, P17aOne.mem_GensIm, scale, QuadraticAlgebra.im_mul]
  simp [hd, hr]

theorem gen_scale {z : E2} (hz : IsGenerator B32 z) : IsGenerator B32 (scale z) :=
  P17aOne.gen_of_mem_GensIm ((scale_gen z).mpr (P17aOne.mem_GensIm.mpr ((isGen_B32_iff z).mp hz)))

def lin : B32[X] := C d * X

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem lin_deg : lin.natDegree = 1 := by rw [lin,natDegree_C_mul d_ne,natDegree_X]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem rep_scale {z : E2} (hz : IsGenerator B32 z) (y : E2) :
    (PolyMultLevels.rep B32 (scale z) y).comp lin = PolyMultLevels.rep B32 z y := by
  have hr := rep_spec (gen_scale hz) y
  have hv : aeval z ((PolyMultLevels.rep B32 (scale z) y).comp lin) = y := by
    rw [aeval_comp, lin, map_mul, aeval_C, aeval_X]
    simp only [← scale_def]
    exact hr.2
  have hdeg : ((PolyMultLevels.rep B32 (scale z) y).comp lin).degree < finrank B32 E2 := by
    rcases (deg_lt_iff _ _).mp hr.1 with h|h
    · rw [h, zero_comp]; simp
    · exact (deg_lt_iff _ _).mpr (.inr (by rw [natDegree_comp,lin_deg,mul_one]; exact h))
  exact ((rep_unique hz hdeg).symm.trans (congrArg _ hv))

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem min_scale {z : E2} (hz : IsGenerator B32 z) :
    (minpoly B32 (scale z)).comp lin = C (d ^ 4) * minpoly B32 z := by
  let p := (minpoly B32 (scale z)).comp lin
  have hz' := gen_scale hz
  have hdeg : p.natDegree = 4 := by
    unfold p; rw [natDegree_comp, lin_deg, mul_one, P17a.natDegree_minpoly_of_gen hz']
  have hlead : p.leadingCoeff = d ^ 4 := by
    unfold p
    rw [leadingCoeff_comp (by rw [lin_deg]; decide),
      (minpoly.monic (IsIntegral.of_finite B32 (scale z))).leadingCoeff,
      P17a.natDegree_minpoly_of_gen hz', one_mul, lin, leadingCoeff_C_mul_X]
  have nz : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hdeg; contradiction
  have hdiv : minpoly B32 z ∣ p * C p.leadingCoeff⁻¹ := by
    apply minpoly.dvd
    unfold p
    rw [map_mul, aeval_comp, lin, map_mul, aeval_C, aeval_X]
    simp only [← scale_def]
    rw [minpoly.aeval, zero_mul]
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite B32 z))
    (monic_mul_leadingCoeff_inv nz) hdiv (by
      rw [P17a.natDegree_minpoly_of_gen hz,mul_comm]
      exact (natDegree_C_mul_le _ _).trans hdeg.le)
  change p = _
  rw [← he, ← hlead, mul_comm, mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr nz), map_one, mul_one]

private theorem map_id (u : B32) : algebraMap B32 B32 u = u := rfl
theorem lin_wh : aeval (CNPD.WhB 10) lin = CNPD.vanB 10 := by
  rw [lin, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_apply]
  rw [map_id, CNPD.WhB, ← show d = CNPD.cB 10 from rfl]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ d_ne, map_one, one_mul]

theorem scale_eq (σ : Sp) (hσ : σ.sg = CNPD.vanB 10)
    {z : E2} (hz : IsGenerator B32 z) (m : Masks) (i : Fin 4) :
    ψ σ (scale z) m i = rawψ z m i := by
  have r := congrArg (aeval (CNPD.WhB 10)) (rep_scale hz (BLD.bFmt i))
  have p := congrArg (aeval (CNPD.WhB 10)) (min_scale hz)
  rw [aeval_comp,lin_wh] at r
  rw [aeval_comp,lin_wh,map_mul,aeval_C,Polynomial.algebraMap_apply, map_id] at p
  rw [ψ,psiGen,hσ,r,p,rawψ]
  apply congrArg (aeval (CNPD.WhB 10) (PolyMultLevels.rep B32 z (BLD.bFmt i)) + ·)
  rw [mul_comm (C _),mul_assoc,Finset.mul_sum]
  apply congrArg (aeval (CNPD.WhB 10) (minpoly B32 z) * ·)
  refine sum_congr rfl fun j _ => ?_
  rw [xs,mul_left_comm (C (d ^ 4)),← mul_assoc (C (d ^ 4)),← map_mul, ← mul_pow,
    mul_inv_cancel₀ d_ne,one_pow,map_one,one_mul]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem raw_degree {z : E2} (hz : IsGenerator B32 z) (m : Masks) (i : Fin 4) :
    (rawψ z m i).degree < 8192 := by
  have h (p : B32[X]) (hp : p.natDegree ≤ 4) : (aeval (CNPD.WhB 10) p).natDegree ≤ 4096 := by
    rw [aeval_eq_comp, natDegree_comp]
    exact (Nat.mul_le_mul (natDegree_map_le.trans hp)
      ((natDegree_C_mul_le _ _).trans (CNPD.natDegree_vanB 10).le)).trans (by decide)
  rw [rawψ, ← Nat.cast_ofNat (R := WithBot ℕ) (n := 8192)]
  apply deg_add_lt
  · apply (deg_lt_iff _ _).mpr
    have hrep := (rep_spec hz (BLD.bFmt i)).1
    rw [finrank_B32] at hrep
    right
    apply lt_of_le_of_lt (h _ ?_) (by decide)
    rcases (deg_lt_iff _ _).mp hrep with e|e
    · rw [e,natDegree_zero]; decide
    · exact e.le
  refine deg_mul_lt (h _ (P17a.natDegree_minpoly_of_gen hz).le) (n := 19) ?_ (by decide)
  refine deg_sum_lt _ fun j _ => ?_
  refine deg_mul_lt (natDegree_C _).le (n := 19) ?_ (by decide)
  exact (deg_lt_iff _ _).mpr (.inr (by rw [CNPD.natDegree_novelB5 (by omega : (j:ℕ) < 32)]; omega))

theorem scale_ok : ScaleStatement := by
  refine ⟨?_, scale_gen, fun σ hσ z hz m i => ⟨scale_eq σ hσ hz m i, raw_degree hz m i⟩⟩
  refine ⟨fun _ _ e => mul_left_cancel₀ scale_ne e, fun x => ⟨(d : E2)⁻¹ * x, ?_⟩⟩
  rw [scale, mul_inv_cancel_left₀ scale_ne]



open Lvm6.V
set_option maxRecDepth 4096
def valAt (a : Array FE2) (i : ℕ) : E2 := (a[i]?.getD 0).toE2

theorem val_map {α : Type} (a : Array α) (f : α → FE2) (i : ℕ) (h : i < a.size) :
    valAt (a.map f) i = (f a[i]).toE2 := by
  simp [valAt, h]

theorem val_range (f : ℕ → FE2) (i n : ℕ) (h : i < n) :
    valAt ((Array.range n).map f) i = (f i).toE2 := by
  rw [val_map _ _ _ (by simpa)]
  simp

theorem val_ofFn {n : ℕ} (a : Fin n → FE2) (i : Fin n) :
    valAt (Array.ofFn a) i.val = (a i).toE2 := by simp [valAt]

theorem sumFE (f : ℕ → FE2) (n : ℕ) :
    ((List.range n).foldl (fun s i => s + f i) (0:FE2)).toE2 = ∑ i ∈ range n, (f i).toE2 := by
  induction n with
  | zero => exact toE2_zero'.trans (sum_range_zero _).symm
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,toE2_add',ih,sum_range_succ]

theorem prodFE (f : ℕ → FE2) (s : FE2) (n : ℕ) :
    ((List.range n).foldl (fun t i => t * f i) s).toE2 = s.toE2 * ∏ i ∈ range n, (f i).toE2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,toE2_mul',ih,prod_range_succ,mul_assoc]

theorem dot_eq (a b : Array FE2) {n : ℕ} (h : min a.size b.size = n) :
    (StepH.dot a b).toE2 = ∑ i : Fin n, valAt a i * valAt b i := by
  have hd : StepH.dot a b = (List.range n).foldl (fun s i => s + a[i]?.getD 0 * b[i]?.getD 0) 0 := by
    simp only [StepH.dot, h, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl, pure_bind, List.range_eq_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
    rfl
  rw [hd, sumFE (fun i => a[i]?.getD 0 * b[i]?.getD 0),sum_range]
  simp only [valAt,toE2_mul']

theorem skipFE (v : ℕ → FE2) (s : FE2) (n k : ℕ) :
    ((Array.range n).foldl (fun t j => if k == j then t else t * v j) s).toE2 =
      s.toE2 * ∏ j ∈ (range n).erase k, (v j).toE2 := by
  rw [← Array.foldl_toList,Array.toList_range]
  have eq : (fun (t : FE2) j => if k == j then t else t * v j) =
      (fun t j => t * (if j = k then 1 else v j)) := by
    funext t j
    by_cases e : j = k
    · subst j
      simp
    · simp [e, Ne.symm e]
  rw [eq, prodFE (fun j => if j = k then 1 else v j)]
  congr 1
  simp only [apply_ite FE2.toE2, toE2_one']
  rw [← Finset.filter_ne', Finset.prod_filter]
  simp only [ne_eq, ite_not]

theorem theta_ok (i : Fin 4) : (StepH.theta i).toE2 = BLD.bFmt i := by
  rw [BLD.bFmt_apply]
  fin_cases i <;> rfl

open Lvm6.Subfield32.Whir (vanishing vanishingAt basisVec normVanishing)
def vE (x : E2) (n : ℕ) := aeval x (vanishing n)
def cE (n : ℕ) := algebraMap K E2 (vanishingAt n (basisVec n))
def basisE (x : E2) (i : ℕ) := vE x i * (cE i)⁻¹

theorem vE_step (x : E2) (n : ℕ) :
    vE x (n+1) = vE x n * (vE x n + cE n) := by
  rw [vE,Lvm6.Subfield32.Whir.vanishing_succ,map_mul,map_add,aeval_C]; rfl

def rts (n : ℕ) := roots ((List.range n).map fun i => ptF (2^i))

theorem rts_succ (n : ℕ) :
    rts (n+1) = rts n ++ [vanish (rts n) (ptF (2^n))] := by
  simp only [rts,StepH.roots,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem vE_ptE (n : ℕ) : vE (ptE (2^n)) n = cE n := by
  rw [vE,ptE,aeval_algebraMap_apply,aeval_def,Algebra.algebraMap_self,eval₂_id,
    Lvm6.Subfield32.Whir.eval_vanishing]
  rfl

theorem vanish_eq (x : FE2) (n : ℕ) : (vanish (rts n) x).toE2 = vE x.toE2 n := by
  induction n generalizing x with
  | zero =>
    change x.toE2 = _
    rw [vE,Lvm6.Subfield32.Whir.vanishing_zero,aeval_X]
  | succ n ih =>
    rw [rts_succ,vanish,List.foldl_append,List.foldl_cons,List.foldl_nil,toE2_mul',toE2_add',vE_step]
    unfold vanish at ih ⊢
    rw [ih,ih,toE2_ptF,vE_ptE]

def bacc (x : FE2) (n : ℕ) := (normalize (rts n)).foldl
  (fun (s : FE2 × Array FE2) p => (s.1 * (s.1 + p.1),s.2.push (s.1 * p.2))) (x,#[])

theorem bacc_spec (x : FE2) (n : ℕ) :
    (bacc x n).1.toE2 = vE x.toE2 n ∧ (bacc x n).2.size = n ∧
    ∀ i < n, valAt (bacc x n).2 i = basisE x.toE2 i := by
  induction n with
  | zero =>
    refine ⟨?_,rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    change x.toE2 = _
    rw [vE,Lvm6.Subfield32.Whir.vanishing_zero,aeval_X]
  | succ n ih =>
    let t := vanish (rts n) (ptF (2^n))
    have ht : t.toE2 = cE n := by
      unfold t; rw [vanish_eq,toE2_ptF,vE_ptE]
    have eq : bacc x (n+1) = ((bacc x n).1 * ((bacc x n).1 + t),
        (bacc x n).2.push ((bacc x n).1 * t⁻¹)) := by
      simp only [bacc,rts_succ,StepH.normalize,List.map_append,List.map_cons,List.map_nil,
        List.foldl_append,List.foldl_cons,List.foldl_nil,t]
    rw [eq]
    refine ⟨?_,by simp only [Array.size_push,ih.2.1],fun i hi => ?_⟩
    · rw [toE2_mul',toE2_add',ih.1,ht,vE_step]
    · simp only [valAt,Array.getElem?_push,ih.2.1]
      split_ifs with he
      · subst i
        simp only [Option.getD_some,toE2_mul',FE2.toE2_inv,ih.1,ht,basisE]
      · exact ih.2.2 i (by omega)

theorem basis_eq (x : FE2) {i : ℕ} (hi : i < 17) :
    valAt (StepH.basis base17 x) i = basisE x.toE2 i :=
  (bacc_spec x 17).2.2 i hi

theorem wh_eval (x : E2) {i : ℕ} (hi : i < 32) : aeval x (CNPD.WhB i) = basisE x i := by
  have hc := coe_vanB_eval i hi.le _ (basisVec i) (CNPD.ptB_coe (Nat.pow_lt_pow_right (by decide) hi))
  rw [CNPD.WhB,map_mul,aeval_C,map_inv₀,← coe_B32,CNPD.cB,hc,← eval_map_algebraMap,
    Wide17.map_vanB hi.le,Lvm6.Subfield32.Deployed.vanF,eval_map_algebraMap,mul_comm]
  rfl

def grow (a : Array FE2) (z : FE2) (n : ℕ) :=
  (List.range n).foldl (fun (b : Array FE2) j => b.push (b[j]?.getD 0 * z)) a

theorem grow_spec (a : Array FE2) (z : FE2) (n : ℕ) (hn : n ≤ a.size) :
    (grow a z n).size = a.size + n ∧
    (∀ j < a.size, valAt (grow a z n) j = valAt a j) ∧
    ∀ j < n, valAt (grow a z n) (a.size+j) = valAt a j * z.toE2 := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    specialize ih (by omega)
    have e : grow a z (n+1) = (grow a z n).push ((grow a z n)[n]?.getD 0 * z) := by
      simp only [grow,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [e]
    refine ⟨by rw [Array.size_push,ih.1,Nat.add_assoc],fun j hj => ?_,fun j hj => ?_⟩
    · rw [valAt,Array.getElem?_push,ih.1,ite_eq_right (by omega)]
      exact ih.2.1 j hj
    · rw [valAt,Array.getElem?_push,ih.1]
      split_ifs with h
      · have : j = n := by omega
        subst j
        rw [Option.getD_some,toE2_mul']
        exact congrArg (· * z.toE2) (ih.2.1 n (by omega))
      · exact ih.2.2 j (by omega)

def expA (v : Array FE2) (n : ℕ) :=
  (List.range n).foldl (fun (a : Array FE2) i => grow a (v[i]?.getD 0) a.size) #[1]
theorem expand_eq (v : Array FE2) (n : ℕ) : StepH.expand v n = expA v n := by
  simp only [StepH.expand,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,expA,grow,List.range_eq_range',Std.Legacy.Range.size,tsub_zero,add_tsub_cancel_right,Nat.div_one]
  rfl

theorem expA_spec (v : Array FE2) (n : ℕ) :
    (expA v n).size = 2 ^ n ∧ ∀ j < 2 ^ n,
    valAt (expA v n) j = ∏ i ∈ range n, if j.testBit i then valAt v i else 1 := by
  induction n with
  | zero =>
    refine ⟨rfl,fun j hj => ?_⟩
    rw [show j = 0 by simp at hj; exact hj,prod_range_zero]
    exact toE2_one'
  | succ n ih =>
    have e : expA v (n+1) = grow (expA v n) (v[n]?.getD 0) (expA v n).size := by
      simp only [expA,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have g := grow_spec (expA v n) (v[n]?.getD 0) _ le_rfl
    rw [e,pow_succ]
    refine ⟨by rw [g.1,ih.1,mul_two],fun j hj => ?_⟩
    rw [prod_range_succ]
    by_cases h : j < 2 ^ n
    · rw [g.2.1 j (by rw [ih.1]; exact h),ih.2 j h,Nat.testBit_eq_false_of_lt h]
      simp
    · let k := j - 2^n
      have hk : k < 2^n := by unfold k; omega
      have ej : j = 2^n + k := by unfold k; omega
      have hjn : j.testBit n = true := by
        rw [ej,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hk]
        rfl
      rw [hjn,ite_eq_left rfl,show j = (expA v n).size + k by rw [ih.1]; exact ej,
        g.2.2 k (by rw [ih.1];exact hk),ih.2 k hk,ih.1]
      apply congrArg (· * valAt v n)
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]

theorem small_eval (x : FE2) (j : Fin 19) :
    valAt (StepH.expand (StepH.basis base17 x) 5) j.val = aeval x.toE2 (CNPD.novelB5 j) := by
  rw [expand_eq,(expA_spec _ 5).2 j.val (by change j.val < 32; omega),CNPD.novelB5,map_prod]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  split_ifs
  · rw [basis_eq _ (by omega),wh_eval _ (by omega)]
  · rw [map_one]


def fr (u : E2) : E2 := (fun x : E2 => x ^ 2)^[32] u
def orb (z : E2) (k : ℕ) : E2 := fr^[k] z

theorem fr_pow (z : E2) : fr z = z ^ (2 ^ 32) := by
  have e (n : ℕ) : (fun x : E2 => x ^ 2)^[n] z = z ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,← pow_mul,← pow_succ]
  exact e 32

def frAlg : E2 →ₐ[B32] E2 :=
  { iterateFrobenius E2 2 32 with
    commutes' := fun u => by
      change iterateFrobenius E2 2 32 (u : E2) = (u : E2)
      rw [iterateFrobenius_def]
      exact mem_B32.mp u.2 }

theorem frAlg_eq (z : E2) : frAlg z = fr z := by
  change iterateFrobenius E2 2 32 z = _
  rw [iterateFrobenius_def,fr_pow]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem fr_inj : Function.Injective fr := by
  intro a b h
  exact frAlg.injective (by change frAlg a = frAlg b; rw [frAlg_eq,frAlg_eq,h])

theorem orb_eval (z : E2) (p : B32[X]) (n : ℕ) :
    aeval (orb z n) p = orb (aeval z p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orb, Function.iterate_succ_apply', ← frAlg_eq, aeval_algHom_apply]
    rw [orb] at ih
    rw [ih, frAlg_eq]
    exact (Function.iterate_succ_apply' fr n _).symm

theorem orb_inj {z : E2} (hz : IsGenerator B32 z) :
    Set.InjOn (orb z) (↑(range 4) : Set ℕ) := by
  have h2 : fr (fr z) ≠ z := by
    rw [fr_pow, fr_pow, ← pow_two_pow_add]
    exact fun e => ((isGen_B32_iff z).mp hz) (pow64_iff.mp e)
  have h1 : fr z ≠ z := fun e => h2 (by rw [e,e])
  have h4 : fr (fr (fr (fr z))) = z := by
    simp only [fr_pow, ← pow_two_pow_add]
    change z ^ (2 ^ 128) = z
    rw [← card_E2]; exact FiniteField.pow_card z
  have h3 : fr (fr (fr z)) ≠ z := by
    intro h
    exact h1 ((congrArg fr h).symm.trans h4)
  have hlt (i j : ℕ) (hij : i < j) (hj : j < 4) (he : orb z i = orb z j) : False := by
    have h : fr^[j-i] z = z := by
      have hj' : j = i + (j-i) := by omega
      unfold orb at he
      rw [hj', Function.iterate_add_apply] at he
      exact (fr_inj.iterate i) he.symm
    rcases (show j-i = 1 ∨ j-i = 2 ∨ j-i = 3 by omega) with e|e|e <;>
      simp only [e, Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (hlt _ _ h (mem_range.mp hj) he).elim
  · exact h
  · exact (hlt _ _ h (mem_range.mp hi) he.symm).elim

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem min_orb {z : E2} (hz : IsGenerator B32 z) :
    (minpoly B32 z).map (algebraMap B32 E2) = Lagrange.nodal (range 4) (orb z) := by
  have hm := (minpoly.monic (IsIntegral.of_finite B32 z)).map (algebraMap B32 E2)
  have hd : ((minpoly B32 z).map (algebraMap B32 E2)).degree = ((range 4).card : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, natDegree_map, P17a.natDegree_minpoly_of_gen hz, card_range]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq _ (orb_inj hz) hd.le
    (by rw [hd,Lagrange.degree_nodal]) (by rw [hm.leadingCoeff,Lagrange.nodal_monic.leadingCoeff]) ?_
  intro i hi
  rw [eval_map_algebraMap,orb_eval,minpoly.aeval,Lagrange.eval_nodal_at_node hi]
  exact Function.iterate_fixed (show fr 0 = 0 by rw [← frAlg_eq,map_zero]) _

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem rep_orb {z : E2} (hz : IsGenerator B32 z) (y : E2) :
    (PolyMultLevels.rep B32 z y).map (algebraMap B32 E2) =
      Lagrange.interpolate (range 4) (orb z) (orb y) := by
  apply Lagrange.eq_interpolate_of_eval_eq _ (orb_inj hz)
  · rw [card_range, ← finrank_B32]
    exact lt_of_le_of_lt degree_map_le (rep_spec hz y).1
  · intro i _
    rw [eval_map_algebraMap,orb_eval,(rep_spec hz y).2]


def sqs (z : FE2) (n : ℕ) := (List.range n).foldl (fun t _ => t * t) z
theorem sqs_fr (z : FE2) : (sqs z 32).toE2 = fr z.toE2 := by
  suffices ∀ n, (sqs z n).toE2 = (fun x : E2 => x ^ 2)^[n] z.toE2 from this 32
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sqs at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,toE2_mul',ih,
      Function.iterate_succ_apply',pow_two]

def orbA (z : FE2) (n : ℕ) := (List.range n).foldl
  (fun (p : FE2 × Array FE2) _ => (sqs p.1 32, p.2.push (sqs p.1 32))) (z,#[z])

theorem orbA_spec (z : FE2) (n : ℕ) :
    (orbA z n).1.toE2 = orb z.toE2 n ∧ (orbA z n).2.size = n + 1 ∧
    ∀ j ≤ n, valAt (orbA z n).2 j = orb z.toE2 j := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,fun j hj => ?_⟩
    rw [show j = 0 by omega]
    rfl
  | succ n ih =>
    have e : orbA z (n+1) = (sqs (orbA z n).1 32, (orbA z n).2.push (sqs (orbA z n).1 32)) := by
      simp only [orbA,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [e]
    have h : (sqs (orbA z n).1 32).toE2 = orb z.toE2 (n+1) := by
      rw [sqs_fr,ih.1]
      exact (Function.iterate_succ_apply' fr n _).symm
    refine ⟨h,by simp only [Array.size_push,ih.2.1],fun j hj => ?_⟩
    simp only [valAt,Array.getElem?_push,ih.2.1]
    split_ifs with he
    · subst j; simp only [Option.getD_some]; exact h
    · exact ih.2.2 j (by omega)

theorem orbit_eq (z : FE2) : StepH.orbit z = (orbA z 3).2 := by
  simp only [StepH.orbit,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,orbA,sqs,List.range_eq_range']
  rfl

theorem orbit_size (z : FE2) : (StepH.orbit z).size = 4 := by rw [orbit_eq]; exact (orbA_spec z 3).2.1
theorem orbit_val (z : FE2) {j : ℕ} (hj : j < 4) :
    valAt (StepH.orbit z) j = orb z.toE2 j := by rw [orbit_eq]; exact (orbA_spec z 3).2.2 j (by omega)


def ds (p : Projection) (y : FE2) := p.conj.map fun z => y - z
def weights (p : Projection) (y : FE2) :=
  (Array.range 4).map fun i =>
    (Array.range 4).foldl (fun t j => if i == j then t else t * (ds p y)[j]?.getD 0) (p.invDen[i]?.getD 0)
def row (p : Projection) (v : Array FE2) (i : ℕ) :=
  let y := v[10]?.getD 0
  StepH.dot (thetaConj[i]?.getD #[]) (weights p y) +
    (ds p y).foldl (· * ·) 1 * StepH.dot (p.mask[i]?.getD #[]) (StepH.expand v 5)
def prj (z : FE2) (m : Fin 19 → FE2) := projection (z :: List.ofFn m)

theorem ds_eq (z : FE2) (m : Fin 19 → FE2) (y : FE2) :
    ds (prj z m) y = (StepH.orbit z).map fun u => y - u := rfl

theorem ds_val (z : FE2) (m : Fin 19 → FE2) (y : FE2) {i : ℕ} (hi : i < 4) :
    valAt (ds (prj z m) y) i = y.toE2 - orb z.toE2 i := by
  have h : i < (StepH.orbit z).size := by rw [orbit_size];exact hi
  rw [ds_eq,val_map _ _ _ h,toE2_sub',← orbit_val z hi,valAt,Array.getElem?_eq_getElem h,Option.getD_some]

theorem arr_prod (a : Array FE2) :
    (a.foldl (· * ·) 1).toE2 = ∏ i ∈ range a.size, valAt a i := by
  suffices ∀ l : List FE2, (l.toArray.foldl (· * ·) 1).toE2 =
      ∏ i ∈ range l.toArray.size, valAt l.toArray i by simpa using this a.toList
  intro l
  induction l using List.reverseRecOn with
  | nil => exact toE2_one'.trans (prod_range_zero _).symm
  | append_singleton l x ih =>
    rw [show (l ++ [x]).toArray = l.toArray.push x by apply Array.toList_inj.mp; simp]
    rw [Array.foldl_push,toE2_mul',ih,Array.size_push,prod_range_succ]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      rw [valAt,valAt,Array.getElem?_push,ite_eq_right (ne_of_lt (mem_range.mp hi))]
    · simp [valAt]

theorem ds_prod (z : FE2) (m : Fin 19 → FE2) (y : FE2) (hz : IsGenerator B32 z.toE2) :
    ((ds (prj z m) y).foldl (· * ·) 1).toE2 = aeval y.toE2 (minpoly B32 z.toE2) := by
  have h : (ds (prj z m) y).size = 4 := by rw [ds_eq,Array.size_map,orbit_size]
  rw [arr_prod,h,← eval_map_algebraMap,min_orb hz,Lagrange.nodal,eval_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [ds_val _ _ _ (mem_range.mp hi),eval_sub,eval_X,eval_C]

theorem den_val (z : FE2) (m : Fin 19 → FE2) {i : ℕ} (hi : i < 4) :
    valAt (prj z m).invDen i =
    (∏ j ∈ (range 4).erase i, (orb z.toE2 i - orb z.toE2 j))⁻¹ := by
  let c := StepH.orbit z
  let diff (k j : ℕ) := c[k]?.getD 0 - c[j]?.getD 0
  change valAt ((Array.range 4).map fun k =>
    ((Array.range 4).foldl (fun p j => if k == j then p else p * diff k j) (1:FE2))⁻¹) i = _
  rw [val_range _ _ _ hi,FE2.toE2_inv,skipFE (diff i),toE2_one',one_mul]
  apply congrArg Inv.inv
  refine prod_congr rfl fun j hj => ?_
  unfold diff; rw [toE2_sub']
  exact congrArg₂ (· - ·) (orbit_val z hi) (orbit_val z (mem_range.mp (mem_of_mem_erase hj)))

theorem weight_val (z : FE2) (m : Fin 19 → FE2) (y : FE2) {i : ℕ} (hi : i < 4) :
    valAt (weights (prj z m) y) i =
      (Lagrange.basis (range 4) (orb z.toE2) i).eval y.toE2 := by
  rw [weights,val_range _ _ _ hi,skipFE (fun j => (ds (prj z m) y)[j]?.getD 0),
    Lagrange.basis,eval_prod]
  change valAt (prj z m).invDen i * (∏ j ∈ (range 4).erase i, valAt (ds (prj z m) y) j) = _
  rw [den_val _ _ hi,← prod_inv_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rw [ds_val _ _ _ (mem_range.mp (mem_of_mem_erase hj)),Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C]


theorem rep_dot (z : FE2) (m : Fin 19 → FE2) (y : FE2) (i : Fin 4)
    (hz : IsGenerator B32 z.toE2) :
    (StepH.dot (thetaConj[i.val]?.getD #[]) (weights (prj z m) y)).toE2 =
    aeval y.toE2 (PolyMultLevels.rep B32 z.toE2 (BLD.bFmt i)) := by
  have h : thetaConj[i.val]?.getD #[] = StepH.orbit (StepH.theta i) := by simp [thetaConj]
  rw [h,dot_eq _ _ (n := 4) (by simp [orbit_size,weights]),← eval_map_algebraMap,rep_orb hz,
    Lagrange.interpolate_apply,eval_finsetSum,sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [orbit_val _ j.isLt,theta_ok,weight_val _ _ _ j.isLt,eval_mul,eval_C]

theorem mask_dot (z : FE2) (m : Fin 19 → FE2) (x : FE2) (i : Fin 4) :
    (StepH.dot ((prj z m).mask[i.val]?.getD #[]) (StepH.expand (StepH.basis base17 x) 5)).toE2 =
    aeval x.toE2 (∑ j : Fin 19, C (BLD.bFmt.coord 0 ((m j).toE2 * BLD.bFmt i)) * CNPD.novelB5 j) := by
  have h : (prj z m).mask[i.val]?.getD #[] =
      (List.ofFn m).toArray.map fun u => tauF (u * StepH.theta i) := by
    simp [prj,StepH.projection]
  have hs (v : Array FE2) : (StepH.expand v 5).size = 32 := by
    rw [expand_eq];exact (expA_spec v 5).1
  rw [h,dot_eq _ _ (n := 19) (by simp [hs]),map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [val_map _ _ _ (by simp),small_eval,toE2_tauF,toE2_mul',theta_ok,map_mul (aeval x.toE2),aeval_C]
  simp only [List.getElem_toArray,List.getElem_ofFn,Fin.eta,coe_B32]

theorem ae_ae (x : E2) (f g : B32[X]) :
    aeval x (aeval f g) = aeval (aeval x f) g := by
  rw [aeval_eq_comp,aeval_comp,Algebra.algebraMap_self,Polynomial.map_id]

theorem row_eq (z : FE2) (m : Fin 19 → FE2) (x : FE2) (i : Fin 4) (hz : IsGenerator B32 z.toE2) :
    (row (prj z m) (StepH.basis base17 x) i).toE2 = aeval x.toE2 (rawψ z.toE2 (fun j => (m j).toE2) i) := by
  have h : ((StepH.basis base17 x)[10]?.getD 0).toE2 = aeval x.toE2 (CNPD.WhB 10) :=
    (basis_eq x (by decide : 10 < 17)).trans (wh_eval _ (by decide : 10 < 32)).symm
  simp only [row,toE2_add',toE2_mul',rep_dot _ _ _ _ hz,ds_prod _ _ _ hz,mask_dot,h,
    rawψ,map_add,map_mul,ae_ae]

theorem atPoint_raw (z : FE2) (m : Fin 19 → FE2) (x : FE2) (a : Array FE2)
    (ha : a.size = 4) (hz : IsGenerator B32 z.toE2) :
    ((prj z m).atPoint (StepH.basis base17 x) a).toE2 =
    ∑ i : Fin 4, aeval x.toE2 (rawψ z.toE2 (fun j => (m j).toE2) i) * valAt a i := by
  change (StepH.dot ((Array.range 4).map (row (prj z m) (StepH.basis base17 x))) a).toE2 = _
  rw [dot_eq _ _ (n := 4) (by simp [ha])]
  refine sum_congr rfl fun i _ => ?_
  rw [val_range _ _ _ i.isLt,row_eq _ _ _ _ hz]

theorem atPoint_ok : AtPointStatement := by
  intro σ hσ z hz m x a
  simp only [scale_eq σ hσ hz]
  rw [show projection _ = prj z m from rfl,atPoint_raw _ _ _ _ (by simp) hz]
  simp only [val_ofFn]


namespace Mirror
open RecursionFast Lvm.X Lvm.Nb Lvm6.Subfield32
def thetaE2 : ℕ → E2
  | 0 => ⟨1, 0⟩
  | 1 => ⟨wK 2, 0⟩
  | 2 => ⟨0, 1⟩
  | _ => ⟨0, wK 2⟩
def tauE2 (e : E2) : K := point (decode e.re.toBitVec.toNat % 2 ^ 32)
def frobE2 (u : E2) : E2 := (fun x : E2 => x ^ 2)^[32] u
def frobOrb (ζ : E2) (k : ℕ) : E2 := frobE2^[k] ζ
def lagDenom (ζ : E2) (k : ℕ) : E2 :=
  (∏ j ∈ Finset.range 4, if j = k then (1 : E2) else frobOrb ζ k + frobOrb ζ j)⁻¹
def lagWeight (ζ : E2) (a k : ℕ) : E2 :=
  frobE2^[k] (thetaE2 a) * lagDenom ζ k
def maskCoeff (Z : ℕ → E2) (a l : ℕ) : K := tauE2 (Z l * thetaE2 a)
def psiPointFormula (ζ : E2) (a : ℕ) (s maskVal : K) : K :=
  let t k := frobOrb ζ k + ⟨s, 0⟩
  let m := (t 0 * t 1) * (t 2 * t 3)
  let r := lagWeight ζ a 0 * (t 1 * (t 2 * t 3)) + lagWeight ζ a 1 * (t 0 * (t 2 * t 3)) +
    lagWeight ζ a 2 * ((t 0 * t 1) * t 3) + lagWeight ζ a 3 * ((t 0 * t 1) * t 2)
  r.re + m.re * maskVal
end Mirror

open Lvm.Nb
open Lvm6.Subfield32 (point)
def toK : B32 →+* K where
  toFun u := (u : E2).re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    change ((a:E2) * (b:E2)).re = _
    rw [QuadraticAlgebra.re_mul, im_of_mem_B32 a.2]
    simp

theorem toK_emb (a : B32) : algebraMap K E2 (toK a) = algebraMap B32 E2 a :=
  (BLD.mem_B32_re a.2).1.symm

theorem theta_mirror (i : Fin 4) : Mirror.thetaE2 i = BLD.bFmt i := by
  rw [← theta_ok]
  fin_cases i <;> rfl


def factorAt (z : E2) (s : K) (k : ℕ) := Mirror.frobOrb z k + (algebraMap K E2 s)
theorem sub_factor (z : E2) (s : K) (k : ℕ) :
    algebraMap K E2 s - orb z k = factorAt z s k := by
  rw [sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  rfl

theorem fd_min (z : E2) (hz : IsGenerator B32 z) (s : K) :
    aeval (algebraMap K E2 s) (minpoly B32 z) =
      (factorAt z s 0 * factorAt z s 1) * (factorAt z s 2 * factorAt z s 3) := by
  rw [← eval_map_algebraMap,min_orb hz,Lagrange.nodal,eval_prod]
  simp only [eval_sub,eval_X,eval_C,sub_factor,prod_range_succ,prod_range_zero,one_mul,mul_assoc]

theorem den_mirror (z : E2) (k : ℕ) : Mirror.lagDenom z k =
    (∏ j ∈ (range 4).erase k, (orb z k - orb z j))⁻¹ := by
  rw [Mirror.lagDenom,← Finset.filter_ne',Finset.prod_filter]
  simp only [ne_eq,ite_not,sub_eq_add_neg,CharTwo.neg_eq]
  rfl

theorem fd_term (z : E2) (s : K) (a : Fin 4) (k : ℕ) :
    eval (algebraMap K E2 s)
      (C (orb (BLD.bFmt a) k) * Lagrange.basis (range 4) (orb z) k) =
      Mirror.lagWeight z a k * ∏ j ∈ (range 4).erase k, factorAt z s j := by
  rw [eval_mul,eval_C,Lagrange.basis,eval_prod,Mirror.lagWeight,theta_mirror,den_mirror,
    mul_assoc,← prod_inv_distrib,← prod_mul_distrib]
  apply congrArg (orb (BLD.bFmt a) k * ·)
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,sub_factor]

theorem sum4 (w t : ℕ → E2) :
    (∑ k ∈ range 4, w k * ∏ j ∈ (range 4).erase k, t j) =
    w 0 * (t 1 * (t 2 * t 3)) + w 1 * (t 0 * (t 2 * t 3)) +
    w 2 * ((t 0 * t 1) * t 3) + w 3 * ((t 0 * t 1) * t 2) := by
  simp only [← Finset.filter_ne',Finset.prod_filter]
  simp [sum_range_succ,prod_range_succ,mul_assoc]

theorem fd_rep (z : E2) (hz : IsGenerator B32 z) (s : K) (a : Fin 4) :
    aeval (algebraMap K E2 s) (PolyMultLevels.rep B32 z (BLD.bFmt a)) =
    let t := factorAt z s
    let w := Mirror.lagWeight z a
    w 0 * (t 1 * (t 2 * t 3)) + w 1 * (t 0 * (t 2 * t 3)) +
    w 2 * ((t 0 * t 1) * t 3) + w 3 * ((t 0 * t 1) * t 2) := by
  rw [← eval_map_algebraMap,rep_orb hz,Lagrange.interpolate_apply,eval_finsetSum]
  simp only [fd_term,sum4]


theorem eval_toK (p : B32[X]) (x : K) :
    algebraMap K E2 ((p.map toK).eval x) = aeval (algebraMap K E2 x) p := by
  have e : (algebraMap K E2).comp toK = algebraMap B32 E2 := RingHom.ext toK_emb
  rw [eval_map,hom_eval₂,e,aeval_def]

theorem eval_toK_re (p : B32[X]) (x : K) :
    (p.map toK).eval x = (aeval (algebraMap K E2 x) p).re := by
  rw [← eval_toK];rfl

theorem wh10K (x : K) :
    aeval (algebraMap K E2 x) (CNPD.WhB 10) =
      algebraMap K E2 ((novelX point 1024).eval x) := by
  have e : novelX point 1024 = normVanishing 10 := by
    have h := novelX_two_pow_add point (by decide : 0 < 2^10)
    have he : novelX point 0 = 1 := by simp [novelX,bitProd,bitSel]
    rw [he,one_mul,Lvm6.Subfield32.X.normW_ptK] at h
    exact h
  rw [e,wh_eval _ (by decide),basisE,vE,aeval_def,eval₂_at_apply,Lvm6.Subfield32.Whir.eval_vanishing,
    Lvm6.Subfield32.Whir.eval_normVanishing,Lvm6.Subfield32.Whir.normVanishingAt,map_mul,map_inv₀]
  rfl

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem novelK (x : K) (i : Fin 19) :
    ((CNPD.novelB5 i).map toK).eval x = (novelX point i).eval x := by
  apply (algebraMap K E2).injective
  rw [eval_toK,← eval_map_algebraMap,Wide17.map_novelB5 (by omega : i.val < 32),
    Lvm6.Subfield32.Deployed.novelF,Lvm6.Subfield32.X.novelX_ptK (by omega : i.val < 2^64),
    eval_map,eval₂_at_apply]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem maskK (Z : ℕ → E2) (a : Fin 4) (l : ℕ) :
    toK (BLD.bFmt.coord 0 (Z l * BLD.bFmt a)) = Mirror.maskCoeff Z a l := by
  apply (algebraMap K E2).injective
  rw [toK_emb,← coe_B32,BLD.tau_fmt,Mirror.maskCoeff,theta_mirror]
  rfl

theorem fd_mask (Z : ℕ → E2) (a : Fin 4) (j : ℕ) :
    ((∑ l : Fin 19, C (BLD.bFmt.coord 0 (Z l * BLD.bFmt a)) * CNPD.novelB5 l).map toK).eval (point j) =
      encN point (fun l : Fin 19 => Mirror.maskCoeff Z a l) j := by
  rw [Polynomial.map_sum,eval_finsetSum,encN]
  refine sum_congr rfl fun l _ => ?_
  rw [Polynomial.map_mul,map_C,eval_mul,eval_C,maskK,novelK,Algebra.algebraMap_self,RingHom.id_apply]

def FDStatement : Prop :=
  ∀ σ : Sp, σ.sg = CNPD.vanB 10 → ∀ z : E2, IsGenerator B32 z →
    ∀ (Z : ℕ → E2) (a : Fin 4),
    let P := (ψ σ (scale z) (fun l => Z l) a).map toK
    P.degree < 8192 ∧ ∀ j < 8192, P.eval (point j) =
      Mirror.psiPointFormula z a ((novelX point 1024).eval (point j))
        (encN point (fun l : Fin 19 => Mirror.maskCoeff Z a l) j)

theorem fd_ok : FDStatement := by
  intro σ hσ z hz Z a
  dsimp only
  rw [scale_eq σ hσ hz]
  refine ⟨lt_of_le_of_lt degree_map_le (raw_degree hz _ _),fun j _ => ?_⟩
  rw [rawψ,Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,fd_mask,
    eval_toK_re,eval_toK_re,ae_ae,ae_ae,wh10K,fd_min _ hz,fd_rep _ hz]
  rfl


def gamma (qv : List FE2) := (qv.getD 5 0).toE2
def site (chi qv : List FE2) (j : ℕ) :=
  if j < 8 then chi.getD j 0 else ptF (posNF 25 5 qv (j-8))
def qpt (qv : List FE2) (s : Fin 24) : D :=
  domBEquiv 25 (by decide) ⟨posNF 25 5 qv s, Nat.mod_lt _ (by decide)⟩

def columnAcc (g : FE2) (X : ℕ → Array FE2) (n : ℕ) : FE2 × Array (FE2 × Array FE2) :=
  (List.range n).foldl (fun b j => (b.1 * g, b.2.push (b.1, X j))) (g * g, #[])

theorem columnAcc_spec (g : FE2) (X : ℕ → Array FE2) (n : ℕ) :
    (columnAcc g X n).1.toE2 = g.toE2 ^ (2+n) ∧ (columnAcc g X n).2.size = n ∧
    ∀ j < n, let c := (columnAcc g X n).2[j]?.getD (0,#[])
             c.1.toE2 = g.toE2 ^ (2+j) ∧ c.2 = X j := by
  induction n with
  | zero =>
    refine ⟨?_,rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    change (g*g).toE2 = _
    rw [toE2_mul',Nat.add_zero,pow_two]
  | succ n ih =>
    have e : columnAcc g X (n+1) =
        ((columnAcc g X n).1 * g,(columnAcc g X n).2.push ((columnAcc g X n).1,X n)) := by
      simp only [columnAcc,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [e]
    refine ⟨?_,by rw [Array.size_push,ih.2.1],fun j hj => ?_⟩
    · rw [toE2_mul',ih.1,← Nat.add_assoc,pow_succ]
    · simp only [Array.getElem?_push,ih.2.1]
      split_ifs with h
      · subst j; simp only [Option.getD_some,ih.1,and_self]
      · exact ih.2.2 j (by omega)

theorem columns_spec (chi qv : List FE2) :
    (columns chi qv).2.toE2 = gamma qv ^ 34 ∧ (columns chi qv).1.size = 32 ∧
    ∀ j < 32, let c := (columns chi qv).1[j]?.getD (0,#[])
              c.1.toE2 = gamma qv ^ (2+j) ∧ c.2 = StepH.basis base17 (site chi qv j) := by
  have e : columns chi qv =
      (columnAcc (qv.getD 5 0) (fun j => StepH.basis base17 (site chi qv j)) 32).swap := by
    simp only [columns,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
      pure_bind,columnAcc,List.range_eq_range',site]
    rfl
  rw [e]
  simp only [Prod.fst_swap,Prod.snd_swap,gamma]
  exact columnAcc_spec (qv.getD 5 0) (fun j => StepH.basis base17 (site chi qv j)) 32

def dataAt (pins vals : List FE2) (j : ℕ) :=
  if j < 8 then (Array.range 4).map fun i => pins.getD (8*i+j) 0 else coords (vals.getD (j-8) 0)
def hAt (h : List FE2) (z : FE2) :=
  (StepH.dot h.toArray (StepH.expand (StepH.basis base7 z) 6)).toE2
def colVal (cols : Array (FE2 × Array FE2)) (pins zs vals : List FE2) (j : ℕ) :=
  let c := cols[j]?.getD (0,#[])
  c.1 * (StepH.projection zs).atPoint c.2 (dataAt pins vals j)

theorem target_loop (chi pins h zs qv vals : List FE2) :
    (nextTarget (columns chi qv) pins h zs vals).toE2 =
      (∑ j ∈ range 32, gamma qv ^ (2+j) * ((StepH.projection zs).atPoint
        (StepH.basis base17 (site chi qv j)) (dataAt pins vals j)).toE2) +
      gamma qv ^ 34 * hAt h (zs.getD 0 0) := by
  have e (cs : Array (FE2 × Array FE2) × FE2) : nextTarget cs pins h zs vals =
      (List.range cs.1.size).foldl (fun t j => t + colVal cs.1 pins zs vals j) 0 +
      cs.2 * StepH.dot h.toArray (StepH.expand (StepH.basis base7 (zs.getD 0 0)) 6) := by
    simp only [nextTarget,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
      pure_bind,List.range_eq_range',Std.Legacy.Range.size,tsub_zero,add_tsub_cancel_right,Nat.div_one,
      colVal,dataAt]
    rfl
  have hc := columns_spec chi qv
  rw [e,toE2_add',toE2_mul',hc.1,hc.2.1,sumFE]
  apply congrArg (· + gamma qv ^ 34 * hAt h (zs.getD 0 0))
  refine sum_congr rfl fun j hj => ?_
  have hh := hc.2.2 j (mem_range.mp hj)
  simp only [colVal,toE2_mul',hh.1,hh.2]


theorem zshape {l : List Ev} {zs : List E2}
    (h : (chalE2T.grpT (2 ^ 54) 19).after l = some (.ret zs)) :
    ∃ (z : FE2) (m : Fin 19 → FE2), wordsF zs = z :: List.ofFn m := by
  rw [(BLD.grpT_run _ _ h).2.2,wordsF,List.ofFn_succ,List.map_cons,List.map_ofFn]
  exact ⟨_,_,rfl⟩

theorem ze_gen (z : FE2) (h : z.im ≠ 0) : IsGenerator B32 z.toE2 :=
  (isGen_B32_iff _).mpr ((toE2_im_ne_zero z).mpr h)


def outerCalc (cl : StackClaim6) (rs : List Lvm6.V.RndF) (r h : List FE2) :=
  (sumR (fun i => FE2.ofE2 (cl.1 ((r ++ cubePtF 6 i ++ alphasF 6 rs).map FE2.toE2)) *
    h.getD i 0) 64).toE2

theorem outer_guard (cl : StackClaim6) (rs : List Lvm6.V.RndF) (t : FE2) (r h : List FE2)
    (he : checkSC (fun x => FE2.ofE2 (cl.1 (x.map FE2.toE2))) rs (t,r) h = true) :
    t.toE2 = outerCalc cl rs r h := congrArg FE2.toE2 (of_decide_eq_true he)

def BoundTrace : Prop :=
  ∀ (cl : StackClaim6) (l : List Ev), (whirStepH cl).after l = some (.ret true) →
  ∃ (rs : List Lvm6.V.RndF) (hi chi pins h r zs sv v qv : List FE2) (rows : List (List K))
    (σ : E2) (pre rest : List Ev),
    (∃ (t : FE2), t.toE2 = outerCalc cl rs r h ∧
      ∃ seg : List Ev, (CNPD.roundsD 10 (dSt (foldsCF 6 rs (FE2.ofE2 cl.2), []))).after seg =
        some (.ret (t.toE2,r.map FE2.toE2))) ∧
    (∃ (z : FE2) (m : Fin 19 → FE2), zs = z :: List.ofFn m) ∧
    l = pre ++ rest ∧ validPins chi = true ∧
    (zs.getD 0 0).im ≠ 0 ∧ smpOKF sv = true ∧
    σ = (nextTarget (columns chi qv) pins h zs (valuesP rs hi qv rows)).toE2 ∧
    (finPQP chalE2T (TermP1.V2 BLD.bFmt) (wt (nextTerms (columns chi qv) r zs)) σ
      (gv (sv.map FE2.toE2)) (v.map FE2.toE2)).after rest = some (.ret true)

private theorem req_ret {c : Prop} [Decidable c] {l : List Ev} {u : Unit}
    (h : (VerifierProgram.require c).after l = some (.ret u)) : c := by
  by_contra hn
  rw [VerifierProgram.require, ite_eq_right hn] at h
  cases l with
  | nil => simp [VerifierProgram.after] at h
  | cons e es => cases e <;> simp [VerifierProgram.after] at h

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
theorem boundTrace : BoundTrace := by
  intro cl l r
  unfold whirStepH at r
  obtain ⟨rs, l0, rest0, eq0, _, r⟩ := after_bind_ret r
  obtain ⟨hi, l1, rest1, eq1, _, r⟩ := after_bind_ret r
  obtain ⟨chi, l2, rest2, eq2, _, r⟩ := after_bind_ret r
  obtain ⟨_, l3, rest3, eq3, hc, r⟩ := after_bind_ret r
  obtain ⟨pins, l4, rest4, eq4, _, r⟩ := after_bind_ret r
  unfold scP at r
  obtain ⟨st, l5, rest5, eq5, h5, r⟩ := after_bind_ret r
  obtain ⟨h, l6, rest6, eq6, _, r⟩ := after_bind_ret r
  obtain ⟨_, l7, rest7, eq7, h7, r⟩ := after_bind_ret r
  obtain ⟨zs, l8, rest8, eq8, h8, r⟩ := after_bind_ret r
  obtain ⟨_, l9, rest9, eq9, hz, r⟩ := after_bind_ret r
  unfold sampleP at r
  obtain ⟨_, l10, rest10, eq10, _, r⟩ := after_bind_ret r
  obtain ⟨_, l11, rest11, eq11, _, r⟩ := after_bind_ret r
  obtain ⟨sv, l12, rest12, eq12, _, r⟩ := after_bind_ret r
  obtain ⟨_, l13, rest13, eq13, hv, r⟩ := after_bind_ret r
  obtain ⟨v, l14, rest14, eq14, _, r⟩ := after_bind_ret r
  obtain ⟨_, l15, rest15, eq15, _, r⟩ := after_bind_ret r
  obtain ⟨qv, l16, rest16, eq16, _, r⟩ := after_bind_ret r
  unfold afterP at r
  obtain ⟨rows, l17, rest17, eq17, _, r⟩ := after_bind_ret r
  unfold finishP at r
  obtain ⟨σ, l18, rest18, eq18, _, r⟩ := after_bind_ret r
  obtain ⟨_, l19, rest19, eq19, hs, r⟩ := after_bind_ret r
  have hhc := req_ret hc
  have hhz := req_ret hz
  have hhv := req_ret hv
  have hhs := req_ret hs
  refine ⟨rs.map StepH.rnd, wordsF hi, wordsF chi, wordsF pins, wordsF h, wordsF st.2, wordsF zs,
    wordsF sv, wordsF v, wordsF qv, rows, σ, l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++ l16 ++ l17 ++ l18 ++ l19, rest19, ⟨FE2.ofE2 st.1,outer_guard _ _ _ _ _ (req_ret h7),l5,?_⟩, zshape h8, ?_, hhc, hhz, hhv, ?_, ?_⟩
  · simpa [wordsF,Function.comp_def] using h5
  rw [eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10, eq11, eq12, eq13, eq14, eq15, eq16, eq17, eq18, eq19]
  simp only [List.append_assoc]
  · exact hhs
  · exact r


theorem trace_ok : TraceStatement := by
  intro cl l h
  obtain ⟨rs,hi,chi,pins,h,r,zs,sv,v,qv,rows,σ,pre,rest,_,_,out⟩ := boundTrace cl l h
  exact ⟨rs,hi,chi,pins,h,r,zs,sv,v,qv,rows,σ,pre,rest,out⟩


def pinAt (pins : List FE2) (a : Fin 4) (j : Fin 8) := (pins.getD (8*a.val+j.val) 0).toE2
def openRow (P : Fin 4 → B32[X]) (x : D) (v : E2) :=
  algebraMap B32 E2 (∑ a, ev (P a) x * BLD.bFmt.repr v a)
def publicTarget (P : Fin 4 → B32[X]) (χ : Fin 8 → E2) (π : Fin 4 → Fin 8 → E2)
    (pts : Fin 24 → D) (vs : Fin 24 → E2) (g H : E2) :=
  (∑ j : Fin 8, g ^ (2 + j.val) * ∑ a, aeval (χ j) (P a) * π a j) +
  (∑ s : Fin 24, g ^ (2 + 8 + s.val) * openRow P (pts s) (vs s)) + g ^ 34 * H

theorem qpt_eq (qv : List FE2) (s : Fin 24) :
    (ptF (posNF 25 5 qv s)).toE2 = algebraMap B32 E2 (qpt qv s) := by
  rw [toE2_ptF]; rfl

theorem openRow_eq (P : Fin 4 → B32[X]) (x : D) (v : FE2) :
    openRow P x v.toE2 =
    ∑ a : Fin 4, aeval (algebraMap B32 E2 (x:B32)) (P a) * valAt (coords v) a := by
  rw [openRow,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul,coords,val_ofFn,toE2_coordF,coe_B32,aeval_def,eval₂_at_apply,ev,
    Algebra.algebraMap_self,RingHom.id_apply]
  rfl

theorem target_eq (z : FE2) (m : Fin 19 → FE2) (hz : IsGenerator B32 z.toE2)
    (chi pins h qv vals : List FE2) :
    (nextTarget (columns chi qv) pins h (z :: List.ofFn m) vals).toE2 =
    publicTarget (rawψ z.toE2 (fun j => (m j).toE2)) (fun j => (chi.getD j 0).toE2)
      (pinAt pins) (qpt qv) (fun s => (vals.getD s 0).toE2) (gamma qv) (hAt h z) := by
  rw [target_loop,List.getD_cons_zero,publicTarget,show 32 = 8 + 24 from rfl,sum_range_add,
    sum_range,sum_range]
  apply congrArg (· + gamma qv ^ 34 * hAt h z)
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    rw [site,ite_eq_left j.isLt,dataAt,ite_eq_left j.isLt]
    change _ * ((prj z m).atPoint _ _).toE2 = _
    rw [atPoint_raw _ _ _ _ (by simp) hz]
    apply congrArg (gamma qv ^ (2+j.val) * ·)
    refine sum_congr rfl fun a _ => ?_
    rw [val_range _ _ _ a.isLt,pinAt]
  · refine sum_congr rfl fun s _ => ?_
    have h8 : ¬8 + s.val < 8 := by omega
    rw [site,ite_eq_right h8,dataAt,ite_eq_right h8,Nat.add_sub_cancel_left,← Nat.add_assoc]
    change _ * ((prj z m).atPoint _ _).toE2 = _
    rw [atPoint_raw _ _ _ _ (by simp [coords]) hz,qpt_eq,openRow_eq]


theorem rts_len (n : ℕ) : (rts n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rts_succ,List.length_append,ih];rfl

theorem rts_take (k n : ℕ) (h : k ≤ n) : (rts n).take k = rts k := by
  induction n, h using Nat.le_induction with
  | base => exact List.take_of_length_le (by rw [rts_len])
  | succ n h ih =>
    rw [rts_succ,List.take_append_of_le_length (by rw [rts_len];exact h),ih]

theorem rts_get (k n : ℕ) (h : k < n) :
    (rts n).getD k 0 = vanish (rts k) (ptF (2^k)) := by
  have ht := rts_take (k+1) n h
  rw [rts_succ] at ht
  have e := congrArg (fun l => l[k]?) ht
  simp only [List.getElem?_take,show k < k+1 by omega,ite_true,List.getElem?_append,
    rts_len,lt_self_iff_false,ite_false,Nat.sub_self,List.getElem?_cons_zero] at e
  rw [List.getD_eq_getElem?_getD,e,Option.getD_some]

def r7 (n : ℕ) := roots ((List.range n).map fun i =>
  vanish (roots17.take 10) (ptF (2^(10+i))) * (roots17.getD 10 0)⁻¹)
def y7 (n : ℕ) := vanish (roots17.take 10) (ptF (2^(10+n))) * (roots17.getD 10 0)⁻¹
theorem r7_succ (n : ℕ) : r7 (n+1) = r7 n ++ [vanish (r7 n) (y7 n)] := by
  simp only [r7,y7,StepH.roots,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem y7_eq (n : ℕ) : (y7 n).toE2 = basisE (ptE (2^(10+n))) 10 := by
  rw [y7,show roots17 = rts 17 from rfl,rts_take _ _ (by decide),rts_get _ _ (by decide),
    toE2_mul',FE2.toE2_inv,vanish_eq,vanish_eq,toE2_ptF,toE2_ptF,vE_ptE]
  rfl

theorem cb_emb (n : ℕ) (h : n < 32) : algebraMap B32 E2 (CNPD.cB n) = cE n :=
  coe_vanB_eval n h.le _ (basisVec n) (CNPD.ptB_coe (Nat.pow_lt_pow_right (by decide) h))

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem cE_ne (n : ℕ) (h : n < 32) : cE n ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K E2).injective).mpr (
    (Lvm6.Subfield32.Whir.vanishingAt_basisVec_ne_zero (by omega)))

def hiV : ℕ → B32[X]
  | 0 => X
  | n+1 => hiV n * (hiV n + C (CNPD.cB (10+n)))
def hiW (n : ℕ) := C (CNPD.cB (10+n))⁻¹ * hiV n

theorem hiV_comp (n : ℕ) (hn : n ≤ 7) (x : E2) :
    aeval (vE x 10) (hiV n) = vE x (10+n) := by
  induction n with
  | zero => rw [hiV,aeval_X,Nat.add_zero]
  | succ n ih =>
    rw [hiV,map_mul,map_add,aeval_C,cb_emb _ (by omega),ih (by omega),Nat.add_succ,vE_step]

def divisor (n : ℕ) := (cE 10) ^ (2^n)
theorem divisor_ne (n : ℕ) : divisor n ≠ 0 := pow_ne_zero _ (cE_ne _ (by decide))

theorem hiV_eval (n : ℕ) (hn : n ≤ 7) (x : FE2) :
    aeval (scale x.toE2) (hiV n) = divisor n * (vanish (r7 n) x).toE2 := by
  induction n generalizing x with
  | zero =>
    rw [hiV,aeval_X,scale_def,d,cb_emb _ (by decide),divisor,pow_zero,pow_one]; rfl
  | succ n ih =>
    have he : scale (y7 n).toE2 = vE (ptE (2^(10+n))) 10 := by
      rw [y7_eq,scale_def,d,cb_emb _ (by decide),basisE,mul_comm (vE _ _),
        mul_inv_cancel_left₀ (cE_ne _ (by decide))]
    have hv := ih (by omega) (y7 n)
    rw [he,hiV_comp _ (by omega),vE_ptE] at hv
    have hd : divisor (n+1) = divisor n * divisor n := by
      rw [divisor,divisor,pow_succ 2 n,pow_mul,pow_two]
    rw [hiV,map_mul,map_add,aeval_C,cb_emb _ (by omega),ih (by omega),hv,hd,r7_succ]
    unfold vanish
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,toE2_mul',toE2_add']
    rw [← mul_add, mul_mul_mul_comm]

theorem hiW_step (n : ℕ) (hn : n < 7) (x : FE2) :
    aeval (scale x.toE2) (hiW n) =
      (vanish (r7 n) x * (vanish (r7 n) (y7 n))⁻¹).toE2 := by
  have he : scale (y7 n).toE2 = vE (ptE (2^(10+n))) 10 := by
    rw [y7_eq,scale_def,d,cb_emb _ (by decide),basisE,mul_comm (vE _ _),
      mul_inv_cancel_left₀ (cE_ne _ (by decide))]
  have hv := hiV_eval n hn.le (y7 n)
  rw [he,hiV_comp _ hn.le,vE_ptE] at hv
  rw [hiW,map_mul,aeval_C,map_inv₀,cb_emb _ (by omega),hv,hiV_eval n hn.le,toE2_mul',FE2.toE2_inv,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (divisor_ne n),mul_comm]

def acc7 (x : FE2) (n : ℕ) := (StepH.normalize (r7 n)).foldl
  (fun (s : FE2 × Array FE2) p => (s.1 * (s.1 + p.1),s.2.push (s.1 * p.2))) (x,#[])

theorem acc7_spec (x : FE2) (n : ℕ) (hn : n ≤ 7) :
    (acc7 x n).1 = vanish (r7 n) x ∧ (acc7 x n).2.size = n ∧
    ∀ i < n, valAt (acc7 x n).2 i = aeval (scale x.toE2) (hiW i) := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    specialize ih (by omega)
    let t := vanish (r7 n) (y7 n)
    have eq : acc7 x (n+1) = ((acc7 x n).1 * ((acc7 x n).1 + t),
        (acc7 x n).2.push ((acc7 x n).1 * t⁻¹)) := by
      simp only [acc7,r7_succ,StepH.normalize,List.map_append,List.map_cons,List.map_nil,
        List.foldl_append,List.foldl_cons,List.foldl_nil,t]
    rw [eq]
    refine ⟨?_,by simp only [Array.size_push,ih.2.1],fun i hi => ?_⟩
    · simp only [ih.1,r7_succ,vanish,List.foldl_append,List.foldl_cons,List.foldl_nil,t]
    · simp only [valAt,Array.getElem?_push,ih.2.1]
      split_ifs with he
      · subst i
        simp only [Option.getD_some,ih.1,hiW_step n hn,t]
      · exact ih.2.2 i (by omega)

theorem basis7_eq (z : FE2) {i : ℕ} (hi : i < 7) :
    valAt (StepH.basis base7 z) i = aeval (scale z.toE2) (hiW i) :=
  (acc7_spec z 7 le_rfl).2.2 i hi

theorem hiW_comp (x : E2) {i : ℕ} (hi : i < 7) :
    aeval (vE x 10) (hiW i) = basisE x (10+i) := by
  rw [hiW,map_mul,aeval_C,map_inv₀,cb_emb _ (by omega),hiV_comp _ hi.le,mul_comm];rfl


open Lvm6.Subfield32.Whir (bitsToNat)
open Lvm6.Subfield32.Deployed (bl)

def lo (u : Bit17) : Bit10 := fun i => u (Fin.castAdd 7 i)
def lowPoly (u : Bit10) := ∏ i : Fin 10, if u i then CNPD.WhB i else 1
def hiPoly (u : Bit17) := ∏ i : Fin 7, if u (Fin.natAdd 10 i) then hiW i else 1
def stdSplit (σ : Sp) : Prop :=
  σ.sg = CNPD.vanB 10 ∧ ∀ u, (σ.b u : B32[X]) = lowPoly u
def atom (σ : Sp) (u : Bit17) :=
  σ.asm fun v => if v = lo u then hiPoly u else 0
def cellUnit (σ : Sp) (u : Bit17) :=
  if bitsToNat u < 69888 then atom σ u else 0

theorem sg_eval (σ : Sp) (hs : stdSplit σ) (x : E2) :
    aeval x σ.sg = vE x 10 := by
  rw [hs.1,← eval_map_algebraMap,Wide17.map_vanB (by decide : 10 ≤ 32),
    Lvm6.Subfield32.Deployed.vanF,eval_map_algebraMap]; rfl

theorem atom_eval (σ : Sp) (hs : stdSplit σ) (u : Bit17) (x : FE2) :
    aeval x.toE2 (atom σ u) =
    ∏ i : Fin 17, if u i then valAt (StepH.basis base17 x) i else 1 := by
  have e : atom σ u = lowPoly (lo u) * aeval σ.sg (hiPoly u) := by
    simp only [atom,Split.asm,apply_ite (aeval σ.sg),map_zero,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,hs.2]
  rw [e,map_mul,ae_ae,sg_eval _ hs,lowPoly,hiPoly,map_prod,map_prod,
    Fin.prod_univ_add (a := 10) (b := 7)]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun i _ => ?_
    rw [lo,basis_eq _ (Fin.castAdd 7 i).isLt]
    split_ifs
    · exact wh_eval _ (by omega)
    · exact map_one _
  · refine prod_congr rfl fun i _ => ?_
    rw [basis_eq _ (Fin.natAdd 10 i).isLt]
    split_ifs
    · exact hiW_comp _ i.isLt
    · exact map_one _

def linOut (r : List FE2) := fun i : Fin 10 => (r.getD i.val 0).toE2
def phiCorner (r : List FE2) (z : FE2) (u : Bit17) :=
  ∏ i : Fin 17, if i.val < 10 then
    (if u i then (r.getD i.val 0).toE2 else 1 - (r.getD i.val 0).toE2)
    else if u i then valAt (StepH.basis base7 z) (i.val-10) else 1

theorem atom_phi (σ : Sp) (r : List FE2) (z : FE2) (u : Bit17) :
    (∑ v, eqw (linOut r) v * aeval (scale z.toE2) (σ.cmp (atom σ u) v)) = phiCorner r z u := by
  rw [atom,σ.cmp_asm]
  simp only [apply_ite (aeval (scale z.toE2)),map_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [eqw,hiPoly,map_prod,phiCorner,Fin.prod_univ_add (a := 10) (b := 7)]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun i _ => ?_
    rw [ite_eq_left (show (Fin.castAdd 7 i).val < 10 from i.isLt)]
    rfl
  · refine prod_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left,show ¬10+i.val < 10 by omega,ite_false,
      basis7_eq _ i.isLt,apply_ite (aeval (scale z.toE2)),map_one]


section
variable {R : Type} [AddCommGroup R] [Module E2 R]
def φB (σ : Sp) (o : Out R) (G : B32[X]) :=
  ∑ v, eqw o.out.1 v * aeval o.ζ (σ.cmp G v)

theorem φB_add (σ : Sp) (o : Out R) (G H : B32[X]) :
    φB σ o (G+H) = φB σ o G + φB σ o H := by
  have e : σ.cmp (G+H) = fun v => σ.cmp G v + σ.cmp H v := by
    apply σ.asm_inj
    rw [σ.asm_cmp]
    conv => lhs; rw [← σ.asm_cmp G,← σ.asm_cmp H]
    simp only [Split.asm,map_add,mul_add,sum_add_distrib]
  simp only [φB,e,map_add,mul_add,sum_add_distrib]

theorem φB_C (σ : Sp) (o : Out R) (a : B32) (G : B32[X]) :
    φB σ o (C a * G) = algebraMap B32 E2 a * φB σ o G := by
  have e : σ.cmp (C a * G) = fun v => C a * σ.cmp G v := by
    apply σ.asm_inj
    rw [σ.asm_cmp]
    conv => lhs; rw [← σ.asm_cmp G]
    simp only [Split.asm,map_mul,aeval_C,Polynomial.algebraMap_apply,Algebra.algebraMap_self,
      RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun v _ => mul_left_comm _ _ _
  simp only [φB,e,map_mul,aeval_C,mul_sum]
  exact sum_congr rfl fun v _ => mul_left_comm _ _ _

def φ (σ : Sp) (o : Out R) : Dual E2 E2[X] :=
  Polynomial.lsum fun n => LinearMap.mulRight E2 (φB σ o (X ^ n))

theorem φ_map (σ : Sp) (o : Out R) (G : B32[X]) :
    φ σ o (G.map (algebraMap B32 E2)) = φB σ o G := by
  induction G using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add,map_add,ha,hb,φB_add]
  | monomial n a =>
    rw [φ,Polynomial.map_monomial,lsum_apply,sum_monomial_index _ _ (by simp),
      ← C_mul_X_pow_eq_monomial,φB_C]
    rfl


def outerVal (o : Out R) (p : Bit10 → R) :=
  o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)

def nx (σ : Sp) (p : Bit10 → R) (o : Out R) : NextGen σ p E2 o 17 where
  cell u G := cellUnit σ u * G
  cellF u := LinearMap.mulLeft E2 ((cellUnit σ u).map (algebraMap B32 E2))
  cell_map u G := (Polynomial.map_mul _).symm
  Φ := φ σ o
  Φ_map := φ_map σ o
  val := 0
  v := 0
  ra u := if u = (fun _ => false) then (outerVal o p) • LinearMap.id else 0
  rp _ := 1
  ride := by
    simp only [apply_ite (fun f : E2 →ₗ[E2] E2 => f 1), LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul,mul_one,LinearMap.zero_apply,sum_ite_eq',mem_univ,ite_true,outerVal]

def nextW (o : Out R) (pts : Fin 24 → D) (g : E2) (σ : Sp) (p : Bit10 → R) : Dual E2 E2[X] :=
  g • (nx σ p o).val + ∑ j : Fin 8, g ^ (2 + j.val) • leval (o.χ j) +
    ∑ s : Fin 24, g ^ (2 + 8 + s.val) • leval (algebraMap B32 E2 (pts s)) + g ^ 34 • (nx σ p o).Φ

end

section
variable {R : Type} [AddCommGroup R] [Module E2 R]

theorem W_eval (o : Out R) (pts : Fin 24 → D) (g : E2) (σ : Sp) (p : Bit10 → R) (G : B32[X]) :
    nextW o pts g σ p (G.map (algebraMap B32 E2)) =
    (∑ j : Fin 8, g ^ (2+j.val) * aeval (o.χ j) G) +
    (∑ s : Fin 24, g ^ (2+8+s.val) * aeval (algebraMap B32 E2 (pts s)) G) + g ^ 34 * φB σ o G := by
  simp only [nextW,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    leval_apply,eval_map_algebraMap,show (nx σ p o).val = 0 from rfl,
    show (nx σ p o).Φ = φ σ o from rfl,LinearMap.zero_apply,mul_zero,zero_add,φ_map]

theorem W_corner (o : Out R) (σ : Sp) (hs : stdSplit σ) (p : Bit10 → R)
    (chi qv r zs : List FE2) (hc : ∀ j, o.χ j = (chi.getD j 0).toE2)
    (hr : o.out.1 = linOut r) (hz : o.ζ = scale (zs.getD 0 0).toE2) (u : Bit17) :
    nextW o (qpt qv) (gamma qv) σ p ((nx σ p o).cellF u 1) =
      wtD (nextTerms (columns chi qv) r zs) (Lvm6.Subfield32.Deployed.bl u) := by
  have ce : (nx σ p o).cellF u 1 = (cellUnit σ u).map (algebraMap B32 E2) :=
    mul_one ((cellUnit σ u).map (algebraMap B32 E2))
  rw [ce,wtD_nextTerms_cube,cellUnit]
  split_ifs
  · rw [W_eval,φB,hr,hz,atom_phi,Fin.sum_univ_add (a := 8) (b := 24)]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · refine sum_congr rfl fun j _ => ?_
        rw [hc,atom_eval σ hs,ite_eq_left (show (Fin.castAdd 24 j).val < 8 from j.isLt)]
        rfl
      · refine sum_congr rfl fun s _ => ?_
        rw [← qpt_eq,atom_eval σ hs,Fin.val_natAdd,ite_eq_right (show ¬8+s.val < 8 by omega),
          Nat.add_sub_cancel_left,← Nat.add_assoc]
        rfl
    · rfl
  · rw [Polynomial.map_zero,map_zero]
end

section
variable {R : Type} [AddCommGroup R] [Module E2 R]
def fullWt (σ : Sp) (p : Bit10 → R) (o : Out R) (pts : Fin 24 → D) (g : E2) (u : Bit17) :
    Dual E2 (E2[X] × E2) :=
  (nextW o pts g σ p ∘ₗ (nx σ p o).cellF u).coprod ((nx σ p o).ra u)
def coeffPair (a : Bit17 → B32) (u : Bit17) : E2[X] × E2 :=
  ((C (a u)).map (algebraMap B32 E2),1)
def unshifted (σ : Sp) (V : D → E2) (o : Out R) (pts : Fin 24 → D) (g : E2) :=
  publicTarget (ψ σ o.ζ o.Z) o.χ o.π pts (fun s => V (pts s)) g (o.h.eval o.ζ)
def fullTarget (σ : Sp) (V : D → E2) (o : Out R) (pts : Fin 24 → D) (g : E2) :=
  o.out.2.2 + g * (0:E2) +
    (∑ j : Fin 8, g ^ (2+j.val) * ∑ a, aeval (o.χ j) (ψ σ o.ζ o.Z a) * o.π a j) +
    (∑ s : Fin 24, g ^ (2+8+s.val) * openRow (ψ σ o.ζ o.Z) (pts s) (V (pts s))) +
    g ^ 34 * o.h.eval o.ζ

theorem fullTarget_eq (σ : Sp) (V : D → E2) (o : Out R) (pts : Fin 24 → D) (g : E2) :
    fullTarget σ V o pts g = o.out.2.2 + unshifted σ V o pts g := by
  simp only [fullTarget,unshifted,publicTarget,mul_zero,add_zero,add_assoc]

theorem fullWt_sum (σ : Sp) (p : Bit10 → R) (o : Out R) (pts : Fin 24 → D) (g : E2)
    (a : Bit17 → B32) :
    (∑ u, fullWt σ p o pts g u (coeffPair a u)) = outerVal o p +
      ∑ u, nextW o pts g σ p ((nx σ p o).cellF u 1) * algebraMap B32 E2 (a u) := by
  have h (u : Bit17) : fullWt σ p o pts g u (coeffPair a u) =
      (nx σ p o).ra u ((nx σ p o).rp u) +
      nextW o pts g σ p ((nx σ p o).cellF u 1) * algebraMap B32 E2 (a u) := by
    have hc : (C (a u)).map (algebraMap B32 E2) = algebraMap B32 E2 (a u) • (1:E2[X]) := by
      rw [map_C,smul_eq_C_mul,mul_one]
    rw [fullWt,coeffPair,LinearMap.coprod_apply,LinearMap.comp_apply,hc,map_smul,map_smul,smul_eq_mul,
      mul_comm,add_comm]
    rfl
  simp only [h,sum_add_distrib,(nx σ p o).ride,outerVal]
end


attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem hiV_le (n : ℕ) : (hiV n).natDegree ≤ 2^n := by
  induction n with
  | zero => rw [hiV,natDegree_X,pow_zero]
  | succ n ih =>
    rw [hiV,pow_succ,mul_two]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_add_le _ _).trans (max_le ih (by rw [natDegree_C]; exact Nat.zero_le _))))

theorem atom_le (σ : Sp) (hs : stdSplit σ) (u : Bit17) : (atom σ u).natDegree ≤ bitsToNat u := by
  have e : atom σ u = lowPoly (lo u) * aeval σ.sg (hiPoly u) := by
    simp only [atom,Split.asm,apply_ite (aeval σ.sg),map_zero,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,hs.2]
  rw [e,bitsToNat,Fin.sum_univ_add (a := 10) (b := 7)]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · rw [lowPoly]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
    change (if lo u i then CNPD.WhB i else 1).natDegree ≤ (lo u i).toNat * 2 ^ i.val
    by_cases hb : lo u i = true
    · simp only [hb,ite_true,Bool.toNat_true,one_mul,CNPD.WhB]
      exact (natDegree_C_mul_le _ _).trans (CNPD.natDegree_vanB _).le
    · rw [ite_eq_right hb,natDegree_one]; exact Nat.zero_le _
  · rw [hiPoly,map_prod]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
    cases u (Fin.natAdd 10 i) with
    | false => simp
    | true =>
      simp only [ite_true,Bool.toNat_true,one_mul,Fin.val_natAdd,aeval_eq_comp,
        natDegree_comp,σ.deg,pow_add]
      rw [mul_comm (2^10)]
      exact Nat.mul_le_mul_right 1024 (natDegree_map_le.trans
        ((natDegree_C_mul_le _ _).trans (hiV_le _)))

def decoded (σ : Sp) (a : Bit17 → B32) := ∑ u, cellUnit σ u * C (a u)

theorem decoded_lt (σ : Sp) (hs : stdSplit σ) (a : Bit17 → B32) :
    (decoded σ a).degree < 69888 := by
  rw [← Nat.cast_ofNat (R := WithBot ℕ) (n := 69888)]
  refine deg_sum_lt _ fun u _ => ?_
  rw [cellUnit]
  split_ifs with h
  · apply (deg_lt_iff _ _).mpr
    right
    rw [mul_comm]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (atom_le σ hs u)) h
  · rw [zero_mul]; exact (deg_lt_iff _ _).mpr (.inl rfl)


open Lvm6.Subfield32.Whir (bitsEquiv bitsEquiv_val bitsToNat_lt)

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem low_factor (u : Bit10) (i : Fin 10) :
    (if u i then CNPD.WhB i else 1) ≠ 0 ∧
    (if u i then CNPD.WhB i else 1).natDegree = (u i).toNat * 2 ^ i.val := by
  have h : CNPD.cB i ≠ 0 := by
    intro e
    apply cE_ne i (by omega)
    rw [← cb_emb _ (by omega),e,map_zero]
  cases u i with
  | false => simp
  | true =>
    simp only [ite_true,Bool.toNat_true,one_mul,CNPD.WhB]
    refine ⟨mul_ne_zero (C_ne_zero.mpr (inv_ne_zero h)) (CNPD.vanB_monic _).ne_zero,?_⟩
    rw [natDegree_C_mul (inv_ne_zero h),CNPD.natDegree_vanB]

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem low_ne (u : Bit10) : lowPoly u ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => (low_factor u i).1

theorem low_deg (u : Bit10) : (lowPoly u).natDegree = bitsToNat u := by
  rw [lowPoly,natDegree_prod _ _ (fun i _ => (low_factor u i).1)]
  exact sum_congr rfl fun i _ => (low_factor u i).2

def lowLT (u : Bit10) : degreeLT B32 1024 :=
  ⟨lowPoly u, mem_degreeLT.mpr ((deg_lt_iff _ _).mpr (.inr ((low_deg u).trans_lt (bitsToNat_lt u))))⟩

theorem low_indep : LinearIndependent B32 lowLT := by
  let e := bitsEquiv 10
  have h := CNPD.linIndep_of_natDegree (fun i => lowPoly (e.symm i)) (fun _ => low_ne _) (by
    intro i; rw [low_deg,← bitsEquiv_val]; exact congrArg Fin.val (e.apply_symm_apply i))
  refine LinearIndependent.of_comp (degreeLT B32 1024).subtype ?_
  change LinearIndependent B32 lowPoly
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using h.comp e e.injective

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem stdSplit_exists : ∃ σ : Sp, stdSplit σ := by
  have hd : Fintype.card Bit10 = finrank B32 (degreeLT B32 1024) := by
    rw [(degreeLTEquiv B32 1024).finrank_eq,finrank_fin_fun,Fintype.card_congr (bitsEquiv 10),Fintype.card_fin]
    rfl
  refine ⟨⟨CNPD.vanB 10,CNPD.vanB_monic _,CNPD.natDegree_vanB _,by decide,
    basisOfLinearIndependentOfCardEqFinrank low_indep hd⟩,rfl,fun u => ?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, lowLT]


open ProjQuotientTest (Small runs_meet)
theorem small_bind {A B : Type} (p : Proto A) (f : A → B) (h : Small p) :
    Small (p.bind fun x => .done (f x)) := by
  induction p with
  | done => trivial
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact ⟨h.1,h.2.1,fun c => ih c (h.2.2 c)⟩

theorem small_cube {A : Type} [AddCommGroup A] [Module E2 A] (n : ℕ)
    (w : (Fin n → Bool) → Dual E2 A) (v : E2) : Small (cubeRounds n w v) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    refine fun q => ⟨?_,inferInstance,fun c => ?_⟩
    · rw [card_E2]; norm_num
    · exact small_bind _ (fun o => (Fin.cons (α := fun _ : Fin (n+1) => E2) c o.1, o.2)) (ih _ _)

theorem force_cube {A : Type} [AddCommGroup A] [Module E2 A] {n : ℕ}
    (w : (Fin n → Bool) → Dual E2 A) (v : E2) (f : (Fin n → Bool) → A) (P : Prop)
    (h : (cubeRounds n w v).RBR fun e => e.2.1 (∑ b, eqw e.1 b • f b) = e.2.2 → P)
    (he : ∑ b, w b (f b) = v) : P := by
  subst v
  obtain ⟨_,a,b⟩ := runs_meet (small_cube _ _ _) h (cube_complete n w f)
  exact a b

theorem scalar_cube {n : ℕ} (w f : (Fin n → Bool) → E2) (v : E2) (P : Prop)
    (h : (∑ b, w b * f b) = v → P) :
    (cubeRounds n (fun b => LinearMap.mulLeft E2 (w b)) v).RBR fun e =>
      e.2.1 (∑ b, eqw e.1 b • f b) = e.2.2 → P := by
  by_cases he : (∑ b, w b * f b) = v
  · exact Proto.rbr_of_forall (fun _ _ => h he) _
  · exact (cube_sound n (fun b => LinearMap.mulLeft E2 (w b)) v f he).mono
      fun _ hn e => (hn e).elim

section
variable {R : Type} [AddCommGroup R] [Module E2 R]

def success (σ : Sp) (V : D → E2) (p : Bit10 → R) (o : Out R) (a : Bit17 → B32)
    (f : (Fin 8 → E2) → (Fin 4 → Fin 8 → E2) → Input) :=
  let G := decoded σ a
  let U := σ.word BLD.bFmt (f o.χ o.π)
  let S := passes V σ o.ζ o.Z G
  o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) xs V p 69888 1563868 G ∧
    1563868 ≤ S.card ∧ U.degree < 65536 ∧ (S.filter fun y => ev U y ≠ V y).card ≤ 18

theorem aggregate (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    (ω : Bit10 → Dual E2 (E2[X] × R)) (p : Bit10 → R) (val : E2) :
    ∃ f : (Fin 8 → E2) → (Fin 4 → Fin 8 → E2) → Input,
    (stepHGen (c := 4) (e := 19) (τ := 8) 64 P17aOne.GensIm ω val eps1 eps2).RBR fun o =>
      ∀ {Q : Type} [Fintype Q] (pts : Q → Fin 24 → D) {εq : ℝ≥0},
        (∀ S : Finset D, S.card < 1563868 → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) →
      ∀ a : Bit17 → B32, ∃ bad : Q × E2 → Prop,
        Pr bad ≤ εq + (34 : ℕ) / Fintype.card E2 ∧
        ∀ q g, ¬ bad (q,g) →
          (∑ u, fullWt σ p o (pts q) g u (coeffPair a u)) = fullTarget σ V o (pts q) g →
          success σ V p o a f := by
  obtain ⟨f,hf⟩ := sound_ok σ V ω p val
  refine ⟨f,hf.mono ?_⟩
  intro o ho Q _ pts εq cov a
  have h := ho (nx σ p o) pts cov (fun u => C (a u)) (decoded_lt σ hs a)
  obtain ⟨bad,hb,hq⟩ := h
  refine ⟨bad,hb,fun q g hgood he => ?_⟩
  apply force_cube (fullWt σ p o (pts q) g) (fullTarget σ V o (pts q) g) (coeffPair a) _ _ he
  refine (hq (q,g) hgood).mono ?_
  intro e hyp hh
  have hfst : (∑ b, eqw e.1 b • coeffPair a b).1 =
      ∑ b, eqw e.1 b • (C (a b)).map (algebraMap B32 E2) := by
    simp only [Prod.fst_sum,Prod.smul_fst,coeffPair]
  have hsnd : (∑ b, eqw e.1 b • coeffPair a b).2 =
      ∑ b, eqw e.1 b • (nx σ p o).rp b := by
    simp only [Prod.snd_sum,Prod.smul_snd,coeffPair]
    rfl
  have eq : (∑ b, eqw e.1 b • coeffPair a b) =
      (∑ b, eqw e.1 b • (C (a b)).map (algebraMap B32 E2), ∑ b, eqw e.1 b • (nx σ p o).rp b) :=
    Prod.ext hfst hsnd
  rw [eq] at hh
  obtain ⟨hv,_,_,hS,hU,he'⟩ := hyp hh
  exact ⟨hv,hS,hU,he'⟩
end


structure Wire where
  rs : List Lvm6.V.RndF
  hi : List FE2
  chi : List FE2
  pins : List FE2
  h : List FE2
  r : List FE2
  z : FE2
  m : Fin 19 → FE2
  sv : List FE2
  v : List FE2
  qv : List FE2
  rows : List (List K)
  st : FE2
  total : E2

def Wire.zs (w : Wire) := w.z :: List.ofFn w.m
def Wire.vs (w : Wire) := valuesP w.rs w.hi w.qv w.rows
def Wire.terms (w : Wire) := nextTerms (columns w.chi w.qv) w.r w.zs
def Wire.corner (w : Wire) (u : Bit17) :=
  wtD w.terms (Lvm6.Subfield32.Deployed.bl u)
def Wire.Accepted (w : Wire) (cl : StackClaim6) (l : List Ev) : Prop :=
  (whirStepH cl).after l = some (.ret true) ∧
  validPins w.chi = true ∧ IsGenerator B32 w.z.toE2 ∧ smpOKF w.sv = true ∧
  w.total = (nextTarget (columns w.chi w.qv) w.pins w.h w.zs w.vs).toE2 ∧
  w.st.toE2 = outerCalc cl w.rs w.r w.h ∧
  (∃ seg : List Ev, (CNPD.roundsD 10 (dSt (foldsCF 6 w.rs (FE2.ofE2 cl.2), []))).after seg =
    some (.ret (w.st.toE2,w.r.map FE2.toE2))) ∧
  ∃ pre rest : List Ev, l = pre ++ rest ∧
    (finPQP chalE2T (TermP1.V2 BLD.bFmt) (wt w.terms) w.total
      (gv (w.sv.map FE2.toE2)) (w.v.map FE2.toE2)).after rest = some (.ret true)

theorem accepted_wire (cl : StackClaim6) (l : List Ev) (hacc : (whirStepH cl).after l = some (.ret true)) :
    ∃ w : Wire, w.Accepted cl l := by
  obtain ⟨rs,hi,chi,pins,h,r,zs,sv,v,qv,rows,t,pre,rest,⟨st,hst,hseg⟩,⟨z,m,rfl⟩,hl,hc,hz,hsv,ht,hr⟩ :=
    boundTrace cl l hacc
  exact ⟨⟨rs,hi,chi,pins,h,r,z,m,sv,v,qv,rows,st,t⟩,hacc,hc,ze_gen z hz,hsv,ht,hst,hseg,pre,rest,hl,hr⟩

section
variable {R : Type} [AddCommGroup R] [Module E2 R]
structure Wire.Linked (w : Wire) (cl : StackClaim6) (V : D → E2) (p : Bit10 → R)
    (o : Out R) (pts : Fin 24 → D) : Prop where
  chi : o.χ = fun j : Fin 8 => (w.chi.getD j 0).toE2
  pins : o.π = pinAt w.pins
  r : o.out.1 = linOut w.r
  z : o.ζ = scale w.z.toE2
  m : o.Z = fun j : Fin 19 => (w.m j).toE2
  h : o.h.eval o.ζ = hAt w.h w.z
  sites : pts = qpt w.qv
  vals : ∀ s : Fin 24, V (pts s) = (w.vs.getD s 0).toE2
  outer : outerVal o p = outerCalc cl w.rs w.r w.h
  last : o.out.2.2 = w.st.toE2

theorem wire_total (w : Wire) (cl : StackClaim6) (l : List Ev) (hw : w.Accepted cl l)
    (σ : Sp) (hs : stdSplit σ) (V : D → E2) (p : Bit10 → R) (o : Out R) (pts : Fin 24 → D)
    (hl : w.Linked cl V p o pts) :
    unshifted σ V o pts (gamma w.qv) = w.total := by
  have hz := hw.2.2.1
  rw [unshifted,hl.h,hl.chi,hl.pins,hl.z,hl.m,funext hl.vals,hl.sites,
    hw.2.2.2.2.1,Wire.zs,target_eq _ _ hz]
  rw [show ψ σ (scale w.z.toE2) (fun j => (w.m j).toE2) =
      rawψ w.z.toE2 (fun j => (w.m j).toE2) from funext (scale_eq σ hs.1 hz _)]

theorem wire_sum (w : Wire) (cl : StackClaim6) (l : List Ev) (hw : w.Accepted cl l)
    (σ : Sp) (hs : stdSplit σ) (V : D → E2) (p : Bit10 → R) (o : Out R) (pts : Fin 24 → D)
    (hl : w.Linked cl V p o pts) (a : Bit17 → B32)
    (he : (∑ u, w.corner u * algebraMap B32 E2 (a u)) = w.total) :
    (∑ u, fullWt σ p o pts (gamma w.qv) u (coeffPair a u)) = fullTarget σ V o pts (gamma w.qv) := by
  rw [fullWt_sum,fullTarget_eq,wire_total _ _ _ hw _ hs _ _ _ _ hl,hl.outer,hl.last,hw.2.2.2.2.2.1,← he,hl.sites]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun u _ => ?_
  exact congrArg (· * algebraMap B32 E2 (a u)) (W_corner o σ hs p w.chi w.qv w.r w.zs
    (congrFun hl.chi) hl.r hl.z u)
end


def TerminalClaim (w : Wire) (a : Bit17 → B32) (P : Prop) : Prop :=
  (cubeRounds 17 (fun b => LinearMap.mulLeft E2 (w.corner b)) w.total).RBR fun e =>
    e.2.1 (∑ b, eqw e.1 b • algebraMap B32 E2 (a b)) = e.2.2 → P

def AcceptStatement : Prop :=
  ∀ {R : Type} [AddCommGroup R] [Module E2 R] (σ : Sp), stdSplit σ →
    ∀ (V : D → E2) (ω : Bit10 → Dual E2 (E2[X] × R)) (p : Bit10 → R) (val : E2),
    ∃ f : (Fin 8 → E2) → (Fin 4 → Fin 8 → E2) → Input,
    (stepHGen (c := 4) (e := 19) (τ := 8) 64 P17aOne.GensIm ω val eps1 eps2).RBR fun o =>
      ∀ {Q : Type} [Fintype Q] (pts : Q → Fin 24 → D) {εq : ℝ≥0},
        (∀ S : Finset D, S.card < 1563868 → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) →
      ∀ a : Bit17 → B32, ∃ bad : Q × E2 → Prop,
        Pr bad ≤ εq + (34 : ℕ) / Fintype.card E2 ∧
        ∀ (cl : StackClaim6) (l : List Ev), (whirStepH cl).after l = some (.ret true) →
        ∃ w : Wire, w.Accepted cl l ∧
        ∀ q, ¬ bad (q,gamma w.qv) → w.Linked cl V p o (pts q) →
          TerminalClaim w a (success σ V p o a f)

theorem whirStepH_sound : AcceptStatement := by
  intro R _ _ σ hs V ω p val
  obtain ⟨f,hf⟩ := aggregate σ hs V ω p val
  refine ⟨f,hf.mono ?_⟩
  intro o ho Q _ pts εq cov a
  obtain ⟨bad,hb,hg⟩ := ho pts cov a
  refine ⟨bad,hb,fun cl l hacc => ?_⟩
  obtain ⟨w,hw⟩ := accepted_wire cl l hacc
  refine ⟨w,hw,fun q hq hl => ?_⟩
  exact scalar_cube w.corner (fun b => algebraMap B32 E2 (a b)) w.total _ fun he =>
    hg q (gamma w.qv) hq (wire_sum _ _ _ hw _ hs _ _ _ _ hl a he)


end Lvm6.StepH.MathBridge

section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
namespace Lvm6.StepH.Fill
open Lvm6.Whir.PQ
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.XB (srcsB nChB)
open Lvm6.CompactB (denseBase mapRawOff FrontMatches inRegion8)

/-- Event numbers in the full replay. The two words are always real then imaginary.
The one-word reads use the explicit zero immediately below FDep. -/
def zeroSlot : ℕ := 33554431
def zetaAddr : ℕ := 33603992
def zAddr : ℕ := 33603994
def slot (n : ℕ) : Option ℕ :=
  if 641 ≤ n ∧ n < 683 ∧ 5 ≤ (n-641)%7 then
    some (FDep.ch 0 ((n-641)/7) + 2*((n-641)%7-5))
  else if 683 ≤ n ∧ n < 689 then some (FDep.hi 0 + 2*(n-683))
  else if 857 ≤ n ∧ n < 1161 then some (Rep.bS + 2*(n-857))
  else if 1161 ≤ n ∧ n < 1313 then some (Rep.bV + 2*(n-1161))
  else if 1323 ≤ n ∧ n < 1885 then some (Rep.bL2 + 2*(n-1323))
  else none

def late (n : ℕ) : Option ℕ :=
  if 835 ≤ n ∧ n < 855 then some (zetaAddr + 2*(n-835)) else none

def pick (f : ℕ → Option ℕ) : List (Src × ℕ) :=
  srcsB.zipIdx.filterMap fun p => (f p.2).map fun d => (p.1,d)
def requests : List (Src × ℕ) := pick slot ++ pick late
def Want (n d : ℕ) : Prop := slot n = some d ∨ late n = some d

def pair (a b d : ℕ) : List (Bool × ℕ × ℕ) := [(true,a,d),(true,b,d+1)]

def copies : Src → ℕ → List (Bool × ℕ × ℕ)
  | .smp p, d => pair (ansB + 4*p) (ansB + 4*p + 1) d
  | .rd off w, d =>
    let a := denseBase + mapRawOff off / 8
    pair a (if w = 8 then zeroSlot else a+1) d
  | _, _ => []

def tab : List (Bool × ℕ × ℕ) := requests.flatMap fun r => copies r.1 r.2
def fillStepH : XIR := .seq (zeroIR 1 zeroSlot) (cpsIR tab)
def bridge : XIR := .seq fillStepH (.seq BLD.bld Lvm6.Whir.PQ.Int.x2PD)

structure Args where
  cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)
  rs0 : List (Rnd E2)
  hi0 : List E2
  zeta : E2
  Z : Fin 19 → E2
  ss : Fin 304 → E2
  vv : List E2
  l2 : List Ev

def sampleAt (h : List Ev) (i : ℕ) (x : E2) : Prop :=
  ∃ c, h[i]? = some (.sample c) ∧ e2OfE c = x
def readAt (h : List Ev) (i : ℕ) (x : E2) : Prop :=
  ∃ c, h[i]? = some (.read c) ∧ e2OfE c = x

/-- Decoder-facing facts. Only the first 562 events of the terminal log are needed. -/
structure AtLog (h : List Ev) (a : Args) : Prop where
  ch : ∀ k < 6, sampleAt h (646+7*k) ((a.rs0.map fun r => (r.α,r.β)).getD k (0,0)).1 ∧
    sampleAt h (647+7*k) ((a.rs0.map fun r => (r.α,r.β)).getD k (0,0)).2
  hi : ∀ k < 6, readAt h (683+k) (a.hi0.getD k 0)
  zeta : sampleAt h 835 a.zeta
  mask : ∀ k : Fin 19, sampleAt h (836+k.val) (a.Z k)
  smp : ∀ k : Fin 304, sampleAt h (857+k.val) (a.ss k)
  ans : ∀ k < 152, readAt h (1161+k) (a.vv.getD k 0)
  evs : ∀ k < Rep.nL2, h[1323+k]? = a.l2[k]?

structure Front (M : Mem) (a : Args) (S : Scheme) (front raw : Proof) (L : Log) (h : List Ev) : Prop where
  inv : Inv M
  size : 2^34 ≤ M.size
  word : HoldsW M (XGB.wB6 1) 22 (0+5) (BLD.wordOf a.cs)
  dec : S.decE = Lvm.FS.eOfBytes
  matched : FrontMatches front raw
  hist : List.Forall₂ (XB.EvSrcB S raw L) srcsB h
  dense : ∀ j < CompactB.denseWordsB, rd M (denseBase + j) = (packBytes front.data.toList).getD j 0
  chain : ∀ p < nChB, ∀ b, fmAns (XB.fsQB raw) zeroDL L p = some b → ∀ m < 4,
    rd M (ansB + 4*p + m) = (packBytes b.toList).getD m 0
  events : AtLog h a

structure Cells (M : Mem) (a : Args) : Prop where
  ch : XB.ChFB M 0 a.rs0
  hi : XB.HiFB M 0 a.hi0
  zeta : rdE2 M zetaAddr = a.zeta
  mask : ∀ k : Fin 19, rdE2 M (zAddr + 2*k.val) = a.Z k

structure Filled (s t : St) (a : Args) : Prop where
  input : Rep.BldIn (TermP1.V2 bFmt) t.M a.cs a.ss a.vv a.l2
  cells : Cells t.M a
  inv : Inv t.M
  size : t.M.size = s.M.size
  out : t.o = s.o
  frame : ∀ x, regs ≤ x → (x < zeroSlot ∨ 33604032 ≤ x) → rd t.M x = rd s.M x

def FillStatement : Prop :=
  ∀ (I : Array Word) (s : St) (a : Args) {S front raw L h},
    Front s.M a S front raw L h → Filled s (semXIR I fillStepH s) a

/-- Universal in the terminal weight and claim. The caller supplies the algebraic
guarantees for the subset selected by the builder from the agreement set. -/
def Solved (s t : St) (a : Args) : Prop :=
  let V := TermP1.V2 bFmt
  let g := BLD.wordOf a.cs
  ∀ w σ bo γv rv, RunFinPQ V w σ a.ss a.vv a.l2 bo γv rv →
    V.N.Θ ≤ (agreeSet V.N.dom (V.N.Resp rv) (V.N.qw g a.ss a.vv bo (gv γv))).card →
    ∃ S, S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw g a.ss a.vv bo (gv γv)) ∧
      S.card = V.N.Θ ∧
      let K := V.N.ker g a.ss a.vv bo (gv γv) S
      (∃ χ ∈ K, χ ≠ 0) → ∀ D P, D.Monic → PinBounds V.N.dc V.N.r₀ D P →
        (∀ χ ∈ K, IsMul χ D P) →
        Lvm6.Subfield32.X.RepAt t.M Lvm6.Whir.PQ.Int.layD.L2 549 64 (V.N.post (readT D P)) ∧
        Inv t.M ∧ t.M.size = s.M.size ∧ t.o = s.o ∧ Cells t.M a ∧
        ∀ x, regs ≤ x → 33604032 ≤ x → x < 1900000000 → rd t.M x = rd s.M x

def BridgeStatement : Prop :=
  ∀ (I : Array Word) (s : St) (a : Args) {S front raw L h},
    Front s.M a S front raw L h →
    Solved s (semXIR I bridge s) a

def Prices : Prop :=
  BLD.Checked fillStepH 45200 45200 ∧ BLD.Checked bridge 86278000000000 273594


def srcOK : Src → Bool
  | .smp p => decide (p < nChB)
  | .rd off w => decide ((w = 8 ∨ w = 16) ∧ off % 8 = 0 ∧ off + w ≤ 53304 ∧
      mapRawOff off / 8 + 1 < CompactB.denseWordsB) && inRegion8 off w
  | _ => false

private def srcInReg : Src → Bool
  | .rd off w => inRegion8 off w
  | _ => true

private def collectReqsGo : List Src → ℕ → List (Src × ℕ) → List (Src × ℕ) → Option (List (Src × ℕ))
  | [], _, a, b => some (a.reverse ++ b.reverse)
  | x :: xs, n, a, b =>
    if srcInReg x then
      let a' := match slot n with | some d => (x, d) :: a | none => a
      let b' := match late n with | some d => (x, d) :: b | none => b
      collectReqsGo xs (n + 1) a' b'
    else none

private theorem collectReqsGo_sound : ∀ (s : List Src) (n : ℕ) (a b rs : List (Src × ℕ)),
    collectReqsGo s n a b = some rs →
    s.all srcInReg = true ∧
    rs = (a.reverse ++ (s.zipIdx n).filterMap fun p => (slot p.2).map fun d => (p.1, d)) ++
         (b.reverse ++ (s.zipIdx n).filterMap fun p => (late p.2).map fun d => (p.1, d))
  | [], _, _, _, _, h => by
    simp only [collectReqsGo, Option.some.injEq] at h
    subst h; simp [List.zipIdx]
  | x :: xs, n, a, b, rs, h => by
    simp only [collectReqsGo] at h
    split at h
    · rename_i hreg
      obtain ⟨hall, heq⟩ := collectReqsGo_sound xs (n + 1) _ _ rs h
      refine ⟨by simp [hreg, hall], ?_⟩
      rw [heq]
      simp only [List.zipIdx, List.filterMap_cons]
      cases slot n <;> cases late n <;> simp [List.reverse_cons, List.append_assoc]
    · cases h

private def cpStepOK (e : Bool × ℕ × ℕ) (prev : Option ℕ) : Bool :=
  cpOK 33554432 33604032 e && match prev with | none => true | some p => decide (p < e.2.2)

private def checkTabGo : List (Bool × ℕ × ℕ) → ℕ → Option ℕ → Bool
  | [], len, _ => decide (len = 2112)
  | e :: es, len, prev =>
    cpStepOK e prev && checkTabGo es (len + 1) (some e.2.2)

private theorem checkTabGo_sound : ∀ (t : List (Bool × ℕ × ℕ)) (len : ℕ) (prev : Option ℕ),
    checkTabGo t len prev = true →
    len + t.length = 2112 ∧ t.all (cpOK 33554432 33604032) = true ∧
      match prev with
      | none => sortedLt (t.map fun e => e.2.2) = true
      | some p => sortedLt (p :: t.map fun e => e.2.2) = true
  | [], len, prev, h => by
    simp only [checkTabGo, decide_eq_true_eq] at h
    cases prev <;> simp [sortedLt, h]
  | e :: es, len, prev, h => by
    simp only [checkTabGo, cpStepOK, Bool.and_eq_true] at h
    obtain ⟨⟨hok, hlt⟩, hrest⟩ := h
    obtain ⟨hlen, hall, hsort⟩ := checkTabGo_sound es (len + 1) (some e.2.2) hrest
    refine ⟨by simp; omega, by simp [hok, hall], ?_⟩
    cases prev with
    | none => simpa using hsort
    | some p =>
      simp only [decide_eq_true_eq] at hlt
      simp only [List.map_cons, sortedLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, hsort⟩

private def checkCopyList : List (Bool × ℕ × ℕ) → ℕ → Option ℕ → Option (ℕ × Option ℕ)
  | [], len, prev => some (len, prev)
  | e :: es, len, prev =>
    if cpStepOK e prev then
      checkCopyList es (len + 1) (some e.2.2)
    else none

private theorem checkCopyList_spec : ∀ (es rest : List (Bool × ℕ × ℕ)) (len : ℕ) (prev : Option ℕ)
    (len' : ℕ) (prev' : Option ℕ),
    checkCopyList es len prev = some (len', prev') →
    checkTabGo rest len' prev' = true →
    checkTabGo (es ++ rest) len prev = true
  | [], rest, len, prev, len', prev', h, hrest => by
    simp only [checkCopyList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hrest
  | e :: es, rest, len, prev, len', prev', h, hrest => by
    simp only [checkCopyList] at h
    cases hok : cpStepOK e prev
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hok, ↓reduceIte] at h
      simp only [List.cons_append, checkTabGo, hok, Bool.true_and]
      exact checkCopyList_spec es rest (len + 1) (some e.2.2) len' prev' h hrest

private def checkReqsTab : List (Src × ℕ) → ℕ → Option ℕ → Bool
  | [], len, _ => decide (len = 2112)
  | r :: rs, len, prev =>
    if srcOK r.1 then
      match checkCopyList (copies r.1 r.2) len prev with
      | some (len', prev') => checkReqsTab rs len' prev'
      | none => false
    else false

private theorem checkReqsTab_spec : ∀ (rs : List (Src × ℕ)) (len : ℕ) (prev : Option ℕ),
    checkReqsTab rs len prev = true →
    rs.all (fun r => srcOK r.1) = true ∧
      checkTabGo (rs.flatMap fun r => copies r.1 r.2) len prev = true
  | [], len, prev, h => by simp only [checkReqsTab] at h; exact ⟨rfl, h⟩
  | r :: rs, len, prev, h => by
    simp only [checkReqsTab] at h
    split at h
    · rename_i hsrc
      cases hstep : checkCopyList (copies r.1 r.2) len prev with
      | none => rw [hstep] at h; cases h
      | some lp =>
        rw [hstep] at h
        obtain ⟨hall, htab⟩ := checkReqsTab_spec rs lp.1 lp.2 h
        exact ⟨by simp [hsrc, hall], checkCopyList_spec (copies r.1 r.2) _ len prev lp.1 lp.2 hstep htab⟩
    · cases h

private def checkFillSrcs (s : List Src) : Bool :=
  match collectReqsGo s 0 [] [] with
  | some rs => checkReqsTab rs 0 none
  | none => false

private theorem checkFillSrcs_sound (s : List Src) (h : checkFillSrcs s = true) :
    s.all srcInReg = true ∧
    let reqs := (s.zipIdx.filterMap fun p => (slot p.2).map fun d => (p.1, d)) ++
                (s.zipIdx.filterMap fun p => (late p.2).map fun d => (p.1, d))
    let t := reqs.flatMap fun r => copies r.1 r.2
    t.length = 2112 ∧ t.all (cpOK 33554432 33604032) = true ∧
    sortedLt (t.map fun e => e.2.2) = true ∧ reqs.all (fun r => srcOK r.1) = true := by
  unfold checkFillSrcs at h
  cases hc : collectReqsGo s 0 [] [] with
  | none => rw [hc] at h; cases h
  | some rs =>
    rw [hc] at h
    obtain ⟨hreg, hrs⟩ := collectReqsGo_sound s 0 [] [] rs hc
    simp only [List.reverse_nil, List.nil_append] at hrs
    obtain ⟨hreq, htab⟩ := checkReqsTab_spec rs 0 none h
    obtain ⟨hlen, hall, hsort⟩ := checkTabGo_sound _ 0 none htab
    refine ⟨hreg, ?_⟩
    dsimp only
    rw [← hrs]
    exact ⟨by omega, hall, hsort, hreq⟩

private theorem checkFill_srcsB : checkFillSrcs srcsB = true := by
  decide +kernel

theorem srcsB_inRegion8 :
    srcsB.all (fun s => match s with | .rd off w => inRegion8 off w | _ => true) = true :=
  (checkFillSrcs_sound srcsB checkFill_srcsB).1

theorem tableFacts :
    tab.length = 2112 ∧ tab.all (cpOK 33554432 33604032) = true ∧
    sortedLt (tab.map fun e => e.2.2) = true ∧
    requests.all (fun r => srcOK r.1) = true := by
  unfold tab requests pick
  exact (checkFillSrcs_sound srcsB checkFill_srcsB).2

open Lvm6.Subfield32.Static in
theorem fillChecked : BLD.Checked fillStepH 45200 45200 := by
  have z : BLD.Checked (zeroIR 1 zeroSlot) 24 24 := by
    refine ⟨(wellFormed_iff _).2 (wf_zeroIR 1 zeroSlot),
      (fixed_iff _).2 (noLoopT_zeroIR 1 zeroSlot), ?_, ?_, ?_⟩
    · simp [zeroIR, zeroBody, Lvm6.FD.hasOutF]
    · rw [cost_zeroIR 1 zeroSlot 0 (by decide)]; decide
    · simp [zeroIR, zeroBody, sizeIR, blkSteps]
  have hlen : tab.length = 2112 := tableFacts.1
  have c : BLD.Checked (cpsIR tab) 45154 45154 := by
    generalize tab = t at hlen ⊢
    refine ⟨(wellFormed_iff _).2 (wf_cpsIR t), (fixed_iff _).2 (noLoopT_cpsIR t),
      Subfield32.hasOutF_cpsIR t,
      (cost_cpsIR 0 t).trans (by omega),
      (sizeIR_cpsIR t).trans (by omega)⟩
  obtain ⟨hw,hf,ho,hc,hs⟩ := BLD.checked_seq z c
  exact ⟨hw,hf,ho,hc.trans (by decide),hs.trans (by decide)⟩

theorem prices : Prices := by
  have hx : BLD.Checked Lvm6.Whir.PQ.Int.x2PD 267256940971 52390 :=
    ⟨X13.wellFormed_x2P _ _ _ _ _, X13.fixed_x2P _ _ _ _ _, X13.hasOutF_x2P _ _ _ _ _,
     Lvm6.Whir.PQ.Int.x2Price.1.le, Lvm6.Whir.PQ.Int.x2Price.2.le⟩
  obtain ⟨hw,hf,ho,hc,hs⟩ := BLD.checked_seq fillChecked (BLD.checked_seq BLD.bld_checked hx)
  exact ⟨fillChecked, hw,hf,ho,hc.trans (by decide),hs.trans (by decide)⟩

section Values
variable {I : Array Word} {M N : Mem} {S : Scheme} {front raw : Proof} {L : Log}
  {h : List Ev} {a : Args}

theorem pick_mem {f : ℕ → Option ℕ} {n d : ℕ} {r : Src}
    (hf : f n = some d) (hr : srcsB[n]? = some r) : (r,d) ∈ pick f := by
  exact List.mem_filterMap.mpr ⟨(r,n), List.mem_zipIdx_iff_getElem?.mpr hr, by simp [hf]⟩

theorem req_mem {n d : ℕ} {r : Src}
    (hw : Want n d) (hr : srcsB[n]? = some r) : (r,d) ∈ requests := by
  apply List.mem_append.mpr
  exact Or.imp (fun h => pick_mem h hr) (fun h => pick_mem h hr) hw

def Moved (I : Array Word) (M N : Mem) : Prop :=
  ∀ e ∈ tab, rd N e.2.2 = cpV I M e

theorem pair_eq (mv : Moved I M N) {src : Src} {d l r : ℕ}
    (hr : (src,d) ∈ requests) (hp : copies src d = pair l r d) :
    rd N d = rd M l ∧ rd N (d+1) = rd M r := by
  have hmem : ∀ e ∈ pair l r d, e ∈ tab := fun e he =>
    List.mem_flatMap.mpr ⟨(src,d),hr,by change e ∈ copies src d; rw [hp]; exact he⟩
  exact ⟨mv _ (hmem (true,l,d) (by simp [pair])), mv _ (hmem (true,r,d+1) (by simp [pair]))⟩

theorem move_sample (H : Front M a S front raw L h) (mv : Moved I M N)
    {n d : ℕ} (hw : Want n d) {x : E} (he : h[n]? = some (.sample x)) :
    rdE2 N d = e2OfE x := by
  obtain ⟨r,hr,hev⟩ := forall₂_getElem? H.hist n _ he
  have hm := req_mem hw hr
  have hok := List.all_eq_true.mp tableFacts.2.2.2 _ hm
  cases r with
  | smp p =>
    obtain ⟨b,hb,rfl⟩ := hev
    change srcOK (.smp p) = true at hok
    have hp : p < nChB := of_decide_eq_true hok
    obtain ⟨w0,w1⟩ := pair_eq mv hm (l := ansB + 4*p) (r := ansB + 4*p+1) rfl
    have c0 := H.chain p hp b hb 0 (by decide)
    have c1 := H.chain p hp b hb 1 (by decide)
    rw [Nat.add_zero] at c0
    have hl : (packBytes b.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0,w1,c0,c1,wK_packBytes6 _ (by omega),wK_packBytes6 _ (by omega)]
    rfl
  | _ => exact False.elim hev

theorem read_pair {off w d : ℕ} (H : Front M a S front raw L h)
    (hz : rd M zeroSlot = 0) (mv : Moved I M N)
    (hr : (Src.rd off w,d) ∈ requests) :
    rdE2 N d = e2OfE (Lvm.FS.eOfBytes ((raw.data.toList.drop off).take w)) := by
  have hok := List.all_eq_true.mp tableFacts.2.2.2 _ hr
  change srcOK (.rd off w) = true at hok
  simp only [srcOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw,ho8,hoz,hidx⟩,hreg⟩ := hok
  obtain ⟨w0,w1⟩ := pair_eq mv hr (l := denseBase + mapRawOff off / 8)
    (r := if w = 8 then zeroSlot else denseBase + mapRawOff off / 8 + 1) rfl
  have tw0 := CompactB.front_word_eq_raw H.matched hreg (by omega) (k := 0) (by omega)
  rw [Nat.add_zero,Nat.add_zero] at tw0
  rw [H.dense _ (by omega), tw0] at w0
  have hrl : raw.data.toList.length = 53304 := by
    rw [Array.length_toList, ByteArray.size_data]; exact H.matched.2.1
  have hpl : (packBytes raw.data.toList).length = (53304 + 7) / 8 := by
    rw [packBytes_length, hrl]
  have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop off).take w) = Lvm.FS.kOfBytes (raw.data.toList.drop off) := by
    rw [kOfBytes_decLE,kOfBytes_decLE,List.take_take,min_eq_left (by omega)]
  unfold Lvm6.X.rdE2 rdK e2OfE
  rw [w0,wK_packBytes6 _ (by omega),eOfBytes_limb0,eOfBytes_limb1,k0,show 8 * (off / 8) = off by omega]
  rcases hw with rfl | rfl
  · rw [ite_eq_left rfl,hz] at w1
    rw [w1,List.drop_take]
    simp only [Nat.sub_self,List.take_zero]
    rw [kOfBytes_decLE]
    rfl
  · rw [ite_eq_right (by decide : (16 : ℕ) ≠ 8), Nat.add_assoc, H.dense _ hidx,
      CompactB.front_word_eq_raw H.matched hreg (by decide) (k := 1) (by decide)] at w1
    have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (raw.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE,kOfBytes_decLE]
      congr 1
      simp [List.drop_take,List.take_take,List.drop_drop]
    rw [w1,wK_packBytes6 _ (by omega),k1,show 8 * (off/8 + 1) = off + 8 by omega]

theorem move_read (H : Front M a S front raw L h) (hz : rd M zeroSlot = 0) (mv : Moved I M N)
    {n d : ℕ} (hw : Want n d) {x : E} (he : h[n]? = some (.read x)) :
    rdE2 N d = e2OfE x := by
  obtain ⟨r,hr,hev⟩ := forall₂_getElem? H.hist n _ he
  cases r with
  | rd off w =>
    change x = S.decE _ at hev
    rw [hev,H.dec]
    exact read_pair H hz mv (req_mem hw hr)
  | _ => exact False.elim hev

end Values

section Transfer
variable {I : Array Word} {M N : Mem} {S : Scheme} {front raw : Proof} {L : Log}
  {h : List Ev} {a : Args}

theorem keepWord (a : Args) (hw : HoldsW M (XGB.wB6 1) 22 (0+5) (BLD.wordOf a.cs))
    (fr : ∀ x, 33604032 ≤ x → rd N x = rd M x) :
    HoldsW N (XGB.wB6 1) 22 (0+5) (BLD.wordOf a.cs) := by
  intro p u
  exact (rdE2_of_frame (fr _ (by simp only [XGB.wB6]; omega)) (fr _ (by simp only [XGB.wB6]; omega))).trans (hw p u)

theorem atSample (H : Front M a S front raw L h) (mv : Moved I M N)
    {n d : ℕ} (hw : Want n d) {x : E2} (hs : sampleAt h n x) : rdE2 N d = x := by
  obtain ⟨c,hc,hx⟩ := hs
  exact (move_sample H mv hw hc).trans hx

theorem atRead (H : Front M a S front raw L h) (hz : rd M zeroSlot = 0) (mv : Moved I M N)
    {n d : ℕ} (hw : Want n d) {x : E2} (hs : readAt h n x) : rdE2 N d = x := by
  obtain ⟨c,hc,hx⟩ := hs
  exact (move_read H hz mv hw hc).trans hx

theorem cells_of (H : Front M a S front raw L h) (hz : rd M zeroSlot = 0) (mv : Moved I M N) :
    Cells N a := by
  refine ⟨?_,?_,atSample H mv (Or.inr rfl) H.events.zeta,?_⟩
  · intro k hk
    change k < 6 at hk
    refine ⟨atSample H mv (Or.inl ?_) (H.events.ch k hk).1,
            atSample H mv (Or.inl ?_) (H.events.ch k hk).2⟩ <;>
      interval_cases k <;> rfl
  · intro k hk
    change k < 6 at hk
    refine atRead H hz mv ?_ (H.events.hi k hk)
    left
    interval_cases k <;> rfl
  · intro k
    refine atSample H mv ?_ (H.events.mask k)
    right
    simp only [late,zetaAddr,zAddr]
    split
    · congr 1; omega
    · omega

theorem input_of (H : Front M a S front raw L h) (hz : rd M zeroSlot = 0) (mv : Moved I M N)
    (fr : ∀ x, 33604032 ≤ x → rd N x = rd M x) :
    Rep.BldIn (TermP1.V2 bFmt) N a.cs a.ss a.vv a.l2 := by
  refine ⟨keepWord a H.word fr,?_,?_,?_⟩
  · intro k
    refine atSample H mv ?_ (H.events.smp k)
    left
    simp only [slot]
    split_ifs <;> first | omega | (congr 1; omega)
  · intro k hk
    refine atRead H hz mv ?_ (H.events.ans k hk)
    left
    simp only [slot]
    split_ifs <;> first | omega | (congr 1; omega)
  · intro k hk e he
    have he' := (H.events.evs k hk).trans he
    change k < 562 at hk
    have hw : Want (1323+k) (Rep.bL2+2*k) := by
      left
      simp only [slot]
      split_ifs <;> first | omega | (congr 1; omega)
    cases e with
    | read x => exact move_read H hz mv hw he'
    | sample x => exact move_sample H mv hw he'
    | _ => trivial
end Transfer

theorem frontZero {I : Array Word} {s : St} {a : Args} {S front raw L h}
    (H : Front s.M a S front raw L h) :
    let t := semXIR I (zeroIR 1 zeroSlot) s
    Front t.M a S front raw L h ∧ rd t.M zeroSlot = 0 ∧
      ∀ x, regs ≤ x → (x < zeroSlot ∨ 33604032 ≤ x) → rd t.M x = rd s.M x := by
  obtain ⟨z,fr,inv⟩ := zeroIR_sem I s H.inv (n := 1) (dst := zeroSlot) (by decide) (by decide)
    (by decide) (le_trans (by decide : zeroSlot + 1 ≤ 2^34) H.size)
  refine ⟨⟨inv, by rw [size_sem]; exact H.size,keepWord a H.word ?_,H.dec,H.matched,H.hist,?_,?_,H.events⟩,
    z 0 (by decide),?_⟩
  · intro x hx
    exact fr x (by unfold regs; omega) (Or.inr (by unfold zeroSlot; omega))
  · intro j hj
    have hr := fr (denseBase+j) (by unfold regs denseBase; omega)
      (Or.inl (by unfold zeroSlot denseBase; change j < 1863 at hj; omega))
    exact hr.trans (H.dense j hj)
  · intro p hp b hb m hm
    have hp' : p < 772 := lt_of_lt_of_eq hp Lvm6.XB.chainOKB.2.1
    have hr := fr (ansB + 4*p + m) (by unfold regs ansB; omega)
      (Or.inl (by unfold ansB zeroSlot; omega))
    exact hr.trans (H.chain p hp b hb m hm)
  · intro x hx hor
    apply fr x hx
    unfold zeroSlot at *
    omega

theorem tabOutside {x : ℕ} (hx : x < zeroSlot ∨ 33604032 ≤ x) :
    x ∉ tab.map (fun e => e.2.2) := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have hk := List.all_eq_true.mp tableFacts.2.1 e he
  simp only [cpOK,Bool.and_eq_true,decide_eq_true_eq] at hk
  unfold zeroSlot at hx
  omega

theorem fillStepH_sem : FillStatement := by
  intro I s a S front raw L h H
  have hszF : (semXIR I fillStepH s).M.size = s.M.size := size_sem I fillStepH s
  have houtF : (semXIR I fillStepH s).o = s.o := sem_oF I fillStepH s fillChecked.2.2.1
  rw [fillStepH, semXIR_seq] at hszF houtF ⊢
  have hU := frontZero (I := I) H
  generalize semXIR I (zeroIR 1 zeroSlot) s = u at hU hszF houtF ⊢
  obtain ⟨Hu, hz, hframe⟩ := hU
  have hs : 33604032 ≤ u.M.size := le_trans (by decide : 33604032 ≤ 2^34) Hu.size
  have hcopy := cpsIR_sem I 33554432 33604032 tab u Hu.inv hs tableFacts.2.1
    (nodup_of_sortedLt tableFacts.2.2.1)
  generalize semXIR I (cpsIR tab) u = v at hcopy hszF houtF ⊢
  obtain ⟨hc, hf, hi, _, _⟩ := hcopy
  refine ⟨input_of Hu hz hc ?_, cells_of Hu hz hc, hi, hszF, houtF, ?_⟩
  · intro x hx
    exact hf x (by unfold regs; omega) (tabOutside (Or.inr hx))
  · intro x hx hr
    exact (hf x hx (tabOutside hr)).trans (hframe x hx hr)

theorem noCollision :
    33604032 ≤ XB.wBB 0 ∧ 33604032 ≤ XB.wBB 1 ∧
    (List.range 7).all (fun k => decide (33604032 ≤ XGB.bfD 0 k)) = true ∧
    33604032 ≤ 12000000000 ∧
    Lvm6.Whir.PQ.Int.layD.L2.colB = XGB.colBD 2 ∧
    Lvm6.Whir.PQ.Int.layD.L2.str = XGB.strD 2 := by decide +kernel

theorem keepCells {M N : Mem} {a : Args} (hin : Cells M a)
    (fr : ∀ x, regs ≤ x → x < 1900000000 → rd N x = rd M x) : Cells N a := by
  have atCell : ∀ x, 33554432 ≤ x → x < 33604032 → rdE2 N x = rdE2 M x := by
    intro x hx hl
    exact rdE2_of_frame (fr _ (by unfold regs; omega) (by omega))
      (fr _ (by unfold regs; omega) (by omega))
  refine ⟨?_,?_,(atCell zetaAddr (by decide) (by decide)).trans hin.zeta,?_⟩
  · intro k hk
    obtain ⟨h0,h1⟩ := hin.ch k hk
    change k < 6 at hk
    refine ⟨(atCell _ ?_ ?_).trans h0,(atCell _ ?_ ?_).trans h1⟩ <;>
      simp only [FDep] <;> omega
  · intro k hk
    have h0 := hin.hi k hk
    change k < 6 at hk
    refine (atCell _ ?_ ?_).trans h0 <;> simp only [FDep] <;> omega
  · intro k
    refine (atCell _ ?_ ?_).trans (hin.mask k) <;> unfold zAddr <;> omega

theorem solveFilled (I : Array Word) (s f : St) (a : Args)
    (hf : Filled s f a) (hsz : 2^34 ≤ f.M.size) :
    Solved s (semXIR I Lvm6.Whir.PQ.Int.x2PD (semXIR I BLD.bld f)) a := by
  have hb := BLD.bld_sem I f a.cs a.ss a.vv a.l2 hf.inv hsz hf.input
  have hsb := size_sem I BLD.bld f
  generalize semXIR I BLD.bld f = b at hb hsb ⊢
  obtain ⟨hsys,ib,ob,fb⟩ := hb
  have fb' : ∀ x, regs ≤ x → x < 1900000000 → rd b.M x = rd f.M x := by
    intro x hx hl
    exact fb x hx (hl.trans_le (by decide))
      (fun hc => (not_le_of_gt hl) hc.1)
      (fun hc => (not_le_of_gt (hl.trans_le (by decide : 1900000000 ≤ 2000000000))) hc.1)
      (fun hc => (not_le_of_gt (hl.trans_le (by decide : 1900000000 ≤ 3000000000))) hc.1)
  dsimp only [Solved]
  intro w σ bo γv rv run ag
  obtain ⟨T,sub,card,hin⟩ := hsys w σ bo γv rv run ag
  refine ⟨T,sub,card,?_⟩
  intro nz D P mon pin mul
  have ht := Lvm6.Whir.PQ.Int.x2StepF_D I 64 b _ T _ hin ib card nz D P mon pin mul
  have hst := size_sem I Lvm6.Whir.PQ.Int.x2PD b
  generalize semXIR I Lvm6.Whir.PQ.Int.x2PD b = t at ht hst ⊢
  obtain ⟨rep,it,ot,ft⟩ := ht
  have frame : ∀ x, regs ≤ x → x < 1900000000 → rd t.M x = rd f.M x := by
    intro x hx hl
    exact (ft x hx (hl.trans_le (by decide))).trans (fb' x hx hl)
  refine ⟨rep,it,?_,ot.trans (ob.trans hf.out),keepCells hf.cells frame,?_⟩
  · exact hst.trans (hsb.trans hf.size)
  · intro x hx hmin hmax
    exact (frame x hx hmax).trans (hf.frame x hx (Or.inr hmin))

theorem bridge_sem : BridgeStatement := by
  intro I s a S front raw L h H
  have hf := fillStepH_sem I s a H
  unfold bridge
  rw [semXIR_seq, semXIR_seq]
  exact solveFilled I s _ a hf (hf.size.symm ▸ H.size)
end Lvm6.StepH.Fill
end

-- ===== module SeamConv =====
section

/-!
# Adaptive to non-adaptive specifications (CN-SEAM)

An adaptive MCHG specification `ASpecAt θ p Pre Post ε` covers an adversary who, before every challenge, picks a
multi-valued row snapshot within the ambiguity budget `θ`, and opens rows from it. The non-adaptive `Spec` answers
every opening canonically from the committed words (`answer`). The canonical answer is the adversary who always
picks the *canonical snapshot* (`canon`: the committed row, a singleton), which is within every budget. So a
non-adaptive run is an adaptive run, as soon as every committed word is well-shaped (a snapshot row must have the
committed width, the canonical answer need not).

* `WSc h`: every commitment of `h` is well-shaped (every commitment made inside a run is, by `Reach.commit`).
* `Spec.ofASpecAt`: `ASpecAt θ p Pre Post ε` and `Pre ⇒ WSc` give `Spec p Pre Post ε 0 0`, at the same `ε`.
* `Spec.ofASpecFam`: the family's member at the zero budget (`mchgX_zero`) gives `Spec p Pre Post ε 0 0`.
* `Spec.ofASpecFamNil`: at `Pre h := h = []` (whole programs) the `WSc` premise is automatic.
-/

set_option autoImplicit false

namespace Lvm6.Whir.Conv

open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Finset
open scoped ENNReal

/-- **Every commitment of the history `h` is well-shaped** (each row has the committed width). -/
def WSc (h : List Ev) : Prop := ∀ c ∈ commits h, WellShaped c.2.1 c.2.2

/-- The empty history has no commitment. -/
theorem wsc_nil : WSc [] := fun c hc ↦ by simp [commits] at hc

/-- **The canonical snapshot** of `h`: at commitment `i` and position `p`, the committed row (if it has the
committed width), and nothing else. -/
noncomputable def canon (h : List Ev) : Snap := fun i p ↦
  match (commits h)[i]? with
  | some (_, wd, W) => if (W p).length = wd then {W p} else ∅
  | none => ∅

/-- The number of challenges drawn since the last prover move, on a reversed history. -/
def nTr : List Ev → ℕ
  | [] => 0
  | Ev.sample _ :: es => nTr es + 1
  | Ev.query _ :: es => nTr es
  | _ :: _ => 0

/-- **The canonical snapshot list** of the run `l` after `h₀`: one canonical snapshot per challenge of the current
group. -/
noncomputable def cσ (h₀ l : List Ev) : List Snap := List.replicate (nTr l.reverse) (canon (h₀ ++ l))

theorem commits_snoc (h : List Ev) (e : Ev) : commits (h ++ [e]) = commits h ++ commits [e] :=
  VerifierProgram.commits_app h [e]

theorem canon_sample (h : List Ev) (c : E) : canon (h ++ [Ev.sample c]) = canon h := by
  unfold canon; rw [commits_snoc]; simp [commits]

theorem canon_query (h : List Ev) (rows : List (List K)) : canon (h ++ [Ev.query rows]) = canon h := by
  unfold canon; rw [commits_snoc]; simp [commits]

theorem cσ_nil (h₀ : List Ev) : cσ h₀ [] = [] := rfl

theorem cσ_read (h₀ l : List Ev) (x : E) : cσ h₀ (l ++ [Ev.read x]) = [] := by simp [cσ, nTr]

theorem cσ_grind (h₀ l : List Ev) (b : ℕ) : cσ h₀ (l ++ [Ev.grind b]) = [] := by simp [cσ, nTr]

theorem cσ_commit (h₀ l : List Ev) (ht w : ℕ) (word : LeanVM.Protocol.Compile.Word) :
    cσ h₀ (l ++ [Ev.commit ht w word]) = [] := by simp [cσ, nTr]

theorem cσ_sample (h₀ l : List Ev) (c : E) :
    cσ h₀ (l ++ [Ev.sample c]) = cσ h₀ l ++ [canon (h₀ ++ l)] := by
  unfold cσ
  rw [← List.append_assoc, canon_sample]
  simp [nTr, List.replicate_succ']

theorem cσ_query (h₀ l : List Ev) (rows : List (List K)) : cσ h₀ (l ++ [Ev.query rows]) = cσ h₀ l := by
  unfold cσ
  rw [← List.append_assoc, canon_query]
  simp [nTr]

/-- At a boundary (the run ends with a prover move) the canonical snapshot list is empty. -/
theorem cσ_endsMove (h₀ : List Ev) {l : List Ev} (hne : l ≠ []) (hm : EndsMove l) : cσ h₀ l = [] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append]
    cases b with
    | read x => exact cσ_read h₀ L x
    | grind b => exact cσ_grind h₀ L b
    | commit ht w word => exact cσ_commit h₀ L ht w word
    | sample c => simp [EndsMove] at hm
    | query rows => simp [EndsMove] at hm

/-- **The canonical snapshot is within every budget** (no non-canonical position, at most one row per position). -/
theorem snapOK_canon (θ : Amb) (h : List Ev) : SnapOKθ θ h (canon h) := by
  intro i ht wd W hc
  have hσ : ∀ p, canon h i p = if (W p).length = wd then {W p} else ∅ := fun p ↦ by simp only [canon, hc]
  refine ⟨fun p r hr ↦ ?_, ?_, ?_⟩
  · rw [hσ] at hr
    split_ifs at hr with hw
    · rw [Finset.mem_singleton] at hr; subst hr; exact hw
    · simp at hr
  · refine le_trans (le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))) (Nat.zero_le _)
    rintro p - ⟨r, hr, hne⟩
    rw [hσ] at hr
    split_ifs at hr
    · rw [Finset.mem_singleton] at hr; exact hne hr
    · simp at hr
  · calc (∑ p ∈ Finset.range (2 ^ ht), (canon h i p).card) ≤ ∑ _p ∈ Finset.range (2 ^ ht), 1 :=
          Finset.sum_le_sum fun p _ ↦ by rw [hσ]; split_ifs <;> simp
      _ = 2 ^ ht := by simp
      _ ≤ 2 ^ ht + (θ i).2 := Nat.le_add_right _ _

/-- **The canonical answer is a multi-valued answer** against canonical snapshots, on well-shaped commitments. -/
theorem ansOK_canon {h : List Ev} (hw : WSc h) (n : ℕ) {i : ℕ} {ps : List ℕ} {rows : List (List K)}
    (ha : answer h i ps = some rows) : AnsOK h (List.replicate n (canon h)) i ps rows := by
  unfold answer at ha
  cases hc : (commits h)[i]? with
  | none => rw [hc] at ha; cases ha
  | some c =>
    obtain ⟨ht, wd, W⟩ := c
    rw [hc] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    have hW : WellShaped wd W := hw _ (List.mem_of_getElem? hc)
    refine ⟨ht, wd, W, hc, by simp, fun r hr ↦ ?_⟩
    have hrow : (ps.map fun p ↦ W (p % 2 ^ ht)).getD r [] = W (ps[r] % 2 ^ ht) := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hrow]
    split
    · rename_i σ hσ
      rw [List.getElem?_replicate] at hσ
      split_ifs at hσ
      · cases hσ
        simp [canon, hc, hW (ps[r] % 2 ^ ht)]
    · rfl

/-- Runs keep commitments well-shaped. -/
theorem wsc_reach {α : Type} {p : VerifierProgram α} {h₀ l : List Ev} (hw : WSc h₀) (hr : p.Reach h₀ l) :
    WSc (h₀ ++ l) := by
  induction hr with
  | nil => simpa using hw
  | read x _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc
  | sample c _ _ ih =>
    intro c' hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c' hc
  | grind _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc
  | commit word _ _ hws ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc
    simp only [commits, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact hws
  | query _ _ _ ih =>
    intro c hc; rw [← List.append_assoc, commits_snoc] at hc; simp only [commits, List.append_nil] at hc
    exact ih c hc

/-- **A non-adaptive run is an adaptive run** with the canonical snapshots, at every budget. -/
theorem areach_canon (θ : Amb) {α : Type} {p : VerifierProgram α} {h₀ l : List Ev} (hw : WSc h₀)
    (hr : p.Reach h₀ l) : AReachθ θ p h₀ [] l (cσ h₀ l) := by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => rw [cσ_read]; exact ih.read x ha
  | sample c hr' ha ih =>
    rw [cσ_sample]; exact ih.sample _ c ha (snapOK_canon θ _)
  | grind _ ha ih => rw [cσ_grind]; exact ih.grind ha
  | commit word _ ha hws ih => rw [cσ_commit]; exact ih.commit word ha hws
  | query hr' ha hans ih =>
    rw [cσ_query]; exact ih.query ha (ansOK_canon (wsc_reach hw hr') _ hans)

end Lvm6.Whir.Conv

namespace LeanVM.Protocol.Compile.Spec

open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Lvm6.Whir Lvm6.Whir.Conv
open scoped ENNReal

open Classical in
/-- **Adaptive ⇒ non-adaptive, at the same escape**: an adaptive specification at any budget `θ`, from a
precondition under which every commitment is well-shaped, is a non-adaptive specification at lead `0`, tail `0`.
Doom and potential are the adaptive ones at the canonical snapshots (`cσ`); where `h₀` has an ill-shaped
commitment, doom fails and the potential is `1`. -/
noncomputable def ofASpecAt {α : Type} {θ : Amb} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {ε : ℝ≥0∞} (A : ASpecAt θ p Pre Post ε) (hPre : ∀ h, Pre h → WSc h) :
    Spec p Pre Post ε 0 0 where
  D h₀ l := WSc h₀ ∧ A.D h₀ l (cσ h₀ l)
  V h₀ l := if WSc h₀ then A.V h₀ l (cσ h₀ l) else 1
  le_one h₀ l := by split_ifs; exacts [A.le_one _ _ _, le_rfl]
  start_D h₀ hp := ⟨hPre h₀ hp, A.start_D h₀ [] hp⟩
  start_V h₀ hp := by rw [ite_eq_left (hPre h₀ hp)]; exact (A.start_V h₀ [] hp).le
  read x hr ha hD := ⟨hD.1, by rw [cσ_read]; exact A.read x (areach_canon θ hD.1 hr) ha hD.2⟩
  grind hr ha hD := ⟨hD.1, by rw [cσ_grind]; exact A.grind (areach_canon θ hD.1 hr) ha hD.2⟩
  commit word hr ha hw hD := ⟨hD.1, by rw [cσ_commit]; exact A.commit word (areach_canon θ hD.1 hr) ha hw hD.2⟩
  sample {h₀ l _} hr ha := by
    by_cases hw : WSc h₀
    · simp only [ite_eq_left hw, cσ_sample]
      exact A.sample (canon (h₀ ++ l)) (areach_canon θ hw hr) ha (snapOK_canon θ _)
    · simp only [ite_eq_right hw]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query {h₀ l _ _ _ _} hr ha hans := by
    by_cases hw : WSc h₀
    · simp only [ite_eq_left hw, cσ_query]
      exact A.query (areach_canon θ hw hr) ha (ansOK_canon (wsc_reach hw hr) _ hans)
    · simp only [ite_eq_right hw, le_refl]
  moveEnd {h₀ _ _} hr ha hm hD := by
    by_cases hw : WSc h₀
    · rw [ite_eq_left hw]; exact A.moveEnd (areach_canon θ hw hr) ha hm fun h ↦ hD ⟨hw, h⟩
    · rw [ite_eq_right hw]
  retEnd {h₀ _ _} hr ha hD := by
    by_cases hw : WSc h₀
    · rw [ite_eq_left hw]; exact A.retEnd (areach_canon θ hw hr) ha fun h ↦ hD ⟨hw, h⟩
    · rw [ite_eq_right hw]
  retDoom _ _ _ := by simp
  post hr ha hD := A.post (areach_canon θ hD.1 hr) ha hD.2
  bound {h₀ l} hr hne hm hD := by
    rw [ite_eq_left hD.1]
    have hc : cσ h₀ l = [] := cσ_endsMove h₀ hne hm
    have hr' := areach_canon θ hD.1 hr
    rw [hc] at hr'
    have hb := A.bound hr' hne hm (hc ▸ hD.2)
    rw [hc]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))).trans hb

/-- **Adaptive family ⇒ non-adaptive, at the same escape** (the zero-budget member, `mchgX_zero`). -/
noncomputable def ofASpecFam {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {ε : ℝ≥0∞} (A : ASpecFam p Pre Post ε) (hPre : ∀ h, Pre h → WSc h) :
    Spec p Pre Post ε 0 0 :=
  ofASpecAt ((A.S fun _ ↦ (0, 0)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) (by rw [mchgX_zero, add_zero])) hPre

/-- **Whole programs**: from the empty history, the adaptive family gives the non-adaptive specification. -/
noncomputable def ofASpecFamNil {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop} {ε : ℝ≥0∞}
    (A : ASpecFam p (fun h ↦ h = []) Post ε) : Spec p (fun h ↦ h = []) Post ε 0 0 :=
  ofASpecFam A fun _ hh ↦ hh ▸ wsc_nil

end LeanVM.Protocol.Compile.Spec

namespace Lvm6.Whir.Conv

open LeanVM.Protocol.Compile

/-- Control (`WSc` is not trivial): a history whose one commitment has a row of the wrong width. -/
theorem not_wsc_bad : ¬ WSc [Ev.commit 0 1 fun _ ↦ []] := fun h ↦ by
  have := h (0, 1, fun _ ↦ []) (by simp [commits]) 0
  simp at this

/-- Control (`WSc` holds on well-shaped commitments). -/
theorem wsc_good : WSc [Ev.commit 0 0 fun _ ↦ []] := fun c hc p ↦ by
  simp [commits] at hc; subst hc; rfl

end Lvm6.Whir.Conv


end

-- ===== module SeamTop =====
section



section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal

/-- `RGB` with the opening's good history `G` in place of `GWB`. -/
def RGBG (G : StackClaim6 → List Ev → Prop) (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    G cl h

/-- Control: at the leader's opening the generalized program is the leader's. -/
theorem progW_whirPB : progW whirPB = prog := rfl

/-- Control: at the leader's good history the generalized post is the leader's. -/
theorem RGBG_GWB : RGBG GWB = RGB := rfl

private def firstTreeW (h : List Ev) : Prop :=
  ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)

private theorem firstTreeW_append {h₀ l : List Ev} (hl : commits l = []) (h : firstTreeW h₀) : firstTreeW (h₀ ++ l) := by
  obtain ⟨wd0, Wc, hc⟩ := h
  refine ⟨wd0, Wc, ?_⟩
  rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc

private noncomputable def liftFollowsW {α : Type} {p : VerifierProgram α} {os : List Op}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ℝ≥0∞}
    (hF : Follows p os) (ho : noOpnB os = true) (S : Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S

private noncomputable def commitPinnedW :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        firstTreeW h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ firstTreeW h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W, b, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64, W, ?_⟩
    simp [VerifierProgram.commits_app, hp, commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl


open Classical in
noncomputable def doomAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ JTB c0 c1 h ∧ firstTreeW h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn :=
  ((liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((phaseSpec Ti hok hlay hc x y c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦
  if hm : maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTreeW h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]; exact hj.2.1,
              firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (hDm cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

abbrev SeamGoodMA (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop) : Prop :=
  ∀ cl : StackClaim6, Lvm6.Whir.MA 22 (Lvm6.Subfield32.Deployed.w₀B cl).2 →
    Nonempty (ASpecFam (Pw cl)
      (fun h ↦ (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc))
      (fun b h ↦ b = true → G cl h) Params17BS.εIB_enn)

open Classical in
noncomputable def foundAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hGd : SeamGoodMA Pw G) (Ti : TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6)
    (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
      (fun b h ↦ b = true → found Ti x h ∧ RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).bind' fun o ↦
  if hm : maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
          fun h₀ l hr hj ↦ ⟨foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        ((hGd cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.frameAll
          (fun h ↦ found Ti x h ∧ cl.Multiaffine 22 ∧
            ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
          fun h₀ l h ↦ ⟨found_append l h.1, h.2.1, fun q hq hcl ↦ by
            rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
            exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
          (fun _ hp ↦ ⟨⟨hp.2.1.2.1, hp.2.2⟩, hp.2.1.1, hp.1.1, fun q hq hcl ↦
            (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
          (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl

noncomputable def restAdaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (hGd : SeamGoodMA Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (x : Hdr) (y : E2) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1)
      (fun h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ firstTreeW h ∧ TiedB c0 c1 h)
      (fun b h ↦ b = true → found Ti x h ∧ RGBG G h) Params17BS.εIB_enn := by
  classical
  refine (ASpecFam.exPre (ι := Bool) (Pre := casePre (fun h ↦ foundT Ti x c0 c1 h ∧ firstTreeW h)
    (fun h ↦ JTB c0 c1 h ∧ firstTreeW h ∧ Doomed IDBc.cands (eligibleStack Ti x y) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomAdaptiveW Pw hDm Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun _ _ hb ht ↦ by simp [hb] at ht) le_rfl
    · exact foundAdaptiveW Pw G hGd Ti x y c0 c1 h0 h1
  · by_cases hf : found Ti x h
    · exact ⟨true,⟨hf,hp.2.1,hp.2.2.2⟩,hp.2.2.1⟩
    · exact ⟨false,⟨hp.1,hp.2.1,hp.2.2.2⟩,hp.2.2.1,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩

open Classical in
noncomputable def adaptiveW (Pw : StackClaim6 → VerifierProgram Bool) (G : StackClaim6 → List Ev → Prop)
    (hDm : Lvm6.Whir.PQ.SeamDoom Pw) (hGd : SeamGoodMA Pw G) (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : PhB.ComRegOk Ti)
    (bytes : List UInt8) :
    ASpecFam (progW Pw Ti bytes) (fun h ↦ h = [])
      (fun b h ↦ b = true → found Ti (hdrView P17B bytes) h ∧ RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW Ty.fp_e2Read.follows rfl
    ((e2ReadSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
      (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)).bind' fun y ↦
  (liftFollowsW commitB_follows commitNoOpen
    ((commitPinnedW.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) commitB_ma.ret).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl)).bind' fun c ↦
  if hm : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
    (restAdaptiveW Pw G hDm hGd Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl



end Lvm6.KBB.Four
end

-- ===== module PQCert =====
section

/-!
# H-PQ2 integration (CN-INT): the generic top-level certificate

`certifiedPQG` is `CombinedCert.certifiedCompactG` abstracted over the shape-B verifier `VS`, the extractor's
decoder `decB`, the good-history predicate `G` (leader: `RGB`) and the submission `S`; the shape-B replay and
descent (the format/front/twin/extractor layers, `descendsBC` in the leader) is the named obligation `ReplayB`.
`certifiedCompact_ofPQG` re-derives the leader's certificate from it (non-vacuity control).
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.Whir.PQ.Int.Top

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
theorem extractB_PQ (VS : SProg) (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h) :
    Rel (accV (VScU3 VS) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, y, hS, hKids⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact KBB.Four.node hB VS vk c hc hvk hb hS hKids

private theorem εIB_add_εL6_lt_one' : Params17BS.εIB + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB, εL6]
  norm_num

private theorem εIB_lt_one' : Params17BS.εIB < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB]
  norm_num


set_option maxRecDepth 4000 in
/-- Abstracted over `P` so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactPQ (VS : SProg) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VS) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one'
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_PQ VS hB vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

set_option maxRecDepth 4000 in
/-- Unified MCHG + P17 knowledge certificate (`KCertMchg`) for the deployed two-shape union scheme. -/
noncomputable def KMcompactPQ (VS : SProg) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpecFam (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCertMchg (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3
      (Rel (accV (VScU3 VS) vk)) :=
  { K0 := K3 hB VS P (ok₂ vk) vk (KBcompactPQ VS G P SI hF hB vk)
    εM := Params17BS.εIB
    εM_lt_one := by rw [← NNReal.coe_lt_coe]; push_cast [Params17BS.εIB]; norm_num
    PostM := fun x b h => b = true →
      Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h
    specM := fun x _ hmx => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hP : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x = P x := by
        show (if isBH x = true then P x else _) = _; rw [hxb]; rfl
      rw [hP]
      exact hSIM x
    extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
    extractM := fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hok0 : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x = true :=
        (Bool.and_eq_true _ _ |>.mp hpre).1
      have hok : ok₂ vk c x = true := by
        change (if isBH x = true then ok₂ vk c x else _) = true at hok0
        rwa [hxb, ite_eq_left rfl] at hok0
      have hE_act : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_act :=
        (Lvm6.BipBridge.SameNQ.found_iff (hdrView P17B x) hsnq).mpr (hpost rfl).1
      exact extractB_PQ VS hB vk hok hE_act
    capOffs := Lvm6.offsF
    capN := Lvm6.capNF
    capOffs_le := Lvm6.offsF_le
    capN_le := by decide
    capsOK := Lvm6.BipBridge.capsOK_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF
    capsMchg := Lvm6.BipBridge.capsMchg_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF }


/-- **The shape-B replay and descent obligation** (for H-PQ2: the format, front, twin and extractor layers): an
accepting run of `VS` on a short proof `π` (with no full-bad log) gives a raw shape-B proof `raw` accepted by the
MCHG verifier of `schemeBU … P`, whose header key `π` carries off the domain, such that every MCHG extraction
`(x, h)` of `raw` whose replayed history `h_rep` is good (`found ∧ G`) is what the extractor `EXU2C … decB`
returns in the domain: the witness `witOfB (hdrView P17B x) (pick6 IDB h)`. -/
def ReplayB (VS : SProg) (decB : XIR) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (hB : V.staticOk6 V.base6 = true) vk L c π, isS π = true → (VS vk c π).runLog L = some true → ¬ FullBad L →
    ∃ raw : Proof, Cert.isB raw = true ∧
      (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true ∧
      (¬ W.InDomW c π L → hdrKey6C π = X.hdrKey6 raw) ∧
      ∀ x h h_rep, ExBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg)
          (fun _ x h => (x, h)) c raw L = some (x, h) →
        SameNQ h h_rep → (Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_rep ∧ G h_rep) → W.InDomW c π L →
        EXU2C (accV (VScU3 VS)) DD decB c π L =
          some (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))

set_option maxRecDepth 4000 in
/-- **Generic end-to-end `CertificateR`** for a two-shape submission `S` whose shape-B verifier is `VS`, whose
extractor's decoder is `decB`, whose shape-B program is `P` with post `found ∧ G`. The leader's
`certifiedCompactG` is the instance `VS = VSBcompact`, `decB = decBOfC frontAllBC descBcC`, `G = RGB`
(`certifiedCompact_ofPQG`); H-PQ2 instantiates it at its own verifier, decoder and `G = RGBG (GWPQ lad)`.

The hypotheses:
* `hS`: `S` is the two-shape submission of `VS` and `decB` (the leader's `submissionCompact_eq`);
* `hComp`, `hSize`: the extractor program computes `EXU2C` and fits `progCap` (`computesU2C`, `sizeU2C`);
* `hqVS`, `VS_off`: `VS`'s query bound and its off-guard value (`queries_VSBcompact`, `VSBcompact_off`);
* `hSIB`, `hSIBM`: the non-adaptive and adaptive specs of `P` (`SIB`, `SIBMchg`; for H-PQ2 `chainW`/`adaptiveW`);
* `hF`, `hProgAll`: `P` follows the leader's schedule and meets MCHG's program conditions;
* `hRepB`: the shape-B replay and descent (`ReplayB`; the leader's is `repB_leader`). -/
theorem certifiedPQG (S : Submission) (VS : SProg) (decB : XIR) (G : List Ev → Prop)
    (P : List UInt8 → VerifierProgram Bool)
    (hS : S = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp : Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize : (extXU2C DD decB).body.size ≤ progCap)
    (hqVS : ∀ H vk c π, ((VS vk c π).queries H).length ≤ qVlvm)
    (VS_off : ¬ V.guard6 = true → VS = W.VSoff)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIBM : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpecFam (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ G h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hProgAll : ∀ (hB : V.staticOk6 V.base6 = true) vk,
      MchgProgOK (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3)
    (hRepB : ReplayB VS decB G P) :
    CertificateR XB.declared6B S := by
  rw [hS]
  set EX := EXU2C (accV (VScU3 VS)) DD decB
  set extX := extXU2C DD decB
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VS vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VS hqVS H vk c π
  have hc : Computes extX EX XB.fuel6B := hComp
  have hsz : extX.body.size ≤ progCap := hSize
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU2C _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · by_cases hg : V.guard6 = true
    · set KBc := KBcompactPQ VS G P (hSIB hg) hF hg vk
      set KM := KMcompactPQ VS G P (hSIB hg) (hSIBM hg) hF hg vk
      have hε : εFSMchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold εFSMchg
        have he1 : KM.K0.ε = 0 := by
          show max (K0 hg VS vk).ε KBc.ε = 0
          rw [K0_ε_eq hg VS vk, show KBc.ε = 0 from rfl, max_self]
        have he2 : KM.K0.εB = Params17BS.εIB := by
          show max (K0 hg VS vk).εB KBc.εB = _
          rw [K0_εB_eq hg VS vk, show KBc.εB = Params17BS.εIB + 0 from rfl,
            add_zero, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast [εI6, Params17BS.εIB]; norm_num)]
          exact add_zero _
        have heM : KM.εM = Params17BS.εIB := rfl
        rw [he1, he2, heM, zero_add, max_self]
        refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
        rw [← NNReal.coe_le_coe]
        push_cast [Params17BS.εIB, fullBadCount]
        norm_num
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      have hNoFS := noMerkleFS_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      have hProg := hProgAll hg vk
      have hTag0 := commitsTagOK0_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
      change KS (Rel ((submissionOf (VScU3 VS) EX extX).acc vk))
        (Vwith (VScU3 VS) vk) EX
        (submissionOf (VScU3 VS) EX extX).ε
        qVlvm
      rw [submissionOf_acc, submissionOf_ε]
      refine ks_of_kcert_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hε
        (fun H c π => V_queries_le (VScU3 VS) H (hq H) vk c π) ?_
      intro L c π _ hoff hμ hacc
      obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VS) vk c π hS hacc
        exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
      · rw [V_S (VScU3 VS) vk c π hS] at hacc
        cases hb : isB π
        · rw [VScU3_not_isB VS vk c π hb] at hacc
          obtain ⟨hszπ, haccP17⟩ := VSc6_replays hg vk c π L hacc
          let raw := π.extract 0 rawBytes
          have hbRaw : isB raw = false := by
            have h7 : 7 < rawBytes := by decide
            have h7π : 7 < π.size := by rw [hszπ]; decide
            have h7ex : 7 < (π.data.extract 0 rawBytes).size := by
              rw [Array.size_extract]
              change 7 < min rawBytes π.size - 0
              omega
            unfold isB at hb ⊢
            rw [show raw.data = π.data.extract 0 rawBytes from ByteArray.data_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7ex, Option.getD_some,
              Array.getElem_extract]
            simp only [Nat.zero_add]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7π, Option.getD_some] at hb
            exact hb
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) c raw hbRaw]
            exact haccP17
          obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hbRaw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = false := by
            rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, isBH_take raw 824 (by norm_num)]
            exact hbRaw
          have hmx : mode3 x = .tag228 := by simp [mode3, hxb]
          rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
          · have hok3 : (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)).ok c x = true :=
              (Bool.and_eq_true _ _ |>.mp hpre).1
            have hR : Rel (accV (VScU3 VS) vk) c (KM.K0.ext c x h) :=
              KM.K0.extract hok3 hr ha hBd hBp hDp
            rw [show KM.K0 = K3 hg VS P (ok₂ vk) vk KBc from rfl,
                K3_ext_off hg VS P (ok₂ vk) vk KBc c x h hxb] at hR
            by_cases hD : W.InDomW c π L
            · have hG : X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h := by
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).Reachable h at hr
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).after h = some (.ret true) at ha
                change ¬ (if isBH x = true then _ else (K0 hg VS vk).B x h) at hBd
                rw [hxb] at hr ha hBd
                simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
                have hD0 : (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h := by
                  by_contra hD0; exact hBd (Or.inl hD0)
                exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
                  (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
              obtain ⟨hI, hO, hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
                hszπ hD.2.1 hD.2.2 hfb hp17 hG
              have hEq := ex6F_some_memB (accV (VScU3 VS))
                decB (Whir.I6 P17) hS hszπ hD hp hI hO hH
              exact ⟨ExtSpec6F (Whir.I6 P17) c x h, hEq, hR⟩
            · have hkRaw : X.hdrKey6 raw = vk := hdrKey6_of_ExBip hp
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_fallback hszπ).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L = search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
          · rw [hmx] at hmchg; cases hmchg
        · rw [VScU3_isB VS vk c π hb] at hacc
          obtain ⟨raw, hBraw, haccBU, hkeyB, hdescB⟩ := hRepB hg vk L c π hS hacc hfb
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
            exact haccBU
          obtain ⟨x, h, hpre, hvx, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .mchg)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = true := by
            rw [(exBip_runB _ _ _ _ hp).1, isBH_take raw 824 (by norm_num)]
            exact hBraw
          have hmx : mode3 x = .mchg := by simp [mode3, hxb]
          rcases hcase with ⟨htag, _⟩ | ⟨_, h_rep, hsnq, hpost⟩
          · rw [hmx] at htag; cases htag
          · have hR : Rel (accV (VScU3 VS) vk) c
                (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
              KM.extractM hpre hvx hmx hsnq hpost
            by_cases hD : W.InDomW c π L
            · exact ⟨_, hdescB x h h_rep hp hsnq (hpost rfl) hD, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (exBip_runB _ _ _ _ hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : hdrKey6C π = vk := (hkeyB hD).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L = search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
    · have hoff : VScU3 VS = W.VSoff :=
        Cert.VScU3_off VS hg (VS_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ = 0 from
      submissionOf_δ (VScU3 VS) EX extX]
    exact complete (VScU3 VS) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 VS) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU3 VS) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ = 0 from
        submissionOf_δ (VScU3 VS) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega



end Lvm6.Whir.PQ.Int.Top
end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.Rep
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (ExBip VBip SameNQ)
open Lvm6.XB (HeapHoldsB)
open Lvm6.Cert (VScU3 schemeBU DD)
open Lvm6.Subfield32.Snd (ok₂)

def DescendsPQ (descB : XIR) (G : List Ev → Prop) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (Φ : Phases) (vk : Digest) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h h_rep : List Ev},
    ExBip (schemeBU Φ vk P (ok₂ vk)) (fun _ => .mchg) (fun _ x h => (x, h)) c raw L = some (x, h) →
    SameNQ h h_rep → (Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_rep ∧ G h_rep) →
    SizeBC π.size → expandFront π = some front → FrontMatches front raw → W.InDomW c π L → ¬ FullBad L →
    Inv (preOutBC frontAllBC descB (extractorInput c π L)).M ∧
      (preOutBC frontAllBC descB (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC descB (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.IDB h)

/-- **The twin replay of a compact shape-B verifier `VS`** for the shape-B program `P`: an accepted proof has a
compact size, expands to a front, and matches a raw proof of size `pzB` that the MCHG replay of `P` accepts. -/
def TwinPQ (VS : SProg) (P : List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof), (VS vk c π).runLog L = some true →
    SizeBC π.size ∧ ∃ front raw : Proof, expandFront π = some front ∧ isS raw = true ∧ Cert.isB raw = true ∧
      raw.size = Lvm6.XB.pzB ∧ FrontMatches front raw ∧
      (VBip (schemeBU Φ vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true

/-- **`ReplayB` from the twin replay and the descent.** -/
theorem repB_of {VS : SProg} {descB : XIR} {G : List Ev → Prop} {P : List UInt8 → VerifierProgram Bool}
    (hT : TwinPQ VS P) (hD : DescendsPQ descB G P) :
    Lvm6.Whir.PQ.Int.Top.ReplayB VS (decBOfC frontAllBC descB) G P := by
  intro hB vk L c π hS hacc hfb
  obtain ⟨hπsz, front, raw, hexp, -, hBraw, -, hFM, haccBU⟩ := hT (V.Φ6 V.base6 hB) L vk c π hacc
  refine ⟨raw, hBraw, haccBU, fun _ ↦ hdrKey6C_eq_of_front hπsz hexp hFM, fun x h h_rep hp hsnq hpost hDom ↦ ?_⟩
  obtain ⟨hI, hO, hH⟩ := hD (V.Φ6 V.base6 hB) vk hp hsnq hpost hπsz hexp hFM hDom hfb
  have hTape := hdrTapeBC (c := c) (L := L) hπsz hexp hFM (Lvm6.BipBridge.exBip_runB _ _ _ _ hp).1
  exact extEqBC_tape (accV (VScU3 VS)) DD (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz
    hDom hI hO hH


end Lvm6.Whir.PQ.Rep
end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.VS

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD VScU3)

/-- **The H-PQ2 shape-B decoder** with descent `descB` (the leader's `decBOfC frontAllBC descBcC` with the
descent a parameter; H-PQ2's is CN-REP's `descPQB`): the compact front, the descent, the node output. -/
def decBPQ (descB : XIR) : XIR := decBOfC frontAllBC descB

/-- Control: at the leader's descent it is the leader's decoder. -/
theorem decBPQ_leader : decBPQ Lvm6.Subfield32.Desc.descBcC = decBOfC frontAllBC Lvm6.CombinedCert.descBcC := rfl

/-- **The decoder's obligations** (the leader's `decOkBC_main`, its descent a parameter): well-formed,
in bounds, within the cost and output caps, for every descent meeting `XB.DescOkGB`. -/
theorem decOkBC_PQ {descB : XIR} (hD : XB.DescOkGB descB) : DecOkBC (decBPQ descB) where
  wf := by unfold decBPQ; exact ⟨wf_frontAllBC, hD.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
    obtain ⟨hMc, hzc, -, -, hFlag⟩ := sizeCheckBC_sem I s hInv hπ64 hI4
    have hMemC : XB.mem6B + mpwX * (extractorInput c π L).length ≤ (semXIR I sizeCheckBC s).M.size := by
      rw [hzc]; exact hMem
    have hbFront : BoundsOk I (extractorInput c π L).length frontAllBC s := by
      rw [frontAllBC, boundsOk_seq]
      refine ⟨boundsOk_of_noLoopT' noLoop_sizeCheckBC _, ?_⟩
      rw [boundsOk_ite]
      generalize semXIR I sizeCheckBC s = sC at hMc hMemC hFlag ⊢
      by_cases hsz : isSizeBC π.size = true
      · have hFlag' : rd sC.M rIsSz ≠ 0 := by rw [hFlag, if_pos hsz]; decide
        rw [if_neg hFlag']
        have hSz : SizeBC π.size := (isSizeBC_iff _).mp hsz
        have hπ7 : π.size + 7 < 2 ^ 64 := by
          have := hSz.2; unfold pzBC shortFrontBytes payloadBytes at this; omega
        have hpL60 : posL π.size ≤ 2 ^ 60 := by
          have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
        have hpLRoom : pLSlot < sC.M.size := by
          have : pLSlot < XB.mem6B := by unfold pLSlot denseBase XB.mem6B; decide
          omega
        obtain ⟨hM0, hz0, -, hPL0⟩ := dynPLIR_sem I sC hMc hpLRoom hπ7 hI4
        have hPL0v : rd (semXIR I dynPLIR sC).M pLSlot = toWord (posL π.size) := by
          simpa using hPL0 pLSlot (by decide)
        let s0 := semXIR I dynPLIR sC
        have hlog := log_le_input c π L
        have hszB : bXB + L.length + L.length ≤ s0.M.size := by
          change bXB + L.length + L.length ≤ (semXIR I dynPLIR sC).M.size
          rw [hz0]; simp only [XB.mem6B, bXB, mpwX] at hMemC ⊢; omega
        obtain ⟨-, hbIdx⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
          (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
          c π L rfl hq ht s0 hM0 hszB hPL0v
        let s1 := semXIR I (idxIR4TDyn bXB pLSlot) s0
        have hM1 : Inv s1.M := inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
        have hz1 : s1.M.size = sC.M.size := (size_sem ..).trans hz0
        let s2 := semXIR I recoverPrefixB s1
        have hM2 : Inv s2.M := inv_sem I wf_recoverPrefixB hM1
        have hz2 : s2.M.size = sC.M.size := (size_sem ..).trans hz1
        obtain ⟨hM3, hz3, -, hPL3⟩ := dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
        let s3 := semXIR I dynPLIR s2
        have hPL3v : rd s3.M pLSlot = toWord (posL π.size) := by simpa [s3] using hPL3 pLSlot (by decide)
        let s4 := semXIR I resetDenseB s3
        have hM4 : Inv s4.M := inv_sem I wf_resetDenseB hM3
        have hsz4 : chEnd ≤ s4.M.size := by
          have : chEnd ≤ XB.mem6B := by decide
          have hz4 : s4.M.size = sC.M.size := (size_sem ..).trans (hz3.trans hz2)
          rw [hz4]; exact this.trans ((Nat.le_add_right _ _).trans hMemC)
        have hPL4 : rd s4.M pLSlot = toWord (posL π.size) :=
          (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
        have hmodel := virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
        have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
        have hcb := bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
        rw [frontBodyBC]
        exact ⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
          boundsOk_of_noLoopT' noLoop_dynPLIR _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
          hcb, boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩
      · rw [if_pos (by rw [hFlag, if_neg hsz])]; trivial
    rw [decBPQ, decBOfC]
    exact ⟨hbFront,
      boundsOk_of_noLoopT' hD.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    have hd := hD.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBPQ descB) t =
        cost frontAllBC t + (cost descB t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 36 = 281406257233920 := by norm_num
    rw [h48]
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost descB t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBC t = 0 := outs_frontAllBC t
    simp only [decBPQ, decBOfC, outs, h0, hD.outs, outCap]
    omega


/-- The decoder's size, for a descent of size at most `512000` (the leader's `sizeIR_decBC`). -/
theorem sizeIR_decBPQ {descB : XIR} (hs : sizeIR descB ≤ 512000) : sizeIR (decBPQ descB) ≤ 722002 := by
  have h1 := sizeIR_frontAllBC
  have h3 := Lvm6.CombinedCert.sizeIR_nodeOutIRBC_tight
  rw [decBPQ, decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBC = a at h1 ⊢
  generalize sizeIR descB = b at hs ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

/-- **hSize**: the extractor program fits `progCap` (the leader's `sizeU2C`). -/
theorem sizePQ {descB : XIR} (hs : sizeIR descB ≤ 512000) :
    (extXU2C DD (decBPQ descB)).body.size ≤ progCap := by
  refine sizeU2C_gen ?_
  have h1 := Lvm6.CombinedCert.sizeIR_dec6F_DD_tight
  have h5 := sizeIR_decBPQ hs
  generalize sizeIR (dec6F DD) = a at h1 ⊢
  generalize sizeIR (decBPQ descB) = decb at h5 ⊢
  omega

/-- **hComp**: the extractor program computes `EXU2C A DD decB`, for every acceptance `A` (the leader's
`computesU2C`). -/
theorem computesPQ {descB : XIR} (hD : XB.DescOkGB descB) (A : Digest → Digest → Signed → Bool) :
    Computes (extXU2C DD (decBPQ descB)) (EXU2C A DD (decBPQ descB)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU2C X.descOk6_FDep (decOkBC_PQ hD) c π L h1 h2 h3
  have hwf := wf_extIRU2C (wf_dec6F X.descOk6_FDep) (decOkBC_PQ hD).wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU2C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU2C, if_neg hS, ← edenU2C_W _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

/-! ## The submission -/

/-- **The H-PQ2 two-shape submission** of a shape-B verifier `VS` and decoder `decB` (the leader's
`submissionCompact`, with the same fast verifier field `VTw.VwithS`). -/
def submissionPQ (VS : SProg) (decB : XIR) : Submission :=
  { XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB) with
    V := VTw.VwithS (VScU3 VS) }

/-- **hS**: the submission is `XB.submissionOfB` of `VS` and `decB`. -/
theorem submissionPQ_eq (VS : SProg) (decB : XIR) :
    submissionPQ VS decB = XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB) := by
  simp only [submissionPQ, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

end Lvm6.Whir.PQ.VS
end

section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 32000
namespace Lvm6.StepH.Seam
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.Nb Lvm6 Lvm6.Whir Lvm6.Whir.PQ
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm6.Subfield32.Deployed
open Lvm6.Subfield32.Fast.StepH
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm.Replay Lvm.E2V Lvm6.KBB.Four Lvm6.Whir.PQ.CNPD

private def hop : List Op := [.rd, .rd] ++ (.rd :: List.replicate 1 .smp)

private theorem fpRounds : ∀ (k : ℕ) (st : E2 × List E2),
    Follows (roundsD k st) (List.replicate k hop).flatten
  | 0, _ => rfl
  | k + 1, st => by
    rw [List.replicate_succ, List.flatten_cons]
    have hr : Follows (roundD st) hop :=
      Follows.bind' (follows_readFs 2) fun _ => Follows.bind' (o₂ := []) (follows_grpT _ _) fun _ => rfl
    exact Follows.bind' hr fun st' => fpRounds k st'

private theorem fpDraws : ∀ k, Follows (drawsE2 k) (List.replicate k .smp)
  | 0 => rfl
  | k+1 => by
    rw [drawsE2, List.replicate_succ, ← List.append_nil (List.replicate k Op.smp)]
    exact Follows.bind' (p := VerifierProgram.sampleChallenge >>= fun c => pure (e2OfE c))
      (f := fun x => drawsE2 k >>= fun xs => pure (x :: xs))
      (o₁ := [.smp]) (o₂ := List.replicate k .smp ++ []) ⟨rfl, fun _ => rfl⟩ fun x =>
      Follows.bind' (f := fun xs => pure (x :: xs)) (o₂ := []) (fpDraws k) fun _ => rfl

private def opsI : List Op :=
  (List.replicate 17 hop).flatten ++ (List.replicate 35 .rd ++ ([] ++
    ((.rd :: List.replicate 1 .smp) ++ ([] ++ (List.replicate 15 .rd ++ ([] ++ []))))))
private def opsT : List Op :=
  (.rd :: List.replicate 168 .smp) ++ (List.replicate 273 .rd ++ ([.smp] ++
    ((.rd :: List.replicate 2 .smp) ++ ([.opn 1] ++ []))))
private def opsF : List Op := [.rd] ++ ([] ++ (opsI ++ opsT))
private def opsS : List Op :=
  [.rd] ++ ([.cap 22 64] ++ (List.replicate 304 .smp ++ ([] ++ (List.replicate 152 .rd ++
    ([.smp] ++ ((.rd :: List.replicate 6 .smp) ++ ([.opn 0] ++ opsF)))))))
private def opsC : List Op :=
  (List.replicate 10 hop).flatten ++ (List.replicate 64 .rd ++ ([] ++
    ((.rd :: List.replicate 20 .smp) ++ ([] ++ opsS))))
private def opsH : List Op :=
  (List.replicate 6 roundOps).flatten ++ (List.replicate 6 .rd ++
    ((.rd :: List.replicate 8 .smp) ++ ([] ++ (List.replicate 32 .rd ++ opsC))))

private theorem fpInner (w : Subfield32.Deployed.WtE.Wt (0 + 5)) (σ : E2) (s : Fin 304 → E2) (v : List E2) :
    Follows ((TermP1.V2 bFmt).inner w σ s v) opsI := by
  change Follows (TermP1.innerD w σ s v) opsI
  unfold TermP1.innerD opsI
  exact Follows.bind' (fpRounds _ _) fun _ => Follows.bind' (follows_readFs _) fun _ =>
    Follows.bind' (follows_require _) fun _ => Follows.bind' (follows_grpT _ _) fun _ =>
    Follows.bind' (follows_require _) fun _ => Follows.bind' (follows_readFs _) fun _ =>
    Follows.bind' (follows_require _) fun _ => rfl

private theorem fpTerm (s : Fin 304 → E2) (v : List E2) (b : CNPD.OutD) :
    Follows (termPQ chalE2T (TermP1.V2 bFmt) s v b) opsT := by
  unfold termPQ opsT
  exact Follows.bind' (follows_grpT _ _) fun _ => Follows.bind' (follows_readFs _) fun _ =>
    Follows.bind' ⟨rfl, fun _ => rfl⟩ fun _ => Follows.bind' (follows_grpT _ _) fun _ =>
    Follows.bind' ⟨rfl, fun _ => rfl⟩ fun _ => follows_ite (fun _ => rfl) (fun _ => trivial)

private theorem fpFinish (chi pins h r zs qv sv v values) :
    Follows (finishP chi pins h r zs qv sv v values) opsF := by
  unfold finishP opsF finPQP
  exact Follows.bind' Ty.fp_e2Read.follows fun _ => Follows.bind' (follows_require _) fun _ =>
    Follows.bind' (fpInner _ _ _ _) fun _ => fpTerm _ _ _

private theorem fpSample (rs hi chi pins h r zs) :
    Follows (sampleP rs hi chi pins h r zs) opsS := by
  unfold sampleP afterP opsS
  exact Follows.bind' ⟨rfl, fun _ => rfl⟩ fun _ => Follows.bind' ⟨rfl, rfl⟩ fun _ =>
    Follows.bind' (fpDraws _) fun _ => Follows.bind' (follows_require _) fun _ =>
    Follows.bind' (Ty.fp_e2Reads _).follows fun _ => Follows.bind' ⟨rfl, fun _ => rfl⟩ fun _ =>
    Follows.bind' (follows_grpT _ _) fun _ => Follows.bind' ⟨rfl, fun _ => rfl⟩ fun _ =>
    fpFinish _ _ _ _ _ _ _ _ _

private theorem fpSC (f v rs hi chi pins) : Follows (scP f v rs hi chi pins) opsC := by
  unfold scP opsC
  exact Follows.bind' (fpRounds _ _) fun _ => Follows.bind' (Ty.fp_e2Reads _).follows fun _ =>
    Follows.bind' (follows_require _) fun _ => Follows.bind' (follows_grpT _ _) fun _ =>
    Follows.bind' (follows_require _) fun _ => fpSample _ _ _ _ _ _ _

private theorem opsOpen_eq : opsOf (levsB P17B) (openPartB P17B) = opsH := by decide +kernel

theorem follows_whirStepH (cl : StackClaim6) :
    Follows (whirStepH cl) (opsOf (levsB P17B) (openPartB P17B)) := by
  rw [opsOpen_eq]
  unfold whirStepH opsH
  exact Follows.bind' (follows_roundsPT _ _) fun _ => Follows.bind' (Ty.fp_e2Reads _).follows fun _ =>
    Follows.bind' (follows_grpT _ _) fun _ => Follows.bind' (follows_require _) fun _ =>
    Follows.bind' (Ty.fp_e2Reads _).follows fun _ => fpSC _ _ _ _ _ _

theorem follows_progStepH (x : List UInt8) :
    Lvm6.Follows (Lvm6.KBB.Four.progW whirStepH Lvm6.V.base6.Ti x)
      (Lvm6.opsOf (Lvm6.levsB Lvm6.P17B) (Lvm6.sched6B Lvm6.P17B)) := by
  rw [Lvm6.KBB.Four.scheduleParts]
  unfold progW restW
  exact Follows.bind' Ty.fp_e2Read.follows fun _ => Follows.bind' commitB_follows fun _ =>
    Follows.bind' (phaseFollows _ _ _ _) fun _ => Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl =>
      follows_whirStepH cl

theorem noGrind_whirStepH (cl : StackClaim6) : (whirStepH cl).NoGrind :=
  (follows_whirStepH cl).noGrind

theorem mchgProgOK_stepH (hB : Lvm6.V.staticOk6 Lvm6.V.base6 = true) (vk : Digest) :
    Lvm.Bip.MchgProgOK (Lvm6.Cert.scheme3 (Lvm6.V.Φ6 Lvm6.V.base6 hB) vk
      (Lvm6.KBB.Four.progW whirStepH Lvm6.V.base6.Ti) (Lvm6.Subfield32.Snd.ok₂ vk))
      Lvm6.BipBridge.mode3 :=
  BipBridge.mchgProgOK_scheme3G (V.Φ6 V.base6 hB) vk _ (Subfield32.Snd.ok₂ vk)
    follows_progStepH fun x => BipBridge.progW_subOK _ whirStepH_mchgSubOK x

open Lvm6.XB (tPB)
private structure HQ {α : Type} (p : VerifierProgram α) : Prop where
  q : QLen tPB p

private theorem qb {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : HQ p) (hf : ∀ a, HQ (f a)) : HQ (p >>= f) :=
  ⟨QLen.bind' hp.q (fun a => (hf a).q)⟩


private theorem qReq (p : Prop) [Decidable p] : QLen tPB (VerifierProgram.require p) := by
  unfold VerifierProgram.require
  split <;> trivial

private theorem noI : noOpnB opsI = true := by decide +kernel
private theorem noC : noOpnB (List.replicate 10 hop).flatten = true := by decide +kernel

private theorem qReads (n : ℕ) : HQ (e2Reads n) :=
  ⟨qlen_of_follows (Ty.fp_e2Reads n).follows (noOpn_rep _ _ fun _ h => by cases h)⟩
private theorem qDraws (n : ℕ) : HQ (drawsE2 n) :=
  ⟨qlen_of_follows (fpDraws n) (noOpn_rep _ _ fun _ h => by cases h)⟩
private theorem qReadFs (n : ℕ) : HQ (readFs chalE2T.toChalIface n) :=
  ⟨qlen_of_follows (follows_readFs n) (noOpn_rep _ _ fun _ h => by cases h)⟩
private theorem qTQ (ps : List ℕ) (hp : ps.length = tPB 1) :
    QLen tPB (VerifierProgram.queryOpenings 1 ps) := ⟨hp, fun _ => trivial⟩
private theorem qSQ (ps : List ℕ) (hp : ps.length = tPB 0) :
    QLen tPB (VerifierProgram.queryOpenings 0 ps) := ⟨hp, fun _ => trivial⟩

private theorem qTerm (s : Fin 304 → E2) (v : List E2) (b : CNPD.OutD) :
    HQ (termPQ chalE2T (TermP1.V2 bFmt) s v b) := by
  unfold termPQ
  exact qb ⟨qlen_of_follows (follows_grpT _ 167) (noOpn_grp _)⟩ fun _ =>
    qb (qReadFs _) fun _ =>
    qb ⟨qlenOf (show Follows chalE2.sep [Op.smp] from ⟨rfl, fun _ => rfl⟩) rfl⟩ fun _ =>
    qb ⟨qlen_of_follows (follows_grpT _ 1) (noOpn_grp _)⟩ fun _ =>
    qb ⟨qTQ _ (List.length_ofFn.trans rfl)⟩ fun _ =>
    ⟨qlen_ite (fun _ => trivial) fun _ => trivial⟩

private theorem qFinish (chi pins h r zs qv sv v values) :
    HQ (finishP chi pins h r zs qv sv v values) := by
  unfold finishP finPQP
  exact qb ⟨qlenOf Ty.fp_e2Read.follows rfl⟩ fun _ => qb ⟨qReq _⟩ fun _ =>
    qb ⟨qlenOf (fpInner _ _ _ _) noI⟩ fun _ => qTerm _ _ _

private theorem qSample (rs hi chi pins h r zs) :
    HQ (sampleP rs hi chi pins h r zs) := by
  unfold sampleP afterP
  exact qb ⟨show QLen tPB VerifierProgram.readScalar from fun _ => trivial⟩ fun _ =>
    qb ⟨show QLen tPB (VerifierProgram.readCommitment 22 64) from trivial⟩ fun _ =>
    qb (qDraws 304) fun _ => qb ⟨qReq _⟩ fun _ =>
    qb (qReads 152) fun _ =>
    qb ⟨qlenOf (show Follows chalE2.sep [Op.smp] from ⟨rfl, fun _ => rfl⟩) rfl⟩ fun _ =>
    qb ⟨qlen_of_follows (follows_grpT _ 5) (noOpn_grp _)⟩ fun _ =>
    qb ⟨qSQ _ (List.length_ofFn.trans rfl)⟩ fun _ =>
    qFinish _ _ _ _ _ _ _ _ _

private theorem qWhir (cl : StackClaim6) : HQ (whirStepH cl) := by
  unfold whirStepH scP
  exact qb ⟨qlen_of_follows (follows_roundsPT _ 6) (noOpn_rounds _)⟩ fun _ =>
    qb (qReads 6) fun _ =>
    qb ⟨qlen_of_follows (follows_grpT _ 7) (noOpn_grp _)⟩ fun _ => qb ⟨qReq _⟩ fun _ =>
    qb (qReads 32) fun _ =>
    qb ⟨qlenOf (fpRounds 10 _) noC⟩ fun _ =>
    qb (qReads 64) fun _ =>
    qb ⟨qReq _⟩ fun _ => qb ⟨qlen_of_follows (follows_grpT _ 19) (noOpn_grp _)⟩ fun _ =>
    qb ⟨qReq _⟩ fun _ => qSample _ _ _ _ _ _ _

theorem qlen_progStepH (x : List UInt8) :
    Lvm6.QLen Lvm6.XB.tPB (Lvm6.KBB.Four.progW whirStepH Lvm6.V.base6.Ti x) := by
  refine HQ.q ?_
  unfold progW restW
  exact qb ⟨qlenOf Ty.fp_e2Read.follows rfl⟩ fun _ =>
    qb ⟨qlen_commitB⟩ fun _ => qb ⟨qlenPhase _ _ _⟩ fun _ =>
    qb ⟨qlen_ringB _ _⟩ fun cl => qWhir cl
open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)
-- 2. Canonical 64-column BF64 table of a level-1 RepT 549 Tc (readT D P)
noncomputable def gColsOf (Tc : Lvm6.Subfield32.X.CT E2 (0 + 5)) (q c : ℕ) : K :=
  if q < 64 then
    Lvm6.X.basisE2.coord ⟨q % 2, Nat.mod_lt _ (by decide)⟩
      (Tc (fun j => (q / 2).testBit j) c)
  else 0

-- 3. Good-history predicate (arbitrary N₀; extractor descent supplies N₀ = 641 from front_histB_mchg)
def GStepH (cl : Lvm6.StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀ : ℕ,
    (commits (h.take N₀)).length = 1 ∧
    (whirStepH cl).after (h.drop N₀) = some (.ret true) ∧
    ∃ (a : Lvm6.StepH.Fill.Args)
      (w : Subfield32.Deployed.WtE.Wt (0 + 5)) (σt : E2) (bo : CNPD.OutD) (γv rv : List E2),
      a.cs = commits h ∧
      (N₀ = 641 → Lvm6.StepH.Fill.AtLog h a) ∧
      GoodRs (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) (fun s => (midB0L.par s).A) (2 ^ 16 - 1 + 6) 6 1
        a.rs0 (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (commits h)) (Subfield32.Deployed.WtE.den (w₀B cl)) cl.2 ∧
      RunFinPQ (TermP1.V2 bFmt) w σt a.ss a.vv a.l2 bo γv rv ∧
      (TermP1.V2 bFmt).N.Θ ≤
        (agreeSet (TermP1.V2 bFmt).N.dom ((TermP1.V2 bFmt).N.Resp rv)
          ((TermP1.V2 bFmt).N.qw (BLD.wordOf a.cs) a.ss a.vv bo (gv γv))).card ∧
      (∀ S, S ⊆ agreeSet (TermP1.V2 bFmt).N.dom ((TermP1.V2 bFmt).N.Resp rv)
            ((TermP1.V2 bFmt).N.qw (BLD.wordOf a.cs) a.ss a.vv bo (gv γv)) →
        S.card = (TermP1.V2 bFmt).N.Θ →
        ∃ D P,
          D.Monic ∧
          PinBounds (TermP1.V2 bFmt).N.dc (TermP1.V2 bFmt).N.r₀ D P ∧
          (∃ χ ∈ (TermP1.V2 bFmt).N.ker (BLD.wordOf a.cs) a.ss a.vv bo (gv γv) S, χ ≠ 0) ∧
          (∀ χ ∈ (TermP1.V2 bFmt).N.ker (BLD.wordOf a.cs) a.ss a.vv bo (gv γv) S, IsMul χ D P) ∧
          ∀ Tc : Lvm6.Subfield32.X.CT E2 (0 + 5),
            Lvm6.Subfield32.X.RepT 549 Tc (readT D P) →
            let f6 : ℕ → E2 := fun p =>
              if hp : p < 2 ^ 25 then
                foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 a.rs0 (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 a.cs) lane0 ⟨p, hp⟩
              else 0
            let Zf : ℕ → E2 := fun l => if hl : l < 19 then a.Z ⟨l, hl⟩ else 0
            ∃ (psiP : ℕ → Polynomial K) (cRe cIm : Fin 65536 → K),
              (∀ a' < 4, (psiP a').degree < (8192 : ℕ)) ∧
              (∀ a' < 4, ∀ j < 8192, (psiP a').eval (Lvm6.Subfield32.point j) =
                Lvm6.StepH.IR.psiPointFormula a.zeta a'
                  ((novelX Lvm6.Subfield32.point 1024).eval (Lvm6.Subfield32.point j))
                  (encN Lvm6.Subfield32.point (fun l : Fin 19 => Lvm6.StepH.IR.maskCoeff Zf a' l.val) j)) ∧
              1563868 ≤ ((Finset.range (2 ^ 25)).filter fun p =>
                (∑ a' ∈ Finset.range 4, (psiP a').eval (Lvm6.Subfield32.point p) *
                    Lvm6.StepH.IR.coordE2 (f6 p + Lvm6.StepH.IR.hiEval a.hi0 p) a') =
                  encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec (gColsOf Tc)) p).card ∧
              ((((List.range (2 ^ 25)).filter fun p => decide (
                  (∑ a' ∈ Finset.range 4, (psiP a').eval (Lvm6.Subfield32.point p) *
                      Lvm6.StepH.IR.coordE2 (f6 p + Lvm6.StepH.IR.hiEval a.hi0 p) a') =
                    encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec (gColsOf Tc)) p)).take 1563868).toFinset.filter fun j =>
                  (f6 j + Lvm6.StepH.IR.hiEval a.hi0 j).re ≠ encN Lvm6.Subfield32.point cRe j ∨
                  (f6 j + Lvm6.StepH.IR.hiEval a.hi0 j).im ≠ encN Lvm6.Subfield32.point cIm j).card ≤ 18 ∧
              let Ufull : Tup E2 0 := fun _ =>
                (∑ x : Fin 65536, Polynomial.C (⟨cRe x, cIm x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) +
                  Lvm6.Subfield32.Deployed.highF 16 6 a.hi0
              DegLE (2 ^ 16 - 1 + 6) Ufull ∧
              1500066 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) Ufull
                (foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 a.rs0 (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 a.cs))).card ∧
              foldsW 6 a.rs0 (Subfield32.Deployed.WtE.den (w₀B cl)) Ufull = foldsC 6 a.rs0 cl.2)

end Lvm6.StepH.Seam
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset Lvm.E2V Lvm6
  Lvm6.Params17BS Lvm6.Whir
open scoped ENNReal NNReal

-- The parent tail query potential, with the last draw bounded per possible row assignment.
open Classical in
noncomputable def queryCoreH {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m')
    (i TQ c : ℕ) (hTQ : TQ ≤ 2 ^ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : L.t ≤ (L.kq + 1) * c)
    (hc_eq : mchgDrawC i = c)
    (hpos_eq : L.pos = posE2 h c (L.kq + 1) L.t hc ht)
    (A Lst : ℕ) (hA : 2 ≤ A)
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc))
    (Good : List Ev → List E2 → List (List K) → Prop)
    (hGood_wit : ∀ h₀, Pre h₀ → ∃ S : Finset (Fin (2 ^ h)), S.card ≤ A - 1 ∧
      ∀ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) →
      ∀ (xs : List E2) (rows : List (List K)), xs.length = L.kq + 1 → rows.length = L.t →
        (¬ ∀ r : Fin L.t, rows.getD r.val [] = Wc (qPos L xs r).val → qPos L xs r ∈ S) →
        (Finset.univ.filter fun lam : E2 => ¬ Good h₀ (xs ++ [lam]) rows).card ≤ (L.t + 2) * Lst)
    (Post : List E2 × List (List K) → List Ev → Prop)
    (hPost : ∀ h₀ qv rows l, Pre h₀ → Good h₀ qv rows → commits l = [] →
      Post (qv, rows) (h₀ ++ l))
    (εmax : ENNReal) (heQ : eQry2Tθ L TQ (Lst) A 0 0 ≤ εmax)
    (hX : ∀ x y, eQry2Tθ L TQ (Lst) A x y ≤
      eQry2Tθ L TQ (Lst) A 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) :
    ASpecFam (grp6T TQ (L.kq + 1) >>= fun qv =>
        queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)) >>= fun rows =>
        pure (qv, rows))
      Pre Post εmax := by
  classical
  let done : ℕ → ℕ := fun m => min L.t (m * c)
  let rem : ℕ → ℕ := fun m => L.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let getW : List Ev → Word := fun h₀ =>
    match (commits h₀)[i]? with | some (_, _, Wc) => Wc | none => fun _ => []
  let getS : List Ev → Finset (Fin (2 ^ h)) := fun h₀ =>
    if hp : Pre h₀ then (hGood_wit h₀ hp).choose else ∅
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        getS h₀ ∪ ambigPos h (getW h₀) (σs.getD (r.val / c) (fun _ _ => ∅)) i
  let prodCard : List Ev → List E2 → List Snap → ENNReal := fun h₀ xs σs =>
    ∏ r : Fin (done xs.length),
      (((σs.getD (r.val / c) (fun _ _ => ∅)) i (drawDig h (xs.getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)
  let lamCoef : ENNReal := (((L.t + 2) * Lst : ℕ) : ENNReal) / (Fintype.card E2 : ENNReal)
  let pEff : Amb → ENNReal := fun θ => (((A - 1 + (θ i).1 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let pRow : Amb → ENNReal := fun θ => (((2 ^ h + (θ i).2 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let Φ : Amb → List Ev → List E2 → List Snap → ENNReal := fun θ h₀ xs σs =>
    if xs.length ≤ L.kq + 1 then
      (if okPref h₀ xs σs then pEff θ ^ rem xs.length else 0) +
      prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef
    else
      if ∃ rows, AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows ∧ ¬ Good h₀ xs rows then 1 else 0
  let eQ : Amb → ENNReal := fun θ => eQry2Tθ L TQ (Lst) A (θ i).1 (θ i).2
  have hqPos_eq : ∀ (xs : List E2) (r : Fin L.t),
      qPos L xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := fun xs r => by
    unfold qPos; rw [hpos_eq]; rfl
  have hdone_full : done (L.kq + 1) = L.t := Nat.min_eq_left ht
  have hrem_full : rem (L.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ θ h₀, Pre h₀ → thrP TQ * Φ θ h₀ [] [] ≤ eQ θ := by
    intro θ h₀ hp
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = L.t := by simp [rem, hdone0]
    have hok0 : okPref h₀ [] [] := fun r => absurd r.isLt (by simp [hdone0])
    have hprod0 : prodCard h₀ [] [] = 1 := by
      unfold prodCard
      rw [Finset.prod_eq_one]
      intro r; exact absurd r.isLt (by simp [hdone0])
    simp only [Φ, List.length_nil, Nat.zero_le, ↓reduceIte, hok0, hrem0, hprod0, one_mul]
    simp only [eQ, eQry2Tθ]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    rw [add_comm, mul_comm]
  have hΦstep : ∀ θ h₀ xs σs σ, Pre h₀ → xs.length ≤ L.kq + 1 → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ θ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs σ hp hle hlen hσ
    obtain ⟨wd, Wc, hcom_i⟩ := hcom h₀ hp
    have hgetW : getW h₀ = Wc := by simp [getW, hcom_i]
    have hScard : (getS h₀).card ≤ A - 1 := by simp only [getS, hp, ↓reduceDIte]; exact (hGood_wit h₀ hp).choose_spec.1
    by_cases hlt : xs.length < L.kq + 1
    · -- Position draw `m = xs.length ≤ L.kq`
      set m := xs.length
      have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
      have hle1 : ∀ y : E2, (xs ++ [y]).length ≤ L.kq + 1 := fun y => by rw [hlen_y y]; omega
      have hdm_le : dm m ≤ c := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hdone_add : done (m + 1) = done m + dm m := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hrem_add : rem m = dm m + rem (m + 1) := by
        unfold rem
        have h1 : done (m + 1) ≤ L.t := Nat.min_le_left _ _
        omega
      have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
        intro r hr1 hr2
        have hmul1 : (m + 1) * c = m * c + c := by ring
        have hlt_mc : m * c < L.t := by
          by_contra hge
          have h1 : done m = L.t := Nat.min_eq_left (by omega)
          have h2 : done (m + 1) = L.t := Nat.min_eq_left (by omega)
          omega
        have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
        have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
        have hr_lo : m * c ≤ r := by omega
        have hr_hi : r < m * c + c := by omega
        have hdiv : r / c = m := by
          have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
          rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : r % c = r - m * c := by
          have hda := Nat.div_add_mod r c
          rw [hdiv, Nat.mul_comm c m] at hda; omega
        exact ⟨hdiv, by omega⟩
      have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
          (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
          (σs ++ [σ]).getD (r / c) (fun _ _ => ∅) = σs.getD (r / c) (fun _ _ => ∅) := by
        intro y r hr
        have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
        have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
        have h1 : r / c < xs.length := hrc
        have h2 : r / c < σs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
      have hget_new : ∀ (y : E2),
          (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
        intro y
        have h1 : (xs ++ [y]).getD m 0 = y := by
          rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
        have h2 : (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
          rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
        exact ⟨h1, h2⟩
      have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
          okPref h₀ xs σs ∧ ∀ u : Fin (dm m), drawDig h y u.val ∈ getS h₀ ∪ ambigPos h Wc σ i := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
        unfold okPref
        constructor
        · intro hall
          refine ⟨fun r => ?_, fun u => ?_⟩
          · have hrlt : r.val < done m := r.isLt
            have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
            have h := hall ⟨r.val, hlt'⟩
            have ho := hget_old y r.val hrlt
            simpa only [ho.1, ho.2] using h
          · have hult := u.isLt
            have hlt1 : done m + u.val < done (m + 1) := by omega
            have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
            have h := hall ⟨done m + u.val, hlt'⟩
            obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
            have hmod' : (done m + u.val) % c = u.val := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod', hn.1, hn.2, hgetW] using h
        · rintro ⟨hold, hnew⟩ r
          have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
          by_cases hr : r.val < done m
          · have ho := hget_old y r.val hr
            simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
          · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
            have hu : r.val - done m < dm m := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod, hn.1, hn.2, hgetW] using hnew ⟨r.val - done m, hu⟩
      have hprod_split : ∀ y : E2, prodCard h₀ (xs ++ [y]) (σs ++ [σ]) =
          prodCard h₀ xs σs * ∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal) := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done m + dm m := by rw [hlen_y y, hdone_add]
        unfold prodCard
        have hfin_eq : (∏ r : Fin (done (xs ++ [y]).length),
            ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
              (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) =
            (∏ r : Fin (done m + dm m),
              ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
                (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) := by
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [← hdone_y]; exact r.isLt⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by rw [hdone_y]; exact r.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hfin_eq, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have ho := hget_old y r.val r.isLt
          simp only [Fin.val_castAdd, ho.1, ho.2]
        · refine Finset.prod_congr rfl fun u _ => ?_
          have hult := u.isLt
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) (by omega)
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simp only [Fin.val_natAdd, hdiv, hmod', hn.1, hn.2]
      -- Now evaluate the expectation over `y : E2`
      have hle_xs : xs.length ≤ L.kq + 1 := hle
      simp only [Φ, hle_xs, ↓reduceIte, hle1]
      rw [Finset.sum_add_distrib, mul_add]
      refine add_le_add ?_ ?_
      · -- Term 1: `okPref` indicator
        by_cases hok : okPref h₀ xs σs
        · simp only [hok, ↓reduceIte, hok_split, true_and]
          set S_eff := getS h₀ ∪ ambigPos h Wc σ i
          have hSeff_card : S_eff.card ≤ A - 1 + (θ i).1 := by
            have ha := card_ambigPos_leθ hσ hcom_i
            have hu := Finset.card_union_le (getS h₀) (ambigPos h Wc σ i)
            show (getS h₀ ∪ ambigPos h Wc σ i).card ≤ A - 1 + (θ i).1
            omega
          have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff θ ^ rem (m + 1) else 0) =
              (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ENNReal) else 0)) * pEff θ ^ rem (m + 1) := by
            intro y
            by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
            · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
            · rw [ite_eq_right hall]
              push Not at hall; obtain ⟨u0, hu0⟩ := hall
              rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
          simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
          rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ENNReal) else 0)]
          have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ENNReal) else 0) = (S_eff.card : ENNReal) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext p; simp
          rw [hsum_ind, hrem_add, pow_add]
          refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
          exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
        · simp only [hok, ↓reduceIte, hok_split, false_and, Finset.sum_const_zero, mul_zero, le_rfl]
      · -- Term 2: `prodCard`
        simp_rw [hlen_y, hprod_split]
        have hfact : ∀ y : E2,
            prodCard h₀ xs σs * (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              pRow θ ^ rem (m + 1) * lamCoef =
            (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := fun y => by ring
        simp_rw [hfact, ← Finset.sum_mul, ← mul_assoc]
        rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => ((σ i p.val).card : ENNReal))]
        have hsum_le := sum_snap_card_leθ hσ hcom_i
        have hpow_le : ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m ≤
            pRow θ ^ dm m := pow_le_pow_left' (ENNReal.div_le_div_right hsum_le _) _
        calc ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
              prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef
            = ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
                (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := by ring
          _ ≤ pRow θ ^ dm m * (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := mul_le_mul' hpow_le le_rfl
          _ = prodCard h₀ xs σs * pRow θ ^ rem m * lamCoef := by rw [hrem_add, pow_add]; ring
    · -- Final draw `lam` (`xs.length = L.kq + 1`)!
      have hlen_eq : xs.length = L.kq + 1 := by omega
      have hnot_le : ∀ y : E2, ¬ (xs ++ [y]).length ≤ L.kq + 1 := fun _ => by simp; omega
      simp only [Φ, hnot_le, hlen_eq, le_rfl, ↓reduceIte, hrem_full, pow_zero, mul_one]
      by_cases hok : okPref h₀ xs σs
      · -- `okPref` holds -> RHS ≥ 1 ≥ avg_y (if ... then 1 else 0)!
        simp only [hok, ↓reduceIte]
        refine le_trans ?_ le_self_add
        calc (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, (if ∃ rows, _ then (1 : ENNReal) else 0)
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * ∑ _y : E2, (1 : ENNReal) := by
              gcongr with y; split_ifs <;> simp
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
      · -- A non-passing prefix leaves only the final scalar test.
        simp only [hok, ↓reduceIte, zero_add]
        set ps : Fin L.t → Fin (2 ^ h) := fun r => drawDig h (xs.getD (r.val / c) 0) (r.val % c)
        have hps_eq : ∀ (y : E2) (r : Fin L.t), qPos L (xs ++ [y]) r = ps r := fun y r => by
          rw [hqPos_eq]
          have hrc : r.val / c < xs.length := by
            rw [hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
          simp only [ps, List.getD_eq_getElem?_getD, List.getElem?_append_left hrc]
        let validF : Finset (Fin L.t → List K) :=
          Fintype.piFinset fun r : Fin L.t => (σs.getD (r.val / c) (fun _ _ => ∅)) i (ps r).val
        have hcard_validF : (validF.card : ENNReal) = prodCard h₀ xs σs := by
          have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
          rw [Fintype.card_piFinset, Nat.cast_prod]
          unfold prodCard
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [hdeq]; exact r.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by have hr := r.isLt; omega⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        let badL : (Fin L.t → List K) → Finset E2 := fun f =>
          Finset.univ.filter fun lam : E2 => ¬ Good h₀ (xs ++ [lam]) (List.ofFn f)
        have hbad_sub : (Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows) ⊆ validF.biUnion badL := by
          intro lam hlam
          obtain ⟨rows, hans, hng⟩ := (Finset.mem_filter.mp hlam).2
          obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
          rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
          obtain ⟨rfl, rfl, rfl⟩ := hc'
          have hrlen' : rows.length = L.t := by simpa using hrlen
          let f : Fin L.t → List K := fun r => rows[r.val]'(by omega)
          have hf_eq : List.ofFn f = rows := List.ext_getElem (by simp [hrlen']) fun r h1 h2 => by simp [f]
          have hf_mem : f ∈ validF := by
            rw [Fintype.mem_piFinset]
            intro r
            have hr' := hr_mem r.val (by simp)
            have hrc : r.val / c < σs.length := by
              rw [hlen, hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
            rw [hc_eq, List.getElem?_append_left hrc] at hr'
            have hget : (σs.getD (r.val / c) (fun _ _ => ∅)) = σs[r.val / c]'hrc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
            rw [hget]
            rw [List.getElem?_eq_getElem hrc] at hr'
            have hps_r : (List.ofFn fun k : Fin L.t => (qPos L (xs ++ [lam]) k : ℕ))[r.val]'(by simp) % 2 ^ h =
                (ps r).val := by
              rw [List.getElem_ofFn, hps_eq lam r, Nat.mod_eq_of_lt (ps r).isLt]
            have hrow_r : rows.getD r.val [] = f r :=
              List.getD_eq_getElem _ _ (by omega)
            simpa only [hrow_r, hps_r] using hr'
          exact Finset.mem_biUnion.mpr ⟨f, hf_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf_eq]⟩⟩
        have hbadL_card : ∀ f ∈ validF, (badL f).card ≤ (L.t + 2) * Lst := by
          intro f hf_mem
          apply (hGood_wit h₀ hp).choose_spec.2 wd Wc hcom_i xs (List.ofFn f) hlen_eq (by simp)
          intro hzero
          have hps_fun : qPos L xs = ps := funext (hqPos_eq xs)
          rw [hps_fun] at hzero
          apply hok
          intro r
          have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
          have hr_lt : r.val < L.t := by have hr := r.isLt; omega
          let r' : Fin L.t := ⟨r.val, hr_lt⟩
          by_cases hcan : f r' = Wc (ps r').val
          · have hget_f : (List.ofFn f).getD r'.val [] = Wc (ps r').val := by
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; exact hcan
            refine Finset.mem_union_left _ ?_
            simp only [getS, hp, ↓reduceDIte]
            exact hzero r' hget_f
          · refine Finset.mem_union_right _ ?_
            rw [hgetW]
            simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f r', Fintype.mem_piFinset.mp hf_mem r', hcan⟩
        have hcard_le : ((Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) ≤
            prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal) := by
          have hnat : (Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card ≤
              validF.card * ((L.t + 2) * Lst) := by
            calc _ ≤ (validF.biUnion badL).card := Finset.card_le_card hbad_sub
              _ ≤ ∑ f ∈ validF, (badL f).card := Finset.card_biUnion_le
              _ ≤ ∑ _f ∈ validF, ((L.t + 2) * Lst) := Finset.sum_le_sum hbadL_card
              _ = validF.card * ((L.t + 2) * Lst) := by rw [Finset.sum_const, smul_eq_mul]
          calc _ ≤ ((validF.card * ((L.t + 2) * Lst) : ℕ) : ENNReal) := by exact_mod_cast hnat
            _ = prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal) := by
                rw [Nat.cast_mul, hcard_validF]
        have hsum_ind : ∑ y : E2, (if ∃ rows, AnsOK h₀ (σs ++ [σ]) i
              (List.ofFn fun k => (qPos L (xs ++ [y]) k : ℕ)) rows ∧ ¬ Good h₀ (xs ++ [y]) rows
              then (1 : ENNReal) else 0) =
            ((Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_ind]
        calc (Fintype.card E2 : ENNReal)⁻¹ * _
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * (prodCard h₀ xs σs * (((L.t + 2) * Lst : ℕ) : ENNReal)) :=
              mul_le_mul' le_rfl hcard_le
          _ = prodCard h₀ xs σs * lamCoef := by
              unfold lamCoef; rw [div_eq_mul_inv]; ring
  have hΦleaf : ∀ θ h₀ xs σs rows, Pre h₀ → xs.length = L.kq + 1 + 1 → σs.length = L.kq + 1 + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs rows _ hxl _ hans hng
    have hnot : ¬ xs.length ≤ L.kq + 1 := by omega
    simp only [Φ, hnot, ↓reduceIte]
    rw [ite_eq_left ⟨rows, hans, hng⟩]
  have hu1 : ∀ θ : Amb, A - 1 + (θ i).1 ≠ 0 := fun θ => by omega
  have hu2 : ∀ θ : Amb, 2 ^ h + (θ i).2 ≠ 0 := fun θ => by positivity
  have he : ∀ θ, eQ θ ≤ εmax + mchgX θ := fun θ =>
    (hX (θ i).1 (θ i).2).trans (add_le_add heQ (mchgX_mono (update_zero_le θ i le_rfl le_rfl)))
  have heraise : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * eQ θ' ≤ mchgM θ' * eQ θ := by
    intro θ θ' hθ
    simp only [eQ, eQry2Tθ]
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add, mul_add]
    refine add_le_add ?_ (ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) le_rfl (hM1 θ θ' hθ))
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    exact mul_le_mul' le_rfl (ratio_pow_le (hu2 θ) (Nat.add_le_add_left (hθ i).2 _) le_rfl (hM2 θ θ' hθ))
  have hΦraise : ∀ θ θ' : Amb, θ ≤ θ' → ∀ h₀ xs σs, mchgM θ * Φ θ' h₀ xs σs ≤ mchgM θ' * Φ θ h₀ xs σs := by
    intro θ θ' hθ h₀ xs σs
    simp only [Φ]
    split_ifs
    · rw [mul_add, mul_add]
      refine add_le_add ?_ ?_
      · exact ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) (Nat.sub_le _ _) (hM1 θ θ' hθ)
      · have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
          (Nat.sub_le _ _) (hM2 θ θ' hθ)
        calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
            = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
          _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
          _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    · rw [mul_add, mul_add]
      refine add_le_add (by simp) ?_
      have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
        (Nat.sub_le _ _) (hM2 θ θ' hθ)
      calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
          = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
        _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
        _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    all_goals exact mul_le_mul' (mchgM_mono hθ) le_rfl
  have hPost' : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows →
      VerifierProgram.ret (xs, rows) = VerifierProgram.ret a → commits l = [] → Post a (h₀ ++ l) :=
    fun h₀ xs rows a l hp hgd hret hcm => by
      simp only [VerifierProgram.ret.injEq] at hret; subst hret
      exact hPost h₀ xs rows l hp hgd hcm
  exact
    { S := fun θ => grp6T_query_ASpecθ θ TQ (L.kq + 1) i hTQ
        (fun qv => List.ofFn fun k => (qPos L qv k : ℕ))
        (fun qv rows => VerifierProgram.ret (qv, rows))
        (fun qv rows => Or.inl ⟨_, rfl⟩)
        Pre Good Post (εmax + mchgX θ) (eQ θ) (he θ) (Φ θ) (hΦ0 θ) (hΦstep θ) (hΦleaf θ) hPost'
      D_eq := fun θ θ' => by rw [grp6T_query_ASpecθ_D, grp6T_query_ASpecθ_D]
      raise := fun θ θ' hθ h₀ l σs => by
        rw [grp6T_query_ASpecθ_V, grp6T_query_ASpecθ_V]
        exact grp6TV_raise (mchgM_mono hθ) (heraise θ θ' hθ) (hΦraise θ θ' hθ) h₀ l σs }

end Lvm6.StepH.Seam
end
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  VerifierProgram Finset Lvm.E2V Lvm6 Lvm6.Params17BS Lvm6.Whir Lvm6.V
  Lvm6.Subfield32.Deployed Lvm6.Subfield32.Fast.StepH
open scoped ENNReal NNReal
noncomputable def tailH : TailIface E2 (2 ^ 25) (2 ^ 22) (0+4) :=
  { midB0L.L with
    kq := 4
    t := 24
    pos := posE2 25 5 5 24 (by decide) (by decide)
    card_pos := fun S => card_posE2 (h := 25) (c := 5) (t := 24) (d := 5) (by decide) (by decide) (by decide) S }

private theorem eH : eQry2Tθ tailH 4852237182748 2 1563868 0 0 ≤ εIB_enn := by
  have h : (4852237182748 : ℝ≥0) / 2^64 * (52 / 2^128 * (33554432 / 33554432)^24 +
      (1563867 / 33554432)^24) ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB, εIBU]; norm_num
  unfold eQry2Tθ thrP
  rw [← εIB_coe, card_E2]
  have h' := ENNReal.coe_le_coe.mpr h
  push_cast at h' ⊢
  norm_num [tailH] at h' ⊢
  rw [ENNReal.div_self (by norm_num : (33554432 : ℝ≥0∞) ≠ 0) (by finiteness), one_pow, mul_one]
  exact h'

private theorem qPos_eq (xs : List E2) :
    (List.ofFn fun k => (qPos tailH xs k : ℕ)) = posListF 25 5 24 (wordsF xs) := by
  unfold posListF
  refine congrArg (fun f : Fin 24 → ℕ => List.ofFn f) ?_
  funext k
  rw [← posE2_val 25 5 5 24 (by decide) (by decide) (wordsF xs) k]
  simp only [wordsF, List.map_map, Function.comp_def, Lvm.FE2.toE2_ofE2, List.map_id']
  rfl



open Classical in
noncomputable def queryH
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[0]? = some (25, wd, Wc))
    (Good : List Ev → List E2 → List (List K) → Prop)
    (hGood : ∀ h₀, Pre h₀ → ∃ S : Finset (Fin (2 ^ 25)), S.card ≤ 1563868 - 1 ∧
      ∀ wd Wc, (commits h₀)[0]? = some (25, wd, Wc) →
      ∀ (xs : List E2) (rows : List (List K)), xs.length = 5 → rows.length = 24 →
        (¬ ∀ r : Fin 24, rows.getD r.val [] = Wc (qPos tailH xs r).val → qPos tailH xs r ∈ S) →
        (Finset.univ.filter fun lam : E2 => ¬ Good h₀ (xs ++ [lam]) rows).card ≤ 52)
    (Post : List E2 × List (List K) → List Ev → Prop)
    (hPost : ∀ h₀ qv rows l, Pre h₀ → Good h₀ qv rows → commits l = [] →
      Post (qv, rows) (h₀ ++ l)) :
    ASpecFam (chalE2T.grpT 4852237182748 5 >>= fun qv =>
        queryOpenings 0 (posListF 25 5 24 (wordsF qv)) >>= fun rows =>
        pure (qv, rows))
      Pre Post εIB_enn := by
  have hy := hyps_deployed (i := 0) (by decide) tailH rfl
  simp_rw [← qPos_eq]
  exact queryCoreH tailH 0 4852237182748 5 (by decide) (by decide) (by decide) (by decide)
    rfl rfl 1563868 2 (by decide) Pre hcom Good hGood Post hPost εIB_enn eH hy.1 hy.2.1 hy.2.2
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Lvm6.StepH.Seam
open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.PQFields Lvm6.Whir.PQ
open Lvm6.StepH.MathBridge
open scoped Classical NNReal

private def testPoly (u : E2) (v : Fin 8 → E2) (w : Fin 24 → E2) (z : E2) : E2[X] :=
  C u + ∑ j : Fin 8, monomial (2 + j.val) (v j) +
    ∑ s : Fin 24, monomial (2 + 8 + s.val) (w s) + monomial 34 z

private theorem testPoly_zero (u : E2) (v : Fin 8 → E2) (w : Fin 24 → E2) (z : E2)
    (hp : testPoly u v w z = 0) :
    u = 0 ∧ (∀ j, v j = 0) ∧ (∀ s, w s = 0) ∧ z = 0 := by
  have co : ∀ m : ℕ, (if m = 0 then u else 0) +
        ∑ j : Fin 8, (if 2 + j.val = m then v j else 0) +
        ∑ s : Fin 24, (if 2 + 8 + s.val = m then w s else 0) +
        (if 34 = m then z else 0) = 0 := fun m => by
    simpa only [testPoly, coeff_add, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
      coeff_C, coeff_zero] using congrArg (fun p => p.coeff m) hp
  refine ⟨?_, fun j => ?_, fun s => ?_, ?_⟩
  · have := co 0
    rwa [ite_eq_left rfl, sum_eq_zero fun _ _ => ite_eq_right (by omega),
      sum_eq_zero fun _ _ => ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, add_zero, add_zero] at this
  · have := co (2 + j.val)
    rwa [ite_eq_right (by omega), sum_eq_single j (fun _ _ h => ite_eq_right (by omega)) (by simp),
      ite_eq_left rfl, sum_eq_zero fun _ _ => ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero, add_zero, zero_add] at this
  · have := co (2 + 8 + s.val)
    rwa [ite_eq_right (by omega), sum_eq_zero fun _ _ => ite_eq_right (by omega),
      sum_eq_single s (fun _ _ h => ite_eq_right (by omega)) (by simp),
      ite_eq_left rfl, ite_eq_right (by omega), add_zero, add_zero, zero_add] at this
  · have := co 34
    rwa [ite_eq_right (by omega), sum_eq_zero fun _ _ => ite_eq_right (by omega),
      sum_eq_zero fun _ _ => ite_eq_right (by omega), ite_eq_left rfl,
      add_zero, add_zero, zero_add] at this

private theorem testPoly_deg (u : E2) (v : Fin 8 → E2) (w : Fin 24 → E2) (z : E2) :
    (testPoly u v w z).natDegree ≤ 34 := by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    ((natDegree_C _).le.trans (by decide)) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))
    (natDegree_sum_le_of_forall_le _ _ fun s _ => ?_)) ?_ <;> exact (natDegree_monomial_le _).trans (by omega)

variable {R : Type} [AddCommGroup R] [Module E2 R]

def ScalarEq (σ : Sp) (p : Bit10 → R) (o : Out R) (a : Bit17 → B32) (pts : Fin 24 → D)
    (vs : Fin 24 → E2) (g : E2) : Prop :=
  (∑ u, fullWt σ p o pts g u (coeffPair a u)) =
    o.out.2.2 + publicTarget (ψ σ o.ζ o.Z) o.χ o.π pts vs g (o.h.eval o.ζ)

def discrepancy (σ : Sp) (p : Bit10 → R) (o : Out R) (G : B32[X]) (pts : Fin 24 → D)
    (vs : Fin 24 → E2) :=
  let P := ψ σ o.ζ o.Z
  testPoly (outerVal o p - o.out.2.2)
    (fun j => aeval (o.χ j) G - ∑ i, aeval (o.χ j) (P i) * o.π i j)
    (fun s => algebraMap B32 E2 (ev G (pts s)) - openRow P (pts s) (vs s))
    ((∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u)) - o.h.eval o.ζ)

theorem scalar_root (σ : Sp) (p : Bit10 → R) (o : Out R) (a : Bit17 → B32) (pts : Fin 24 → D)
    (vs : Fin 24 → E2) (g : E2) (he : ScalarEq σ p o a pts vs g) :
    (discrepancy σ p o (decoded σ a) pts vs).eval g = 0 := by
  have ha : (∑ u, fullWt σ p o pts g u (coeffPair a u)) =
      nextW o pts g σ p ((decoded σ a).map (algebraMap B32 E2)) + outerVal o p := by
    change (∑ u, (nextW o pts g σ p ∘ₗ (nx σ p o).cellF u).coprod ((nx σ p o).ra u)
      ((C (a u)).map (algebraMap B32 E2), (nx σ p o).rp u)) = _
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, NextGen.cell_map,
      sum_add_distrib, ← map_sum, ← Polynomial.map_sum, NextGen.ride]
    rfl
  rw [ScalarEq, ha] at he
  simp only [nextW, publicTarget, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, leval_apply, eval_map_algebraMap, NextGen.Φ_map,
    aeval_algebraMap_apply_eq_algebraMap_eval] at he
  have hz : (nx σ p o).val = 0 := rfl
  rw [hz, LinearMap.zero_apply, mul_zero, zero_add] at he
  simp only [discrepancy, testPoly, eval_add, eval_finsetSum, eval_monomial, eval_C,
    mul_comm _ (g ^ _), mul_sub, sum_sub_distrib, show ∀ y : D, ev (decoded σ a) y =
      (decoded σ a).eval y.1 from fun _ => rfl]
  linear_combination he

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem scalar_cover (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    (p : Bit10 → R) (o : Out R) (a : Bit17 → B32)
    (hbad : ¬ o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) xs V p 69888 1563868 (decoded σ a)) :
    ∃ S : Finset D, S.card < 1563868 ∧
      ∀ (pts : Fin 24 → D) (vs : Fin 24 → E2), (¬ ∀ s, vs s = V (pts s) → pts s ∈ S) →
        (univ.filter (ScalarEq σ p o a pts vs)).card ≤ 34 := by
  let G := decoded σ a
  let S := passes V σ o.ζ o.Z G
  refine ⟨if 1563868 ≤ S.card then ∅ else S, by split <;> first | exact Nat.lt_of_not_ge (by assumption) | exact Nat.zero_lt_succ _,
    fun pts vs hmiss => ?_⟩
  let P := discrepancy σ p o G pts vs
  have hn : P ≠ 0 := by
    intro hp
    obtain ⟨h0,hpin,hvs,hend⟩ := testPoly_zero _ _ _ _ hp
    split at hmiss
    · rename_i hmany
      rw [sub_eq_zero] at hend h0
      apply hbad
      refine ⟨⟨decoded_lt σ hs a, ?_, hmany⟩, hend, h0⟩
      intro j
      have hj := hpin j
      rwa [sub_eq_zero] at hj
    · apply hmiss
      intro s he
      unfold S passes passing
      simp only [mem_filter, mem_univ, true_and]
      have ht := hvs s
      rw [he, sub_eq_zero, openRow] at ht
      exact (algebraMap B32 E2).injective ht
  have hd : P.natDegree ≤ 34 := testPoly_deg _ _ _ _
  refine (card_le_card (t := P.roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
  intro g hg
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (scalar_root σ p o a pts vs g (mem_filter.mp hg).2))
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.PQFields Lvm6.Whir.PQ
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.StepH.MathBridge Lvm6.V Lvm6.Subfield32.Fast.StepH
open Lvm6.Whir Lvm6.Params17BS
open scoped Classical NNReal
variable {R : Type} [AddCommGroup R] [Module E2 R]

def Vrow (rs : List RndF) (hi : List FE2) (k : ℕ) (row : List K) : E2 :=
  (Subfield32.Fast.valAtF 16 6 rs hi k (fun s => FE2.ofE2 (Subfield32.Deployed.laneVal true row s))).toE2

def queryPts (xs : List E2) (s : Fin 24) : D :=
  domBEquiv 25 (by decide) (qPos tailH xs s)

def queryVals (rs : List RndF) (hi : List FE2) (xs : List E2) (rows : List (List K))
    (s : Fin 24) : E2 :=
  Vrow rs hi (qPos tailH xs s) (rows.getD s.val [])

theorem qpos_val (xs : List E2) (s : Fin 24) :
    (qPos tailH xs s).val = posNF 25 5 (wordsF xs) s := by
  rw [← posE2_val 25 5 5 24 (by decide) (by decide) (wordsF xs) s]
  simp only [wordsF, List.map_map, Function.comp_def, FE2.toE2_ofE2, List.map_id']
  rfl

theorem qpts_eq (xs : List E2) : queryPts xs = qpt (wordsF xs) := by
  funext s
  exact congrArg (domBEquiv 25 (by decide)) (Fin.ext (qpos_val xs s))

theorem qvals_eq (rs hi xs rows) (s : Fin 24) : queryVals rs hi xs rows s =
    ((valuesP rs hi (wordsF xs) rows).getD s.val 0).toE2 := by
  unfold queryVals valuesP Vrow
  rw [qpos_val]
  congr 1
  symm
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem qpos_append (xs : List E2) (hx : xs.length = 5) (g : E2) :
    qPos tailH (xs ++ [g]) = qPos tailH xs := by
  apply congrArg tailH.pos
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by change i.val < xs.length; rw [hx]; exact i.isLt)]
  rfl

def QueryGood (σ : Sp) (V : D → E2) (p : Bit10 → R) (o : Out R) (a : Bit17 → B32)
    (rs : List RndF) (hi : List FE2) (q : List E2) (rows : List (List K)) : Prop :=
  ScalarEq σ p o a (queryPts q) (queryVals rs hi q rows) (q.getD 5 0) →
    o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) MathBridge.xs V p 69888 1563868 (decoded σ a)

theorem queryWitness (σ : Sp) (hs : stdSplit σ) (V : D → E2) (p : Bit10 → R)
    (o : Out R) (a : Bit17 → B32) (rs : List RndF) (hi : List FE2)
    (W : LeanVM.Protocol.Compile.Word)
    (hv : ∀ j : Fin (2 ^ 25), Vrow rs hi j.val (W j.val) = V (domBEquiv 25 (by decide) j)) :
    ∃ S : Finset (Fin (2 ^ 25)), S.card ≤ 1563868 - 1 ∧
      ∀ (q : List E2) (rows : List (List K)), q.length = 5 → rows.length = 24 →
        (¬ ∀ r : Fin 24, rows.getD r.val [] = W (qPos tailH q r).val → qPos tailH q r ∈ S) →
        (univ.filter fun g : E2 => ¬ QueryGood σ V p o a rs hi (q ++ [g]) rows).card ≤ 52 := by
  by_cases hgood : o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) MathBridge.xs V p 69888 1563868 (decoded σ a)
  · refine ⟨∅, by simp, fun q rows _ _ _ => ?_⟩
    simp [QueryGood,hgood]
  obtain ⟨S,hsz,hS⟩ := scalar_cover σ hs V p o a hgood
  let e := domBEquiv 25 (by decide)
  refine ⟨S.map e.symm.toEmbedding, by rw [card_map]; omega, fun q rows hq _ hmiss => ?_⟩
  have hm : ¬ ∀ s, queryVals rs hi q rows s = V (queryPts q s) → queryPts q s ∈ S := by
    intro hh
    apply hmiss
    intro s he
    refine mem_map.mpr ⟨queryPts q s, hh s ?_, e.symm_apply_apply _⟩
    unfold queryVals
    rw [he]
    exact hv _
  refine le_trans (card_le_card ?_) ((hS _ _ hm).trans (by decide : 34 ≤ 52))
  intro g hg
  have hb := (mem_filter.mp hg).2
  have he := not_imp.mp hb
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := he.1
  have a1 : queryPts (q ++ [g]) = queryPts q := by
    funext s; unfold queryPts; rw [qpos_append q hq g]
  have a2 : queryVals rs hi (q ++ [g]) rows = queryVals rs hi q rows := by
    funext s; unfold queryVals; rw [qpos_append q hq g]
  rw [a1, a2] at h
  rw [show (q ++ [g]).getD 5 0 = g by
    rw [List.getD_eq_getElem?_getD, ← hq, List.getElem?_concat_length]; rfl] at h
  exact h

abbrev Caps := List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)

def rowWord (rs : List RndF) (hi : List FE2) (W : LeanVM.Protocol.Compile.Word) (x : D) : E2 :=
  let j := (domBEquiv 25 (by decide)).symm x
  Vrow rs hi j.val (W j.val)

def firstW (cs : Caps) : LeanVM.Protocol.Compile.Word :=
  (cs.getD 0 (0,0,fun _ => [])).2.2

def queryASpecH (σ : Sp) (hs : stdSplit σ) (p : Bit10 → R) (o : Out R) (rs : List RndF)
    (hi : List FE2) (named : Caps → Bit17 → B32) (I : Caps → Prop)
    (hc : ∀ cs, I cs → ∃ wd Wc, cs[0]? = some (25, wd, Wc)) :
    ASpecFam (chalE2T.grpT 4852237182748 5 >>= fun qv =>
        VerifierProgram.queryOpenings 0 (posListF 25 5 24 (wordsF qv)) >>= fun rows =>
        pure (qv, rows)) (fun h => I (commits h))
      (fun qr h => I (commits h) ∧ QueryGood σ (rowWord rs hi (firstW (commits h))) p o (named (commits h))
        rs hi qr.1 qr.2) εIB_enn := by
  refine queryH _ (fun h hh => hc _ hh)
    (fun h q rows => I (commits h) ∧ QueryGood σ (rowWord rs hi (firstW (commits h))) p o
      (named (commits h)) rs hi q rows) ?_ _ ?_
  · intro h hh
    obtain ⟨S,hn,hS⟩ := queryWitness σ hs (rowWord rs hi (firstW (commits h))) p o
      (named (commits h)) rs hi (firstW (commits h)) (fun j => by simp [rowWord])
    refine ⟨S, hn, fun wd Wc hW q rows hq hr hm => ?_⟩
    have hw : firstW (commits h) = Wc := by simp [firstW,List.getD_eq_getElem?_getD,hW]
    have hI : I (commits h) := hh
    simp only [hI,true_and]
    exact hS q rows hq hr (by rwa [hw])
  · intro h q rows l _ hg hl
    have he : commits (h ++ l) = commits h := by
      rw [VerifierProgram.commits_app,hl,List.append_nil]
    rw [he]
    exact hg
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.PQFields Lvm6.Whir.PQ
open Lvm6.StepH.MathBridge Lvm6.V Lvm6.Subfield32.Fast.StepH
open Lvm6.Subfield32.Whir Lvm6.Whir.PQ.Wide17 Lvm6.Subfield32.Deployed
open scoped Classical NNReal

theorem mapWh {i : ℕ} (hi : i < 32) :
    (CNPD.WhB i).map (algebraMap B32 E2) = (normVanishing i).map (algebraMap K E2) := by
  rw [CNPD.WhB, normVanishing, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C,
    map_vanB (by omega), Lvm6.Subfield32.Deployed.vanF, map_inv₀ (algebraMap B32 E2),
    map_inv₀ (algebraMap K E2), cb_emb _ hi]
  rfl

theorem mapLow (u : Bit10) : (lowPoly u).map (algebraMap B32 E2) =
    (Lvm6.Subfield32.Deployed.novelF (bitsToNat u) : E2[X]) := by
  rw [lowPoly, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Whir.novel,
    Polynomial.map_prod, Polynomial.map_prod, show 64 = 10 + 54 from rfl, prod_range_add]
  have h1 : ∏ x ∈ range 54, ((if (bitsToNat u).testBit (10 + x) then normVanishing (10 + x) else 1).map
      (algebraMap K E2)) = 1 := by
    refine prod_eq_one fun i _ => ?_
    have lt : bitsToNat u < 2^(10+i) := (bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt lt]; simp
  rw [h1,mul_one,← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [testBit_bitsToNat]
  split
  · exact mapWh (by omega)
  · simp

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
def lowRem (P : B32[X]) : degreeLT B32 1024 :=
  ⟨P %ₘ CNPD.vanB 10, mem_degreeLT.mpr (by
    have h := degree_modByMonic_lt P (CNPD.vanB_monic 10)
    rw [degree_eq_natDegree (CNPD.vanB_monic 10).ne_zero, CNPD.natDegree_vanB] at h
    exact h)⟩

def lowB (σ : Sp) (P : B32[X]) (u : Bit10) : B32 := σ.b.repr (lowRem P) u

attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing in
theorem lowMap (σ : Sp) (hs : stdSplit σ) (P : B32[X]) (u : Bit10) :
    lowMsgF 10 (P.map (algebraMap B32 E2)) u = algebraMap B32 E2 (lowB σ P u) := by
  have he : P = (∑ i : Bit10, C (lowB σ P i) * lowPoly i) + CNPD.vanB 10 * (P /ₘ CNPD.vanB 10) := by
    have heq := congrArg (fun a : degreeLT B32 1024 => (a : B32[X])) (σ.b.sum_repr (lowRem P))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_C_mul, hs.2] at heq
    unfold lowB
    rw [heq]
    exact (modByMonic_add_div P (CNPD.vanB 10)).symm
  conv_lhs => rw [he]
  rw [Polynomial.map_add, Polynomial.map_mul, map_vanB (by decide), map_add,
    lowMsgF_vanF_mul (by norm_num), add_zero, Polynomial.map_sum, map_sum, Finset.sum_apply]
  have h' (i : Bit10) :
      lowMsgF 10 ((C (lowB σ P i) * lowPoly i).map (algebraMap B32 E2)) =
        algebraMap B32 E2 (lowB σ P i) • Pi.single i 1 := by
    rw [Polynomial.map_mul, map_C, mapLow, ← smul_eq_C_mul, map_smul,
      lowMsgF_novelF (bitsToNat_lt i), show bv10 (bitsToNat i) = i by funext k; exact testBit_bitsToNat i k]
  simp only [h', Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [sum_eq_single u]
  · simp
  · intro i _ hi; simp [hi, Ne.symm hi]
  · simp

def tableB (σ : Sp) (U : Lvm6.Whir.Tup E2 5) (u : Bit17) : B32 :=
  lowB σ (coordTuple BLD.bFmt U (unr (bitsToNat u))) (bv10 (bitsToNat u / 128))

theorem wtBits (u : Bit17) : Unfolded.bits 17 (bitsToNat u) = bl u := by
  apply List.ext_getElem
  · simp [Unfolded.bits, bl]
  · intro i hi hi'
    have h : i < 17 := by simpa [bl] using hi'
    simp only [Unfolded.bits, bl, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [testBit_bitsToNat u ⟨i,h⟩]

theorem projected_eq (σ : Sp) (hs : stdSplit σ) (U : Lvm6.Whir.Tup E2 5)
    (ts : List Term) :
    Unfolded.projected (m := 5) (wt ts) U =
      ∑ u : Bit17, wtD ts (bl u) * algebraMap B32 E2 (tableB σ U u) := by
  unfold Unfolded.projected Unfolded.unpackClaim
  rw [denE_tab, ← Fin.sum_univ_eq_sum_range, ← (bitsEquiv 17).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  rw [bitsEquiv_val, Wide17.wtE, wtBits, tabU, lowMap σ hs]
  rfl
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9000
namespace Lvm6.StepH.Seam
open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.PQFields Lvm6.Whir.PQ
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.StepH.MathBridge Lvm6.V Lvm6.Subfield32.Fast.StepH
open Lvm6.Whir Lvm6.Params17BS
open scoped Classical NNReal
variable {R : Type} [AddCommGroup R] [Module E2 R]

structure Link (p : Bit10 → R) (o : Out R) (chi pins h r : List FE2)
    (z : FE2) (m : Fin 19 → FE2) : Prop where
  chiEq : o.χ = fun j : Fin 8 => (chi.getD j 0).toE2
  pinsEq : o.π = pinAt pins
  rEq : o.out.1 = linOut r
  zEq : o.ζ = scale z.toE2
  mEq : o.Z = fun j : Fin 19 => (m j).toE2
  hEq : o.h.eval o.ζ = hAt h z
  outer : outerVal o p = o.out.2.2
  gen : IsGenerator B32 z.toE2

theorem gamma_eq (q : List E2) : gamma (wordsF q) = q.getD 5 0 := by
  unfold gamma wordsF
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases q[5]? <;> simp [FE2.toE2_ofE2]

theorem Link.valid (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    {p : Bit10 → R} {o : Out R} {chi pins h r : List FE2} {z : FE2} {m : Fin 19 → FE2}
    (hl : Link p o chi pins h r z m)
    (rs hi q rows) (U : Tup E2 5)
    (hg : QueryGood σ V p o (tableB σ U) rs hi q rows)
    (he : Unfolded.projected (m := 5)
      (wt (nextTerms (columns chi (wordsF q)) r (z :: List.ofFn m))) U =
      (nextTarget (columns chi (wordsF q)) pins h (z :: List.ofFn m)
        (valuesP rs hi (wordsF q) rows)).toE2) :
    o.Valid σ BLD.bFmt (BLD.bFmt.coord 0) xs V p 69888 1563868 (decoded σ (tableB σ U)) := by
  apply hg
  have hpsi : ψ σ o.ζ o.Z = rawψ z.toE2 (fun j => (m j).toE2) := by
    rw [hl.zEq, hl.mEq]
    exact funext (scale_eq σ hs.1 hl.gen _)
  rw [projected_eq σ hs, target_eq _ _ hl.gen] at he
  rw [ScalarEq, ← gamma_eq, qpts_eq, funext (qvals_eq rs hi q rows), fullWt_sum, hl.outer,
      hpsi, hl.chiEq, hl.pinsEq, hl.hEq, ← he]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun u _ => ?_
  exact congrArg (· * algebraMap B32 E2 (tableB σ U u)) (W_corner o σ hs p chi (wordsF q) r
    (z :: List.ofFn m) (congrFun hl.chiEq) hl.rEq hl.zEq u)
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.VerifierProgram Lvm6.Whir Lvm6.Whir.PQ Lvm6.Params17BS
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH Finset Lvm
open scoped Classical ENNReal
open LeanVM.Protocol.EndToEnd.Front (avgE)

private theorem avgMap : ∀ (n : ℕ) (f : List E2 → ℝ≥0∞),
    avgN n (fun cs => f (cs.map e2OfE)) =
      (∑ v : Fin n → E2, f (List.ofFn v)) * ((Fintype.card E2 : ℝ≥0∞) ^ n)⁻¹
  | 0, f => by simp [avgN]
  | n+1, f => by
    have ih : ∀ y : E2, avgN n (fun cs => f (y :: cs.map e2OfE)) =
        (∑ v : Fin n → E2, f (y :: List.ofFn v)) * ((Fintype.card E2 : ℝ≥0∞) ^ n)⁻¹ :=
      fun y => avgMap n (fun ys => f (y :: ys))
    simp only [avgN, avgE, List.map_cons, ih]
    rw [avg_E_e2OfE (fun y => (∑ v : Fin n → E2, f (y :: List.ofFn v)) *
      ((Fintype.card E2 : ℝ≥0∞) ^ n)⁻¹)]
    rw [← Finset.sum_mul, ← (Fin.consEquiv fun _ : Fin (n + 1) => E2).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ', ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring

private theorem draw_eq (n : ℕ) : drawsE2 n = drawN n (fun cs => .ret (cs.map e2OfE)) := by
  have h : ∀ p : VerifierProgram (List E2), p.bind VerifierProgram.ret = p := by
    intro p
    induction p <;> simp_all [VerifierProgram.bind, funext_iff]
  exact (h _).symm.trans (drawN_eq VerifierProgram.ret n).symm

private theorem avgGood (n : ℕ) (P : (Fin n → E2) → Prop) :
    avgN n (fun cs => if P (gv (cs.map e2OfE)) then 0 else 1) =
      ((univ.filter fun s => ¬ P s).card : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)^n := by
  rw [avgMap n (fun ys => if P (gv ys) then 0 else 1), div_eq_mul_inv]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  have hs : gv (List.ofFn s) = s := by
    funext j
    simp [gv,List.getD_eq_getElem?_getD]
  rw [hs]
  split <;> simp_all

private def drawSpec (n : ℕ) (I : Caps → Prop) (Good : (Fin n → E2) → Caps → Prop)
    (he : ∀ cs, I cs → ((univ.filter fun s => ¬ Good s cs).card : ℝ≥0∞) /
      (Fintype.card E2 : ℝ≥0∞)^n ≤ εIB_enn) :
    Spec (drawsE2 n) (fun h => I (commits h)) (fun ys h => Good (gv ys) (commits h)) εIB_enn
      (εIB_enn + 0) 0 := by
  rw [draw_eq]
  refine Spec.ofNoMove (fun _ ha => VerifierProgram.NoMove.not_isMove
    (VerifierProgram.NoMove.after (noMove_drawN (f := fun cs => .ret (cs.map e2OfE)) (fun _ => trivial) n) ha)) εIB_lt_one ?_
  intro h₀ hI
  rw [VerifierProgram.escRet, retExp_drawN]
  refine le_trans (avgN_mono ?_) (le_trans (avgGood n (fun s => Good s (commits h₀))).le (he _ hI))
  intro cs _
  simp only [VerifierProgram.retExp, List.nil_append, VerifierProgram.commits_app, commits_map_sample, List.append_nil]
  exact le_rfl

private theorem smpBnd (cs : Caps) :
    ((univ.filter fun s => ¬ ((TermP1.V2 BLD.bFmt).N.smpOK s = true →
        SmpGood (TermP1.V2 BLD.bFmt).N ((TermP1.V2 BLD.bFmt).word cs) s)).card : ℝ≥0∞) /
      (Fintype.card E2 : ℝ≥0∞)^304 ≤ εIB_enn := by
  have hs := Wide17.certifiedTerminal.hsmp ((TermP1.V2 BLD.bFmt).word cs)
  have h := Wide.smp_esc_le 303
  rw [eSmpT, thrP, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_self (by norm_num) (by finiteness), one_mul] at h
  refine le_trans (ENNReal.div_le_div_right (le_trans ?_ hs) _) h
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro s h
  exact mem_filter.mpr ⟨mem_univ _, not_imp.mp (mem_filter.mp h).2⟩

def Samples (I : Caps → Prop) (sv : List E2) (cs : Caps) : Prop :=
  I cs ∧ (smpOKF (wordsF sv) = true →
    SmpGood (TermP1.V2 BLD.bFmt).N ((TermP1.V2 BLD.bFmt).word cs) (gv sv))

private def smpSpec (I : Caps → Prop) :
    Spec (drawsE2 304) (fun h => I (commits h)) (fun sv h => Samples I sv (commits h))
      εIB_enn (εIB_enn + 0) 0 := by
  let N := (TermP1.V2 BLD.bFmt).N
  let good (s : Fin 304 → E2) (cs : Caps) :=
    I cs ∧ (N.smpOK s = true → SmpGood N ((TermP1.V2 BLD.bFmt).word cs) s)
  refine (drawSpec 304 I good ?_).mono (fun _ hi => hi) ?_ le_rfl le_rfl le_rfl
  · intro cs hi
    simp only [good,hi,true_and]
    exact smpBnd cs
  · intro sv h hg
    refine ⟨hg.1, fun hs => hg.2 ?_⟩
    rw [← smpOKF_eq, wordsF, List.map_map] at hs
    change (TermP1.N2 BLD.bFmt).smpOK (gv sv) = true
    rw [TermP1.smpOK_N2]
    simp only [Function.comp_def, FE2.toE2_ofE2, List.map_id'] at hs
    exact hs

private def capDrawCore (n : ℕ) (J I : Caps → Prop) (Post : List E2 → List Ev → Prop)
    (s : Spec (drawsE2 n) (fun h => I (commits h)) Post εIB_enn (εIB_enn + 0) 0)
    (hc : ∀ cs W, J cs → WellShaped 64 W → I (cs ++ [(22,64,W)])) :
    ASpecFam (VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 n)
      (fun h => J (commits h)) Post εIB_enn := by
  have hq : NoQuery (drawsE2 n) := by
    rw [draw_eq]; exact noQuery_drawN _ _ (fun _ => noQuery_ret _)
  have hn : (drawsE2 n).NoGrind := by
    rw [draw_eq]; exact Whir.noGrind_drawN _ _ (fun _ => trivial)
  refine ASpecFam.ofNoQuery (noQuery_bind (p := VerifierProgram.readCommitment 22 64) (f := fun _ => drawsE2 n) (noQuery_commit (noQuery_ret _)) fun _ => hq)
    (reach_noGrind_zero (Whir.noGrind_bind (p := VerifierProgram.readCommitment 22 64) (f := fun _ => drawsE2 n) (noGrind_commit (noGrind_ret _)) fun _ => hn)) ?_
  refine (Spec.commitP (Post := fun _ h => I (commits h)) 22 64 ?_ (by rw [add_zero])).bind'
    fun _ => s
  intro h W hj hw
  rw [commits_append_commit]
  exact hc _ _ hj hw

def capDrawSpec (J I : Caps → Prop)
    (hc : ∀ cs W, J cs → WellShaped 64 W → I (cs ++ [(22,64,W)])) :
    ASpecFam (VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 304)
      (fun h => J (commits h)) (fun sv h => Samples I sv (commits h)) εIB_enn :=
  capDrawCore 304 J I _ (smpSpec I) hc
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.VerifierProgram Lvm6.Whir Lvm6.Whir.PQ Lvm6.Params17BS
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH Finset Lvm
open scoped Classical ENNReal

variable {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
  {Pre : List Ev → Prop} {Mid : α → List Ev → Prop} {Post : β → List Ev → Prop}
  {h₀ : List Ev}

def FH (p : VerifierProgram α) (h₀ : List Ev) (Post : α → List Ev → Prop) :=
  Nonempty (ASpecFam p (fun h => h = h₀) Post εIB_enn)

private def byHist (s : ∀ h₀, ASpecFam p (fun h => Pre h ∧ h = h₀) Mid εIB_enn) :
    ASpecFam p Pre Mid εIB_enn where
  S θ := {
    D h l σs := ((s h).S θ).D h l σs
    V h l σs := ((s h).S θ).V h l σs
    le_one h l σs := ((s h).S θ).le_one h l σs
    start_D h σs hp := ((s h).S θ).start_D h σs ⟨hp,rfl⟩
    start_V h σs hp := ((s h).S θ).start_V h σs ⟨hp,rfl⟩
    read x hr ha hd := ((s _).S θ).read x hr ha hd
    grind hr ha hd := ((s _).S θ).grind hr ha hd
    commit w hr ha hw hd := ((s _).S θ).commit w hr ha hw hd
    sample σ hr ha hs := ((s _).S θ).sample σ hr ha hs
    query hr ha hans := ((s _).S θ).query hr ha hans
    moveEnd hr ha hm hd := ((s _).S θ).moveEnd hr ha hm hd
    retEnd hr ha hd := ((s _).S θ).retEnd hr ha hd
    post hr ha hd := ((s _).S θ).post hr ha hd
    bound hr hne hm hd := ((s _).S θ).bound hr hne hm hd }
  D_eq θ θ' := by
    funext h l σs
    exact congrFun (congrFun (congrFun ((s h).D_eq θ θ') h) l) σs
  raise θ θ' ht h := (s h).raise θ θ' ht h

theorem byInput (s : ∀ h, Pre h → FH p h Mid) : Nonempty (ASpecFam p Pre Mid εIB_enn) := by
  refine ⟨byHist fun h => ?_⟩
  by_cases hp : Pre h
  · exact (s h hp).some.mono (fun _ h' => h'.2) (fun _ _ h' => h') le_rfl
  · exact ASpecFam.dead.mono (fun _ h' => hp (h'.2 ▸ h'.1)) (fun _ _ h' => h') le_rfl

theorem FH.useSpec (s : ASpecFam p Pre Mid εIB_enn) (hp : Pre h₀) : FH p h₀ Mid :=
  ⟨s.mono (fun h hh => hh.symm ▸ hp) (fun _ _ a => a) le_rfl⟩

theorem FH.thenDo (s : FH p h₀ Mid)
    (next : ∀ a l, p.after l = some (.ret a) → Mid a (h₀ ++ l) → FH (f a) (h₀ ++ l) Post) :
    FH (p >>= f) h₀ Post := by
  have h := s.some.traceAnd (fun a h => ∃ l, h = h₀ ++ l ∧ p.after l = some (.ret a))
    (fun _ _ _ l _ _ hh _ ha => ⟨l, by rw [hh], ha⟩)
  refine ⟨h.bind' fun a => (byInput ?_).some⟩
  rintro h' ⟨hm,l,rfl,ha⟩
  exact next a l ha hm

theorem FH.bindSpec (s : ASpecFam p Pre Mid εIB_enn) (hp : Pre h₀)
    (next : ∀ a l, p.after l = some (.ret a) → Mid a (h₀ ++ l) → FH (f a) (h₀ ++ l) Post) :
    FH (p >>= f) h₀ Post := (FH.useSpec s hp).thenDo next

theorem FH.weaken (s : FH p h₀ Mid) {Q : α → List Ev → Prop}
    (fin : ∀ a l, p.after l = some (.ret a) → Mid a (h₀ ++ l) → Q a (h₀ ++ l)) :
    FH p h₀ Q := by
  have h := s.some.traceAnd (fun a h => ∃ l, h = h₀ ++ l ∧ p.after l = some (.ret a))
    (fun _ _ _ l _ _ hh _ ha => ⟨l, by rw [hh], ha⟩)
  refine ⟨h.mono (fun _ hp => hp) ?_ le_rfl⟩
  rintro a _ ⟨hm,l,rfl,ha⟩
  exact fin a l ha hm

theorem FH.req {c : Prop} [Decidable c] {g : Unit → VerifierProgram β}
    (hs : c → FH (g ()) h₀ Post) : FH (VerifierProgram.require c >>= g) h₀ Post := by
  refine ⟨(ASpecFam.require (Post := fun _ h => h = h₀ ∧ c) (fun h hh hc => ⟨hh,hc⟩)).bind' ?_⟩
  rintro ⟨⟩
  exact (byInput (fun h hh => hh.1.symm ▸ hs hh.2)).some
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.VerifierProgram Lvm6.Whir Lvm6.Whir.PQ Lvm6.Params17BS
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH Finset Lvm
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.StepH.MathBridge
open scoped Classical ENNReal

abbrev HFin := TermP1.V2 bFmt
abbrev HW := Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)
abbrev HS := Fin 304 → E2

def FinalFacts (cs : Caps) (w : HW) (t : E2) (s : HS) (v : List E2) (l : List Ev) : Prop :=
  ∃ (bo : CNPD.OutD) (γv rv : List E2),
    RunFinPQ HFin w t s v l bo γv rv ∧
    HFin.N.Θ ≤ (agreeSet HFin.N.dom (HFin.N.Resp rv)
      (HFin.N.qw (BLD.wordOf cs) s v bo (gv γv))).card ∧
    ∀ S, S ⊆ agreeSet HFin.N.dom (HFin.N.Resp rv) (HFin.N.qw (BLD.wordOf cs) s v bo (gv γv)) →
      S.card = HFin.N.Θ → ∃ D P, HFin.N.nm (BLD.wordOf cs) s v = some (D,P) ∧
        D.Monic ∧ PinBounds HFin.N.dc HFin.N.r₀ D P ∧
        (∃ χ ∈ HFin.N.ker (BLD.wordOf cs) s v bo (gv γv) S, χ ≠ 0) ∧
        (∀ χ ∈ HFin.N.ker (BLD.wordOf cs) s v bo (gv γv) S, IsMul χ D P) ∧
        Unfolded.projected (m := 5) w (readT D P) = t

private theorem finalFacts_of {cs : Caps} {w : HW} {t : E2} {s : HS} {v : List E2} {l : List Ev}
    (hw : HFin.WOK w)
    (h : Unfolded.FinSemPQ (WI := Subfield32.Deployed.WtE) (@Unfolded.projected) HFin w t s v cs l) :
    FinalFacts cs w t s v l := by
  obtain ⟨bo,l₁,l₂,he,h1,_,hs,γv,rv,l₃,l₄,l₅,he',h3,h4,hg,hΘ⟩ := h
  refine ⟨bo,γv,rv,⟨l₁,l₃,l₄,l₅,by rw [he, he'],h1,h3,h4⟩, hΘ, fun S hS hc => ?_⟩
  obtain ⟨D,P,hn,_,hcl,hk,hm⟩ := hg rv S hS hc
  obtain ⟨hd,hb⟩ := HFin.N.nm_bd _ _ _ D P hn
  exact ⟨D,P,hn,hd,hb,hk,hm,hs hw D P hn hcl⟩

def CapOK (cs : Caps) : Prop :=
  cs.length = 2 ∧ ∃ wd Wc, cs[1]? = some (22,wd,Wc)

theorem finalFH (h : List Ev) (w : HW) (t : E2) (s : HS) (v : List E2)
    (hw : HFin.WOK w) (hc : CapOK (commits h)) (hs : SmpGood HFin.N (HFin.word (commits h)) s) :
    FH (finPQP chalE2T HFin w t s v) h
      (fun b h' => b = true → FinalFacts (commits h) w t s v (h'.drop h.length)) := by
  obtain ⟨sf⟩ := Unfolded.finASpecUPQ (WI := Subfield32.Deployed.WtE) (claim := @Unfolded.projected)
    εIB_enn HFin Wide17.certifiedTerminal w t s v h.length
  refine (FH.useSpec sf ⟨hc.1,hc.2,rfl,hs⟩).weaken ?_
  intro b l _ hf hb
  have hh := hf hb
  unfold Unfolded.FinSemPQ at hh
  have hlen : (commits h).length = HFin.i + 1 := hc.1
  rw [take_commits_append hlen.ge l] at hh
  apply finalFacts_of hw
  unfold Unfolded.FinSemPQ
  exact hh

def namedTable (σ : Sp) (s : HS) (v : List E2) (cs : Caps) : Bit17 → PQFields.B32 :=
  match HFin.N.nm (BLD.wordOf cs) s v with
  | some (D,P) => tableB σ (readT D P)
  | none => fun _ => 0

theorem named_eq (σ : Sp) (s : HS) (v : List E2) (cs : Caps) (D P)
    (h : HFin.N.nm (BLD.wordOf cs) s v = some (D,P)) : namedTable σ s v cs = tableB σ (readT D P) := by
  rw [namedTable,h]
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.VerifierProgram Lvm6.Whir Lvm6.Whir.PQ Lvm6.Params17BS
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH Finset Lvm Lvm.E2V
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.StepH.MathBridge Lvm6.V
open scoped Classical ENNReal

def trivialRead : ASpecFam e2Read (fun _ => True) (fun _ _ => True) εIB_enn :=
  ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    (readFSpec chalE2 (Inv := fun _ => True) (T := 0) bot_le)

theorem words_inv (xs : List E2) : (wordsF xs).map FE2.toE2 = xs := by
  simp only [wordsF, List.map_map, Function.comp_def, FE2.toE2_ofE2, List.map_id']

variable {R : Type} [AddCommGroup R] [Module E2 R]

def NamedValid (σ : Sp) (V : D → E2) (p : Bit10 → R) (o : Out R) (a : Bit17 → PQFields.B32) :=
  o.Valid σ bFmt (bFmt.coord 0) xs V p 69888 1563868 (decoded σ a)

def FinishFacts (σ : Sp) (V : D → E2) (p : Bit10 → R) (o : Out R)
    (cs : Caps) (s : HS) (v : List E2) (l : List Ev) :=
  ∃ w t, FinalFacts cs w t s v l ∧ NamedValid σ V p o (namedTable σ s v cs)

private theorem gotValid (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    {p : Bit10 → R} {o : Out R} {chi pins h r : List FE2} {z : FE2} {m : Fin 19 → FE2}
    (hl : Link p o chi pins h r z m)
    (rs hi q rows) (cs : Caps) (s : HS) (v : List E2)
    (hg : QueryGood σ V p o (namedTable σ s v cs) rs hi q rows)
    (t : E2) (ht : t = (nextTarget (columns chi (wordsF q)) pins h (z :: List.ofFn m)
        (valuesP rs hi (wordsF q) rows)).toE2)
    (l : List Ev) (hf : FinalFacts cs
      (wt (nextTerms (columns chi (wordsF q)) r (z :: List.ofFn m))) t s v l) :
    NamedValid σ V p o (namedTable σ s v cs) := by
  obtain ⟨bo,γv,rv,_,hle,good⟩ := hf
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨D,P,hn,_,_,_,_,he⟩ := good S hS hc
  rw [named_eq σ s v cs D P hn] at hg ⊢
  exact hl.valid σ hs V rs hi q rows (readT D P) hg (he.trans ht)

theorem finishFH (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    {p : Bit10 → R} {o : Out R} {chi pins h r : List FE2} {z : FE2} {m : Fin 19 → FE2}
    (hl : Link p o chi pins h r z m)
    (rs hi q rows) (h₀ : List Ev) (sv v : List E2)
    (hc : CapOK (commits h₀)) (hsm : SmpGood HFin.N (HFin.word (commits h₀)) (gv sv))
    (hg : QueryGood σ V p o (namedTable σ (gv sv) v (commits h₀)) rs hi q rows) :
    FH (finishP chi pins h r (z :: List.ofFn m) (wordsF q) (wordsF sv) (wordsF v)
      (valuesP rs hi (wordsF q) rows)) h₀
      (fun b h' => b = true → FinishFacts σ V p o (commits h₀) (gv sv) v (h'.drop (h₀.length+1))) := by
  unfold finishP
  rw [words_inv, words_inv]
  refine FH.bindSpec trivialRead trivial fun t l hr _ => FH.req fun ht => ?_
  obtain ⟨x,rfl,rfl⟩ := BLD.readF_run hr
  have hcm : commits (h₀ ++ [.read x]) = commits h₀ := by rw [VerifierProgram.commits_app]; simp [commits]
  have hfin := finalFH (h₀ ++ [.read x]) _ (e2OfE x) (gv sv) v
    (wok_nextTerms chi (wordsF q) r (z :: List.ofFn m)) (hcm.symm ▸ hc) (by rw [hcm]; exact hsm)
  refine hfin.weaken ?_
  intro b l' _ hf hb
  specialize hf hb
  rw [hcm, List.length_append, List.length_singleton] at hf
  exact ⟨_,_,hf,gotValid σ hs V hl rs hi q rows _ _ _ hg _ ht _ hf⟩
end Lvm6.StepH.Seam
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
namespace Lvm6.StepH.Seam
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.VerifierProgram Lvm6.Whir Lvm6.Whir.PQ Lvm6.Params17BS
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Fast.StepH Finset Lvm Lvm.E2V
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.StepH.MathBridge Lvm6.V
open Subfield32.Deployed
open scoped Classical ENNReal

def Start (cs : Caps) : Prop := cs.length = 1 ∧ ∃ wd Wc, cs[0]? = some (25, wd, Wc)
abbrev W0 (cl : StackClaim6) := Subfield32.Deployed.WtE.den (w₀B cl)
abbrev Q0 (cs : Caps) := Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs
abbrev dom0 := Subfield32.Deployed.domE 25 (by norm_num)
abbrev d0 : ℕ := 2^16 - 1 + 6

def FirstPre (cl : StackClaim6) (b : Bool) (cs : Caps) :=
  Start cs ∧ (b = true → TViol dom0 (Q0 cs) (W0 cl) cl.2 (1500066 - 6) d0 (fun _ => True))

def FirstPost (cl : StackClaim6) (b : Bool) (rs : List (Rnd E2)) (cs : Caps) :=
  Start cs ∧ (b = true → roundsPost dom0 midB0L.par d0 6 1 Q0 (W0 cl) cl.2 (1500066 - 6)
    (fun _ _ => True) rs cs) ∧
  GoodRs dom0 (fun s => (midB0L.par s).A) d0 6 1 rs (Q0 cs) (W0 cl) cl.2

def firstSpec (cl : StackClaim6) (b : Bool) :
    ASpecFam (roundsPT chalE2T 5706722233742883 6) (fun h => FirstPre cl b (commits h))
      (fun rs h => FirstPost cl b rs (commits h)) εIB_enn := by
  have h := ladB_ok.1
  exact ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T _ _) (reach_noGrind_zero (noGrind_roundsPT_chalE2T _ _))
    (roundsSpecUT (m := 0) chalE2T midB0L.L.dom Start b midB0L.Tf h.hTf midB0L.par 6 midB0L.t₀
      h.hpar h.he h.heT h.hchain Q0 (W0 cl) cl.2 (1500066 - 6) h.ha (fun _ _ => True))

open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)

theorem doomFirst (cl : StackClaim6) (h : List Ev) (hs : Start (commits h))
    (hd : LeanVM.Protocol.EndToEnd.Front.Doomed ballDB (fun q => cl.Holds 22 q) h) :
    FirstPre cl true (commits h) :=
  ⟨hs,fun _ U hU hag _ hW =>
    hd (decDB U) ⟨U,⟨hU,hag⟩,rfl⟩ (hholdDB cl _ U hU hag hW)⟩

theorem FirstPost.live {cl b rs cs} (hf : FirstPost cl b rs cs) (U : Tup E2 0) (hd : DegLE d0 U)
    (hag : 1500066 ≤ (agree dom0 U (foldsQ dom0 6 rs (Q0 cs))).card)
    (he : foldsW 6 rs (W0 cl) U = foldsC 6 rs cl.2) : b = false := by
  cases b with
  | false => rfl
  | true =>
    have h := hf.2.1 rfl
    have ha : aOut (fun s => (midB0L.par s).A) (1500066 - 6) 1 6 = 1500066 := by decide +kernel
    unfold roundsPost at h
    rw [ha] at h
    exact False.elim (h U hd hag (pulls_true dom0 _ _ _ _ _ _ _ (fun _ => trivial) U) he)
end Lvm6.StepH.Seam
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

namespace Lvm6.StepH.Seam

open Polynomial Finset Module PolyMultLevels FoldedRowStepGen
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner
  VerifierProgram Lvm Lvm.E2V Lvm.Nb Lvm6 Lvm6.V Lvm6.Whir.PQ Lvm6.Params17BS
  Lvm6.PQFields Lvm6.Subfield32 Lvm6.Subfield32.Deployed Lvm6.Subfield32.Fast
  Lvm6.Subfield32.Fast.StepH Lvm6.StepH.MathBridge
open Lvm6.Whir hiding bl lowMsgF highF msgPolyF WtE vanF vanNF novelF laneVal rowAt valsE
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Subfield32.Whir (bitsToNat bitsEquiv bitsEquiv_val bitsEquiv_symm_apply bitsToNat_lt testBit_bitsToNat normVanishing)
open scoped Classical ENNReal NNReal

/-! ### Part 1: Algebraic Bridges (`hiBasis6`, `cBasis6`, `MA`, `ωStepH`, `G ↔ unpackGVec`, `V ↔ f6 + hiEval`) -/

private theorem two_E2 : (2 : E2) = 0 :=
  QuadraticAlgebra.ext (by decide) (by decide)

private theorem e2_sub_eq_add (a b : E2) : a - b = a + b := by
  have h : b + b = 0 := by rw [← two_mul, two_E2, zero_mul]
  linear_combination -h

private theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → E2) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, QuadraticAlgebra.re_add, ih]

private theorem im_sum {ι : Type*} (s : Finset ι) (f : ι → E2) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, QuadraticAlgebra.im_add, ih]

private theorem cB_ne (n : ℕ) (hn : n < 32) : CNPD.cB n ≠ 0 := by
  intro h
  apply cE_ne n hn
  rw [← cb_emb n hn, h, map_zero]

private theorem hiV_monic_deg : ∀ n, (hiV n).Monic ∧ (hiV n).natDegree = 2 ^ n
  | 0 => ⟨monic_X, natDegree_X⟩
  | n + 1 => by
    obtain ⟨hm, hd⟩ := hiV_monic_deg n
    have hpos : 0 < (hiV n).natDegree := by rw [hd]; exact Nat.one_le_two_pow
    have hadd : (hiV n + C (CNPD.cB (10 + n))).Monic ∧
        (hiV n + C (CNPD.cB (10 + n))).natDegree = 2 ^ n := by
      have hlt : (C (CNPD.cB (10 + n))).natDegree < (hiV n).natDegree := by
        rw [natDegree_C]; exact hpos
      refine ⟨hm.add_of_left (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd]
    refine ⟨hm.mul hadd.1, ?_⟩
    rw [hiV, hm.natDegree_mul' hadd.1.ne_zero, hd, hadd.2, pow_succ, mul_two]

private theorem vanB_succ_eq {k : ℕ} (hk : k < 32) :
    CNPD.vanB (k + 1) = CNPD.vanB k * (CNPD.vanB k + C (CNPD.cB k)) := by
  apply Polynomial.map_injective (algebraMap B32 E2) (algebraMap B32 E2).injective
  rw [Wide17.map_vanB (by omega), Polynomial.map_mul, Polynomial.map_add, map_C,
    Wide17.map_vanB (by omega), cb_emb k hk]
  change (Lvm6.Subfield32.Whir.vanishing (k + 1)).map (algebraMap K E2) =
    (Lvm6.Subfield32.Whir.vanishing k).map (algebraMap K E2) *
      ((Lvm6.Subfield32.Whir.vanishing k).map (algebraMap K E2) + C (cE k))
  rw [Lvm6.Subfield32.Whir.vanishing_succ, Polynomial.map_mul, Polynomial.map_add, map_C]
  rfl

private theorem hiV_comp_vanB : ∀ n, n ≤ 21 → (hiV n).comp (CNPD.vanB 10) = CNPD.vanB (10 + n)
  | 0, _ => by rw [hiV, X_comp, Nat.add_zero]
  | n + 1, hn => by
    rw [hiV, mul_comp, add_comp, C_comp, hiV_comp_vanB n (by omega), Nat.add_succ]
    exact (vanB_succ_eq (by omega)).symm

private theorem hiW_comp_vanB {n : ℕ} (hn : n ≤ 21) :
    (hiW n).comp (CNPD.vanB 10) = CNPD.WhB (10 + n) := by
  rw [hiW, mul_comp, C_comp, hiV_comp_vanB n hn, CNPD.WhB]

private theorem hiW_ne_deg {n : ℕ} (hn : n < 22) :
    (hiW n).map (algebraMap B32 E2) ≠ 0 ∧ ((hiW n).map (algebraMap B32 E2)).natDegree = 2 ^ n := by
  have hc : (CNPD.cB (10 + n))⁻¹ ≠ 0 := inv_ne_zero (cB_ne (10 + n) (by omega))
  obtain ⟨hm, hd⟩ := hiV_monic_deg n
  have hne : hiW n ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero
  have hdeg : (hiW n).natDegree = 2 ^ n := by rw [hiW, natDegree_C_mul hc, hd]
  refine ⟨(Polynomial.map_ne_zero_iff (algebraMap B32 E2).injective).mpr hne, ?_⟩
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective, hdeg]

def hiBasis6 (j : Fin 64) : E2[X] :=
  ∏ i : Fin 6, if j.val.testBit i.val then (hiW i.val).map (algebraMap B32 E2) else 1

private theorem bitsToNat_testBit {κ : ℕ} (j : Fin (2 ^ κ)) :
    bitsToNat (fun i : Fin κ => j.val.testBit i.val) = j.val := by
  have heq : (fun i : Fin κ => j.val.testBit i.val) = (bitsEquiv κ).symm j :=
    funext fun i => (bitsEquiv_symm_apply j i).symm
  rw [heq]
  have h : (bitsEquiv κ ((bitsEquiv κ).symm j)).val = j.val :=
    congrArg Fin.val ((bitsEquiv κ).apply_symm_apply j)
  rwa [bitsEquiv_val] at h

private theorem hiBasis6_ne_deg (j : Fin 64) :
    hiBasis6 j ≠ 0 ∧ (hiBasis6 j).natDegree = j.val := by
  have hf : ∀ i : Fin 6,
      (if j.val.testBit i.val then (hiW i.val).map (algebraMap B32 E2) else 1) ≠ 0 ∧
      (if j.val.testBit i.val then (hiW i.val).map (algebraMap B32 E2) else 1).natDegree =
        (j.val.testBit i.val).toNat * 2 ^ i.val := fun i => by
    cases hb : j.val.testBit i.val with
    | false => simp
    | true =>
      obtain ⟨hne, hd⟩ := hiW_ne_deg (n := i.val) (by omega)
      simp [hne, hd]
  refine ⟨prod_ne_zero_iff.mpr fun i _ => (hf i).1, ?_⟩
  rw [hiBasis6, natDegree_prod _ _ (fun i _ => (hf i).1)]
  have hsum : ∑ i : Fin 6, (if j.val.testBit i.val then (hiW i.val).map (algebraMap B32 E2) else 1).natDegree =
      ∑ i : Fin 6, (j.val.testBit i.val).toNat * 2 ^ i.val :=
    sum_congr rfl fun i _ => (hf i).2
  rw [hsum]
  exact bitsToNat_testBit (κ := 6) j

def hiBasis6LT (j : Fin 64) : degreeLT E2 64 :=
  ⟨hiBasis6 j, mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr ((hiBasis6_ne_deg j).2.trans_lt j.isLt)))⟩

def evalB6 : (Fin 64 → E2) →ₗ[E2] degreeLT E2 64 where
  toFun c := ∑ j : Fin 64, c j • hiBasis6LT j
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' a c := by simp [smul_sum, smul_smul]

private theorem evalB6_bijective : Function.Bijective evalB6 := by
  have hli : LinearIndependent E2 hiBasis6 :=
    CNPD.linIndep_of_natDegree hiBasis6 (fun j => (hiBasis6_ne_deg j).1) (fun j => (hiBasis6_ne_deg j).2)
  refine ⟨?_, ?_⟩
  · intro c d hcd
    have h0 : ∑ j : Fin 64, (c j - d j) • hiBasis6 j = 0 := by
      have h1 : (evalB6 (c - d)).1 = 0 := by rw [map_sub, hcd, sub_self]; rfl
      simpa [evalB6, Submodule.coe_sum, Submodule.coe_smul_of_tower, hiBasis6LT] using h1
    have hsub := Fintype.linearIndependent_iff.mp hli (fun j => c j - d j) h0
    exact funext fun j => sub_eq_zero.mp (hsub j)
  · suffices ∀ n ≤ 64, ∀ p : E2[X], p.degree < (n : ℕ) → ∃ c : Fin 64 → E2, (evalB6 c).1 = p by
      intro p
      obtain ⟨c, hc⟩ := this 64 le_rfl p.1 (mem_degreeLT.mp p.2)
      exact ⟨c, Subtype.ext hc⟩
    intro n
    induction n with
    | zero =>
      intro _ p hp
      have hp0 : p = 0 := by
        by_contra hne
        have := degree_eq_natDegree hne
        rw [this] at hp
        exact absurd (WithBot.coe_lt_coe.mp hp) (Nat.not_lt_zero _)
      exact ⟨0, by rw [map_zero, hp0]; rfl⟩
    | succ n ih =>
      intro hn p hp
      by_cases hlt : p.degree < (n : ℕ)
      · exact ih (by omega) p hlt
      · have hpne : p ≠ 0 := fun h0 => hlt (by rw [h0]; exact WithBot.bot_lt_coe n)
        have hdeg_eq : p.natDegree = n := by
          have h1 : p.natDegree < n + 1 := by
            rw [degree_eq_natDegree hpne] at hp; exact_mod_cast hp
          have h2 : ¬ p.natDegree < n := fun h => hlt (by
            rw [degree_eq_natDegree hpne]; exact_mod_cast h)
          omega
        let jn : Fin 64 := ⟨n, by omega⟩
        let a : E2 := p.leadingCoeff * (hiBasis6 jn).leadingCoeff⁻¹
        let q : E2[X] := p - C a * hiBasis6 jn
        have hqdeg : q.degree < (n : ℕ) := by
          have hbn : (hiBasis6 jn).natDegree = n := (hiBasis6_ne_deg jn).2
          have hbl : (hiBasis6 jn).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hiBasis6_ne_deg jn).1
          have hqle : q.natDegree ≤ n :=
            (natDegree_sub_le _ _).trans (max_le hdeg_eq.le ((natDegree_C_mul_le _ _).trans hbn.le))
          have hqcoeff : q.coeff n = 0 := by
            simp only [q, coeff_sub, coeff_C_mul]
            rw [show p.coeff n = p.leadingCoeff from by rw [← hdeg_eq, coeff_natDegree],
              show (hiBasis6 jn).coeff n = (hiBasis6 jn).leadingCoeff from by rw [← hbn, coeff_natDegree],
              mul_assoc, inv_mul_cancel₀ hbl, mul_one, sub_self]
          by_cases hq0 : q = 0
          · rw [hq0]; exact WithBot.bot_lt_coe n
          · rw [degree_eq_natDegree hq0]
            exact_mod_cast (show q.natDegree < n by
              by_contra hge
              have hqn : q.natDegree = n := by omega
              exact leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, hqn]; exact hqcoeff))
        obtain ⟨c, hc⟩ := ih (by omega) q hqdeg
        let d : Fin 64 → E2 := fun k => if k = jn then a else 0
        refine ⟨c + d, ?_⟩
        rw [map_add, Submodule.coe_add, hc]
        have hsingle : (evalB6 d).1 = C a * hiBasis6 jn := by
          simp only [evalB6, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, d,
            ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true,
            Submodule.coe_smul_of_tower, smul_eq_C_mul, hiBasis6LT]
        rw [hsingle]; simp [q]

def eB6 : (Fin 64 → E2) ≃ₗ[E2] degreeLT E2 64 := LinearEquiv.ofBijective evalB6 evalB6_bijective

def trunc64 : E2[X] →ₗ[E2] degreeLT E2 64 where
  toFun p := ⟨∑ n ∈ range 64, C (p.coeff n) * X ^ n,
    mem_degreeLT.mpr (deg_sum_lt _ fun n hn =>
      (degree_C_mul_X_pow_le n (p.coeff n)).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hn)))⟩
  map_add' p q := Subtype.ext (by simp [add_mul, sum_add_distrib])
  map_smul' c p := Subtype.ext (by simp [smul_eq_C_mul, mul_sum, mul_assoc])

private theorem trunc64_coe (p : degreeLT E2 64) : trunc64 p.1 = p := by
  have hlt : p.1.degree < (64 : ℕ) := mem_degreeLT.mp p.2
  have hnat : ∀ n, 64 ≤ n → p.1.coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hn))
  apply Subtype.ext
  change ∑ n ∈ range 64, C (p.1.coeff n) * X ^ n = p.1
  conv_rhs => rw [as_sum_range_C_mul_X_pow p.1]
  by_cases hle : p.1.natDegree + 1 ≤ 64
  · refine (sum_subset (range_mono hle) fun n hn hnot => ?_).symm
    rw [mem_range] at hn hnot
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  · refine sum_subset (range_mono (by omega)) fun n hn hnot => ?_
    rw [mem_range] at hn hnot
    rw [hnat n (by omega), map_zero, zero_mul]

def cBasis6 (j : Fin 64) : Dual E2 E2[X] := (LinearMap.proj j).comp (eB6.symm.toLinearMap.comp trunc64)

private theorem sum_cBasis6_eq (p : degreeLT E2 64) :
    ∑ j : Fin 64, C (cBasis6 j p.1) * hiBasis6 j = p.1 := by
  have h1 : (eB6 (eB6.symm p)).1 = p.1 := congrArg Subtype.val (eB6.apply_symm_apply p)
  conv_rhs => rw [← h1]
  change _ = (∑ j : Fin 64, (eB6.symm p j) • hiBasis6LT j).1
  rw [Submodule.coe_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [cBasis6, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
    trunc64_coe, Submodule.coe_smul_of_tower, smul_eq_C_mul, hiBasis6LT]

def hPoly (h : List E2) : degreeLT E2 64 :=
  ⟨∑ j : Fin 64, C (h.getD j 0) * hiBasis6 j,
    mem_degreeLT.mpr (deg_sum_lt _ fun j _ => deg_mul_lt (d := 0) (n := 64)
      (natDegree_C _).le (mem_degreeLT.mp (hiBasis6LT j).2) le_rfl)⟩

private theorem cBasis6_hPoly (h : List E2) (j : Fin 64) :
    cBasis6 j (hPoly h).1 = h.getD j 0 := by
  have heq : hPoly h = eB6 (fun k : Fin 64 => h.getD k 0) := by
    apply Subtype.ext
    change ∑ k : Fin 64, C (h.getD k 0) * hiBasis6 k = (∑ k : Fin 64, h.getD k 0 • hiBasis6LT k).1
    rw [Submodule.coe_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Submodule.coe_smul_of_tower, smul_eq_C_mul, hiBasis6LT]
  simp only [cBasis6, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
    trunc64_coe, heq, LinearEquiv.symm_apply_apply]

private theorem hPoly_eval (h : List E2) (hl : h.length = 64) (z : FE2) :
    (hPoly h).1.eval (scale z.toE2) = hAt (wordsF h) z := by
  unfold hAt
  have hsz : min (wordsF h).toArray.size (StepH.expand (StepH.basis base7 z) 6).size = 64 := by
    rw [expand_eq, (expA_spec _ 6).1]
    simp [wordsF, hl]
  rw [dot_eq _ _ hsz, hPoly, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C]
  have hv1 : valAt (wordsF h).toArray j.val = h.getD j.val 0 := by
    simp only [valAt, wordsF, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases h[j.val]? <;> simp [FE2.toE2_ofE2]
  have hv2 : valAt (StepH.expand (StepH.basis base7 z) 6) j.val = (hiBasis6 j).eval (scale z.toE2) := by
    rw [expand_eq, (expA_spec _ 6).2 j.val j.isLt, hiBasis6, eval_prod,
      ← Fin.prod_univ_eq_prod_range (fun i => if j.val.testBit i then valAt (StepH.basis base7 z) i else 1) 6]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [eval_map_algebraMap, basis7_eq z (by omega)]
    · rw [eval_one]
  rw [hv1, hv2]

private theorem hiBasis6_comp_vanF (j : Fin 64) :
    (hiBasis6 j).comp (vanF 10) =
      ∏ i : Fin 6, if j.val.testBit i.val then (normVanishing (10 + i.val)).map (algebraMap K E2) else 1 := by
  rw [hiBasis6, Polynomial.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← Wide17.map_vanB (by norm_num : 10 ≤ 32),
      ← Polynomial.map_comp, hiW_comp_vanB (by omega), mapWh (by omega)]
  · rw [one_comp]

private theorem prod_range_64_10_6 (f : ℕ → E2[X]) :
    ∏ x ∈ range 64, f x =
      (∏ x ∈ range 10, f x) * (∏ x ∈ range 6, f (10 + x)) * (∏ x ∈ range 48, f (16 + x)) := by
  rw [show (64 : ℕ) = 16 + 48 from rfl, prod_range_add, show (16 : ℕ) = 10 + 6 from rfl, prod_range_add]

private theorem prod_range_64_10_7 (f : ℕ → E2[X]) :
    ∏ x ∈ range 64, f x =
      (∏ x ∈ range 10, f x) * (∏ x ∈ range 7, f (10 + x)) * (∏ x ∈ range 47, f (17 + x)) := by
  rw [show (64 : ℕ) = 17 + 47 from rfl, prod_range_add, show (17 : ℕ) = 10 + 7 from rfl, prod_range_add]

private theorem novelF_mul_hiBasis6_comp (u : Bit10) (j : Fin 64) :
    novelF (bitsToNat u) * (hiBasis6 j).comp (vanF 10) =
    novelF (bitsToNat u + 1024 * j.val) := by
  rw [hiBasis6_comp_vanF, novelF, novelF, Lvm6.Subfield32.Whir.novel, Lvm6.Subfield32.Whir.novel,
    Polynomial.map_prod, Polynomial.map_prod,
    prod_range_64_10_6, prod_range_64_10_6]
  have hu : bitsToNat u < 2 ^ 10 := bitsToNat_lt u
  have hj : j.val < 64 := j.isLt
  have hlt16 : bitsToNat u + 1024 * j.val < 2 ^ 16 := by omega
  have h1 : ∏ x ∈ range 48, ((if (bitsToNat u).testBit (16 + x) then normVanishing (16 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  have h2 : ∏ x ∈ range 6, ((if (bitsToNat u).testBit (10 + x) then normVanishing (10 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  have h3 : ∏ x ∈ range 48, ((if (bitsToNat u + 1024 * j.val).testBit (16 + x) then normVanishing (16 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hlt16.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  rw [h1, h2, h3, mul_one, mul_one, mul_one, ← Fin.prod_univ_eq_prod_range (n := 6)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i _ => ?_)
  · have hi10 : i < 10 := mem_range.mp hi
    have htb : (bitsToNat u + 1024 * j.val).testBit i = (bitsToNat u).testBit i := by
      rw [add_comm, show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_two_pow_mul_add _ hu, ite_eq_left hi10]
    exact congrArg (fun b : Bool => (if b then normVanishing i else 1).map (algebraMap K E2)) htb.symm
  · have htb : (bitsToNat u + 1024 * j.val).testBit (10 + i.val) = j.val.testBit i.val := by
      rw [add_comm, show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_two_pow_mul_add _ hu,
        ite_eq_right (by omega : ¬ 10 + i.val < 10), Nat.add_sub_cancel_left]
    rw [htb]
    cases j.val.testBit i.val <;> simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]

private theorem MA_eqw : ∀ (n : ℕ) (f : List E2 → E2), MA n f →
    ∀ (r : Fin n → E2) (tail : List E2),
    f (List.ofFn r ++ tail) = ∑ u : Fin n → Bool, eqw r u * f (bl u ++ tail)
  | 0, f, _, r, tail => by
    simp [eqw, bl]
  | n + 1, f, hf, r, tail => by
    rw [List.ofFn_succ, List.cons_append, hf.1]
    have ht : (fun i : Fin n => r i.succ) = Fin.tail r := rfl
    rw [ht, MA_eqw n _ (hf.2 0) (Fin.tail r) tail, MA_eqw n _ (hf.2 1) (Fin.tail r) tail,
      mul_sum, mul_sum, PolyMultLevels.sum_cube, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [eqw, Fin.prod_univ_succ, bl, List.ofFn_succ, List.cons_append,
      Fin.cons_zero, Fin.cons_succ, Fin.tail, Bool.false_eq_true, ite_true, ite_false]
    ring

def ωStepH (cl : StackClaim6) (rs : List (Rnd E2)) (u : Bit10) : Dual E2 (E2[X] × E2) :=
  (∑ j : Fin 64,
    cl.1 (bl u ++ Lvm6.Whir.PQ.VS.cubeE 6 j.val ++ Lvm6.V.alphasE 6 rs) • cBasis6 j).comp
    (LinearMap.fst E2 E2[X] E2)

private theorem padDB_eq_22 {y : List E2} (hy : y.length = 22) : padDB y = y :=
  List.ext_getElem (by simp [padDB, hy]) fun i _ h2 => by
    simp only [padDB, List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]

private theorem w0B_apply_rot (cl : StackClaim6) (a b : List E2)
    (ha : a.length = 6) (hb : b.length = 16) :
    (w₀B cl).2 (a ++ b) = cl.1 (b ++ a) := by
  show cl.1 ((padDB (a ++ b)).drop 6 ++ (padDB (a ++ b)).take 6) = _
  rw [padDB_eq_22 (by simp [ha, hb]), List.drop_left' ha, List.take_left' ha]

private theorem cubeE_length (n j : ℕ) : (Lvm6.Whir.PQ.VS.cubeE n j).length = n := by
  rw [← Lvm6.KBB.Four.Fast.cubePtF_map, List.length_map, Lvm6.Subfield32.Fast.cubePtF_length]

private theorem alphasE_length : ∀ (n : ℕ) (rs : List (Rnd E2)), (Lvm6.V.alphasE n rs).length = n
  | 0, _ => rfl
  | n + 1, rs => by simp [Lvm6.V.alphasE, alphasE_length n rs.tail]

private theorem MA_drop : ∀ (k n : ℕ) (f : List E2 → E2), MA (k + n) f →
    ∀ (a : List E2), a.length = k → MA n (fun y => f (a ++ y))
  | 0, _, _, hf, [], _ => by simpa using hf
  | 0, _, _, _, _ :: _, ha => by simp at ha
  | _ + 1, _, _, _, [], ha => by simp at ha
  | k + 1, n, f, hf, x :: xs, ha => by
    rw [show k + 1 + n = (k + n) + 1 by omega] at hf
    exact MA_drop k n (fun y => f (x :: y)) (hf.2 x) xs (by simpa using ha)

private theorem dec_rnd_roundtrip (rs : List (Rnd E2)) :
    (rs.map StepH.rnd).map RndF.dec = rs := by
  have h : RndF.dec ∘ StepH.rnd = id := by
    funext r
    cases r
    simp [StepH.rnd, RndF.dec, FE2.toE2_ofE2]
  rw [List.map_map, h, List.map_id]

private theorem outerVal_eq_outerCalc (cl : StackClaim6) (hma : MA 22 (w₀B cl).2)
    (rs : List (Rnd E2)) (r h : List E2) (hr : r.length = 10)
    (o : Out E2) (ho1 : o.out.1 = linOut (wordsF r))
    (ho2 : o.out.2.1 = ∑ u : Bit10, eqw o.out.1 u • ωStepH cl rs u)
    (hoh : o.h = (hPoly h).1) :
    outerVal o (fun _ => 0) = outerCalc cl (rs.map StepH.rnd) (wordsF r) (wordsF h) := by
  have hma10 : MA 10 (fun y => (w₀B cl).2 (Lvm6.V.alphasE 6 rs ++ y)) :=
    Lvm6.V.MA_le 10 6 _ (MA_drop 6 16 _ (by simpa using hma) (Lvm6.V.alphasE 6 rs) (alphasE_length 6 rs))
  have hr_eq : List.ofFn (linOut (wordsF r)) = r :=
    List.ext_getElem (by simp [hr]) fun i _ h2 => by
      simp only [linOut, List.getElem_ofFn, wordsF, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some, FE2.toE2_ofE2]
  have h_sumR : outerCalc cl (rs.map StepH.rnd) (wordsF r) (wordsF h) =
      ∑ j : Fin 64, cl.1 (r ++ Lvm6.Whir.PQ.VS.cubeE 6 j.val ++ Lvm6.V.alphasE 6 rs) * h.getD j 0 := by
    unfold outerCalc
    rw [Lvm6.V.toE2_sumR _ 64, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [toE2_mul', FE2.toE2_ofE2, List.map_append, List.map_append, words_inv,
      Lvm6.KBB.Four.Fast.cubePtF_map, ← Lvm6.V.alphasE_map, dec_rnd_roundtrip]
    congr 1
    simp only [wordsF, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h[j.val]? <;> simp [FE2.toE2_ofE2]
  have hval (z : E2) (L : Dual E2 (E2[X] × E2)) (idx : Finset Bit10)
      (hL : L = ∑ u ∈ idx, eqw o.out.1 u • ωStepH cl rs u) :
      L ((hPoly h).1, z) = ∑ u ∈ idx, ∑ j : Fin 64, eqw o.out.1 u *
        (cl.1 (bl u ++ Lvm6.Whir.PQ.VS.cubeE 6 j.val ++ Lvm6.V.alphasE 6 rs) * h.getD j 0) := by
    rw [hL, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, ωStepH, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.sum_apply, cBasis6_hPoly, mul_sum]
  rw [h_sumR, outerVal, hoh]
  refine (hval _ _ univ ho2).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have h1 := MA_eqw 10 _ hma10 (linOut (wordsF r)) (Lvm6.Whir.PQ.VS.cubeE 6 j.val)
  rw [hr_eq, w0B_apply_rot cl _ _ (alphasE_length 6 rs) (by simp [hr, cubeE_length])] at h1
  rw [ho1, h1]
  refine sum_congr rfl fun u _ =>
    congrArg (eqw (linOut (wordsF r)) u * ·)
      (w0B_apply_rot cl _ _ (alphasE_length 6 rs) (by simp [bl, cubeE_length])).symm

private theorem claim_eq_foldsW (cl : StackClaim6) (hma : MA 22 (w₀B cl).2)
    (rs : List (Rnd E2)) (hi : List E2) (σ : Sp) (hs : stdSplit σ) (f : Input)
    (hclaim : ∑ u : Bit10, ωStepH cl rs u
        (PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X]), 0) = foldsC 6 rs cl.2) :
    ∃ (cRe cIm : Fin 65536 → K),
      let Ulow := σ.word bFmt f
      let Ufull : Tup E2 0 := fun _ =>
        (∑ x : Fin 65536, C (⟨cRe x, cIm x⟩ : E2) * novelF x.val) + highF 16 6 hi
      Ufull lane0 = Ulow + highF 16 6 hi ∧
      (∀ j : Fin (2 ^ 25),
        Ulow.eval (dom0 j) = ⟨encN Lvm6.Subfield32.point cRe j.val, encN Lvm6.Subfield32.point cIm j.val⟩) ∧
      DegLE (2 ^ 16 - 1 + 6) Ufull ∧
      foldsW 6 rs (W0 cl) Ufull = foldsC 6 rs cl.2 := by
  let Ulow := σ.word bFmt f
  let cRe : Fin 65536 → K := fun x => (lowMsgF 16 Ulow ((bitsEquiv 16).symm x)).re
  let cIm : Fin 65536 → K := fun x => (lowMsgF 16 Ulow ((bitsEquiv 16).symm x)).im
  let Ufull : Tup E2 0 := fun _ =>
    (∑ x : Fin 65536, C (⟨cRe x, cIm x⟩ : E2) * novelF x.val) + highF 16 6 hi
  refine ⟨cRe, cIm, ?_⟩
  have hUlow_eq : Ulow = ∑ u : Bit10, ∑ j : Fin 64,
      C (cBasis6 j (PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X]))) *
        novelF (bitsToNat u + 1024 * j.val) := by
    have hfold : Ulow = ∑ u : Bit10, novelF (bitsToNat u) *
        (PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X])).comp (vanF 10) := by
      unfold Ulow Split.word Split.asm PolyMultLevels.fold
      simp only [Polynomial.map_sum, Polynomial.map_mul, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [hs.2 u, mapLow u, Polynomial.sum_comp]
      simp_rw [mul_left_comm (C (bFmt _)) (novelF (bitsToNat u))]
      rw [← mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [C_mul_comp, aeval_eq_comp, Polynomial.map_comp, Algebra.algebraMap_self, Polynomial.map_id,
        hs.1, Wide17.map_vanB (by norm_num : 10 ≤ 32)]
    rw [hfold]
    refine sum_congr rfl fun u _ => ?_
    have hdeg : (PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X])).degree < 64 := by
      unfold PolyMultLevels.fold
      refine deg_sum_lt _ fun a _ => deg_mul_lt (d := 0) (n := 64) (natDegree_C _).le
        (lt_of_le_of_lt degree_map_le (mem_degreeLT.mp (f (a, u)).2)) le_rfl
    have hrep : ∑ j : Fin 64, C (cBasis6 j (PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X]))) * hiBasis6 j =
        PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X]) :=
      sum_cBasis6_eq ⟨PolyMultLevels.fold bFmt fun a => (f (a, u) : B32[X]), mem_degreeLT.mpr hdeg⟩
    conv_lhs => rw [← hrep]
    rw [Polynomial.sum_comp, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [C_mul_comp, mul_left_comm, novelF_mul_hiBasis6_comp]
  let split16 : (Fin 16 → Bool) ≃ Bit10 × Fin 64 :=
    { toFun := fun c => (fun k => c (Fin.castAdd 6 k),
        ⟨bitsToNat (fun k : Fin 6 => c (Fin.natAdd 10 k)), bitsToNat_lt _⟩)
      invFun := fun uj k => if h : k.val < 10 then uj.1 ⟨k.val, h⟩ else uj.2.val.testBit (k.val - 10)
      left_inv := fun c => funext fun k => by
        by_cases h : k.val < 10
        · simp [h]
        · simp only [dite_eq_right h]
          have h10 : k.val - 10 < 6 := by omega
          have := testBit_bitsToNat (fun i : Fin 6 => c (Fin.natAdd 10 i)) ⟨k.val - 10, h10⟩
          simpa [Fin.natAdd, show 10 + (k.val - 10) = k.val by omega] using this
      right_inv := fun ⟨u, j⟩ => Prod.ext (funext fun k => by simp [Fin.castAdd]) (Fin.ext (by
        simp only [Fin.natAdd, show ∀ k : Fin 6, ¬ 10 + k.val < 10 from fun _ => by omega,
          dite_false, Nat.add_sub_cancel_left]
        exact bitsToNat_testBit (κ := 6) j)) }
  have hsplit_nat : ∀ c : Fin 16 → Bool,
      bitsToNat c = bitsToNat (split16 c).1 + 1024 * (split16 c).2.val := fun c => by
    rw [Lvm6.Subfield32.Whir.bitsToNat, Fin.sum_univ_add (a := 10) (b := 6)]
    congr 1
    rw [show (split16 c).2.val = bitsToNat (fun k : Fin 6 => c (Fin.natAdd 10 k)) from rfl,
      Lvm6.Subfield32.Whir.bitsToNat, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]; ring
  have hsplit_bl : ∀ c : Fin 16 → Bool,
      bl c = bl (split16 c).1 ++ Lvm6.Whir.PQ.VS.cubeE 6 (split16 c).2.val := fun c => by
    apply List.ext_getElem
    · simp [bl, cubeE_length]
    · intro k h1 _
      have hk16 : k < 16 := by simpa [bl] using h1
      simp only [bl, List.getElem_ofFn]
      by_cases hk10 : k < 10
      · rw [List.getElem_append_left (by simp [hk10])]
        simp only [List.getElem_ofFn, split16, Equiv.coe_fn_mk, Fin.castAdd_mk]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, ← Lvm6.KBB.Four.Fast.cubePtF_map, List.getElem_map, cubePtF,
          List.getElem_ofFn, split16, Equiv.coe_fn_mk]
        have hk6 : k - 10 < 6 := by omega
        rw [testBit_bitsToNat _ ⟨k - 10, hk6⟩]
        have hidx : Fin.natAdd 10 ⟨k - 10, hk6⟩ = ⟨k, hk16⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hidx]
        cases c ⟨k, hk16⟩ <;> simp
  have hUlow_msg : Ulow = msgPolyF 16 (fun c =>
      cBasis6 (split16 c).2 (PolyMultLevels.fold bFmt fun a => (f (a, (split16 c).1) : B32[X]))) := by
    rw [hUlow_eq, ← Fintype.sum_prod_type', ← split16.sum_comp, msgPolyF]
    refine sum_congr rfl fun c _ => ?_
    rw [hsplit_nat c, smul_eq_C_mul]
  have hlow_eq : lowMsgF 16 Ulow = fun c =>
      cBasis6 (split16 c).2 (PolyMultLevels.fold bFmt fun a => (f (a, (split16 c).1) : B32[X])) := by
    rw [hUlow_msg]
    simpa using Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add (κ := 16) (by norm_num)
      (fun c => cBasis6 (split16 c).2 (PolyMultLevels.fold bFmt fun a => (f (a, (split16 c).1) : B32[X]))) 0
  have hUlow_sum : (∑ x : Fin 65536, C (⟨cRe x, cIm x⟩ : E2) * novelF x.val) = Ulow := by
    change (∑ x : Fin (2 ^ 16), C (⟨cRe x, cIm x⟩ : E2) * novelF x.val) = Ulow
    have heta : ∀ x : Fin (2 ^ 16), (⟨cRe x, cIm x⟩ : E2) = lowMsgF 16 Ulow ((bitsEquiv 16).symm x) :=
      fun _ => rfl
    simp_rw [heta]
    rw [← (bitsEquiv 16).sum_comp]
    simp only [Equiv.symm_apply_apply, bitsEquiv_val, hlow_eq, ← smul_eq_C_mul]
    exact hUlow_msg.symm
  have hfull_eq : Ufull lane0 = Ulow + highF 16 6 hi := by
    show (∑ x : Fin 65536, C (⟨cRe x, cIm x⟩ : E2) * novelF x.val) + highF 16 6 hi = _
    rw [hUlow_sum]
  refine ⟨hfull_eq, fun j => ?_, fun _ => ?_, ?_⟩
  · change Ulow.eval (dom0 j) = _
    rw [← hUlow_sum, eval_finsetSum]
    have hterm : ∀ x : Fin 65536,
        (C (⟨cRe x, cIm x⟩ : E2) * novelF x.val).eval (dom0 j) =
        ⟨cRe x * (novelX Lvm6.Subfield32.point x.val).eval (Lvm6.Subfield32.point j.val),
         cIm x * (novelX Lvm6.Subfield32.point x.val).eval (Lvm6.Subfield32.point j.val)⟩ := fun x => by
      rw [eval_mul, eval_C, novelF,
        ← Lvm6.Subfield32.X.novelX_ptK (lt_trans x.isLt (by norm_num)),
        show dom0 j = algebraMap K E2 (Lvm6.Subfield32.point j.val) from rfl,
        eval_map_algebraMap, aeval_algebraMap_apply]
      apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    simp_rw [hterm]
    apply QuadraticAlgebra.ext
    · rw [re_sum]; simp [encN]
    · rw [im_sum]; simp [encN]
  · show (Ufull lane0).natDegree ≤ 2 ^ 16 - 1 + 6
    rw [hfull_eq]
    have hUdeg : Ulow.natDegree ≤ 2 ^ 16 - 1 := by
      have hlt : Ulow.degree < (65536 : ℕ) := word_lt σ f
      rcases (deg_lt_iff _ _).mp hlt with h0 | hd
      · rw [h0, natDegree_zero]; omega
      · omega
    exact (natDegree_add_le _ _).trans (max_le (by omega)
      (Lvm6.Subfield32.Deployed.natDegree_highF_le (κ := 16) (ℓ := 6) (by norm_num) (by norm_num) (by norm_num) hi))
  · rw [← den_wFolds WtE 6 rs (w₀B cl)]
    change Lvm6.Subfield32.Deployed.denE (m := 0) 16 (wFolds WtE 6 rs (w₀B cl)).2 Ufull = _
    simp only [Lvm6.Subfield32.Deployed.denE, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_subsingleton _ lane0, bl, List.ofFn_zero, List.nil_append]
    rw [Lvm6.Subfield32.Fast.wFolds_eq 6 rs (w₀B cl) (Lvm6.V.MA_le 6 16 _ (by simpa using hma)), hfull_eq,
      map_add, Lvm6.Subfield32.Deployed.lowMsgF_highF (by norm_num) hi, add_zero, hlow_eq]
    rw [← split16.symm.sum_comp, Fintype.sum_prod_type, ← hclaim]
    refine sum_congr rfl fun u _ => ?_
    simp only [ωStepH, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    have hbl : bl (split16.symm (u, j)) = bl u ++ Lvm6.Whir.PQ.VS.cubeE 6 j.val := by
      simpa using hsplit_bl (split16.symm (u, j))
    change (w₀B cl).2 (Lvm6.V.alphasE 6 rs ++ bl (split16.symm (u, j))) * _ = _
    rw [hbl, w0B_apply_rot cl _ _ (alphasE_length 6 rs) (by simp [bl, cubeE_length]),
      Equiv.apply_symm_apply]

private theorem toK_bFmt_coord (e : E2) (t : Fin 4) :
    toK (bFmt.coord t e) = Lvm6.StepH.IR.coordE2 e t.val := by
  apply (algebraMap K E2).injective
  rw [toK_emb, ← coe_B32, BLD.bFmt_coord_code]
  congr 1
  have hre := BLD.decode_lt e.re
  have him := BLD.decode_lt e.im
  fin_cases t
  · simp [BLD.codeHalf, Lvm6.StepH.IR.coordE2]
  · simp only [BLD.codeHalf, Lvm6.StepH.IR.coordE2, show (1 : ℕ) < 2 by norm_num, ↓reduceIte,
      show 32 * (1 % 2) = 32 by norm_num]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp [BLD.codeHalf, Lvm6.StepH.IR.coordE2]
  · simp only [BLD.codeHalf, Lvm6.StepH.IR.coordE2, show ¬ (3 : ℕ) < 2 by norm_num, ↓reduceIte,
      show 32 * (3 % 2) = 32 by norm_num]
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem atom_map_toK (σ : Sp) (hs : stdSplit σ) (u : Bit17) :
    (atom σ u).map toK = novelX Lvm6.Subfield32.point (bitsToNat u) := by
  apply Polynomial.map_injective (algebraMap K E2) (algebraMap K E2).injective
  rw [Polynomial.map_map, show (algebraMap K E2).comp toK = algebraMap B32 E2 from RingHom.ext toK_emb]
  have e : atom σ u = lowPoly (lo u) * aeval σ.sg (hiPoly u) := by
    simp only [atom, Split.asm, apply_ite (aeval σ.sg), map_zero, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true, hs.2]
  rw [e, Polynomial.map_mul, mapLow (lo u), aeval_eq_comp, Polynomial.map_comp,
    Algebra.algebraMap_self, Polynomial.map_id, hs.1, Wide17.map_vanB (by norm_num : 10 ≤ 32)]
  have hhi : ((hiPoly u).map (algebraMap B32 E2)).comp (vanF 10) =
      ∏ i : Fin 7, if u (Fin.natAdd 10 i) then (normVanishing (10 + i.val)).map (algebraMap K E2) else 1 := by
    rw [hiPoly, Polynomial.map_prod, Polynomial.prod_comp]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [← Wide17.map_vanB (by norm_num : 10 ≤ 32),
        ← Polynomial.map_comp, hiW_comp_vanB (by omega), mapWh (by omega)]
    · rw [Polynomial.map_one, one_comp]
  have hu64 : bitsToNat u < 2 ^ 64 := lt_trans (bitsToNat_lt u) (by norm_num)
  rw [hhi, Lvm6.Subfield32.X.novelX_ptK hu64]
  rw [novelF, Lvm6.Subfield32.Whir.novel, Lvm6.Subfield32.Whir.novel,
    Polynomial.map_prod, Polynomial.map_prod,
    prod_range_64_10_7, prod_range_64_10_7]
  have hu : bitsToNat u < 2 ^ 17 := bitsToNat_lt u
  have hlo : bitsToNat (lo u) < 2 ^ 10 := bitsToNat_lt (lo u)
  have h1 : ∏ x ∈ range 47, ((if (bitsToNat (lo u)).testBit (17 + x) then normVanishing (17 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hlo.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  have h2 : ∏ x ∈ range 7, ((if (bitsToNat (lo u)).testBit (10 + x) then normVanishing (10 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hlo.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  have h3 : ∏ x ∈ range 47, ((if (bitsToNat u).testBit (17 + x) then normVanishing (17 + x) else 1).map
      (algebraMap K E2)) = 1 := prod_eq_one fun x _ => by
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]
  rw [h1, h2, h3, mul_one, mul_one, mul_one, ← Fin.prod_univ_eq_prod_range (n := 7)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i _ => ?_)
  · have hi10 : i < 10 := mem_range.mp hi
    have htb : (bitsToNat (lo u)).testBit i = (bitsToNat u).testBit i := by
      rw [testBit_bitsToNat (lo u) ⟨i, hi10⟩, testBit_bitsToNat u ⟨i, by omega⟩]; rfl
    exact congrArg (fun b : Bool => (if b then normVanishing i else 1).map (algebraMap K E2)) htb
  · rw [← Fin.val_natAdd 10 i, testBit_bitsToNat u (Fin.natAdd 10 i)]
    cases u (Fin.natAdd 10 i) <;> simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_one]

private theorem tableB_eq_unpackGVec (σ : Sp) (hs : stdSplit σ) {U : Tup E2 5}
    {Tc : Lvm6.Subfield32.X.CT E2 5} (hRep : Lvm6.Subfield32.X.RepT 549 Tc U)
    (u : Bit17) (hu : bitsToNat u < 69888) :
    toK (tableB σ U u) = Lvm6.StepH.IR.unpackGVec (gColsOf Tc) ⟨bitsToNat u, hu⟩ := by
  set k := bitsToNat u
  have hc_lt : k / 128 < 546 := by omega
  have hr_eq : Unfolded.rowIndex (Wide17.unr k) = k % 128 := by
    have h := congrArg Fin.val (Equiv.apply_symm_apply (Equiv.ofBijective Wide17.ri Wide17.ri_bij)
      ⟨k % 128, Nat.mod_lt _ (by norm_num)⟩)
    exact h
  rcases hpair : Wide17.unr k with ⟨row, t⟩
  rw [hpair] at hr_eq
  change 4 * bitsToNat row + t.val = k % 128 at hr_eq
  have htab : tableB σ U u = bFmt.coord t (Tc row (k / 128)) := by
    apply (algebraMap B32 E2).injective
    unfold tableB
    rw [← lowMap σ hs, hpair]
    change lowMsgF 10 ((coordPoly bFmt (U row) t).map (algebraMap B32 E2)) (Wide17.bv10 (k / 128)) = _
    have hcp : coordPoly bFmt (U row) t =
        ∑ x : Fin 550, C (bFmt.coord t (Tc row x)) * lowPoly (Wide17.bv10 x.val) := by
      refine Polynomial.ext fun i => ?_
      have hrepr_sum : (bFmt.repr (∑ x : Fin 550, (C (Tc row x) * novM Lvm6.Subfield32.point x.val).coeff i)) t =
          ∑ x : Fin 550, (bFmt.repr ((C (Tc row x) * novM Lvm6.Subfield32.point x.val).coeff i)) t := by
        rw [map_sum]
        generalize (univ : Finset (Fin 550)) = s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [coeff_coordPoly, hRep row, finsetSum_coeff, finsetSum_coeff, hrepr_sum]
      refine sum_congr rfl fun x _ => ?_
      have hx10 : x.val < 1024 := by omega
      have hnov : (novM Lvm6.Subfield32.point x.val : E2[X]) =
          (lowPoly (Wide17.bv10 x.val)).map (algebraMap B32 E2) := by
        rw [Lvm6.Subfield32.X.novM_eq_novelF (lt_trans x.isLt (by norm_num)), mapLow,
          Wide17.bitsToNat_bv10 hx10]
      rw [hnov, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm (Tc row x), ← Algebra.smul_def,
        map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, Basis.coord_apply]
    rw [hcp, Polynomial.map_sum, map_sum, Finset.sum_apply]
    have hterm : ∀ x : Fin 550,
        lowMsgF 10 ((C (bFmt.coord t (Tc row x)) * lowPoly (Wide17.bv10 x.val)).map (algebraMap B32 E2))
          (Wide17.bv10 (k / 128)) =
        if x.val = k / 128 then algebraMap B32 E2 (bFmt.coord t (Tc row x)) else 0 := fun x => by
      have hx10 : x.val < 1024 := by omega
      rw [Polynomial.map_mul, map_C, mapLow, Wide17.bitsToNat_bv10 hx10, ← smul_eq_C_mul,
        map_smul, Wide17.lowMsgF_novelF hx10, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases heq : x.val = k / 128
      · rw [ite_eq_left heq, ite_eq_left (by rw [heq]), mul_one]
      · have hne : Wide17.bv10 (k / 128) ≠ Wide17.bv10 x.val := fun h => heq (by
          have := congrArg bitsToNat h
          rw [Wide17.bitsToNat_bv10 (by omega), Wide17.bitsToNat_bv10 hx10] at this
          exact this.symm)
        rw [ite_eq_right heq, ite_eq_right hne, mul_zero]
    simp_rw [hterm]
    rw [sum_eq_single ⟨k / 128, by omega⟩]
    · simp
    · intro x _ hx; rw [ite_eq_right (fun h => hx (Fin.ext h))]
    · simp
  rw [htab, toK_bFmt_coord]
  dsimp only [Lvm6.StepH.IR.unpackGVec, gColsOf]
  have hq_lt : (k % 128) / 2 < 64 := by omega
  have ht4 : t.val < 4 := t.isLt
  rw [ite_eq_left hq_lt]
  have hrow_eq : (fun j : Fin 5 => ((k % 128) / 2 / 2).testBit j.val) = row := by
    funext j
    have hdiv : (k % 128) / 2 / 2 = bitsToNat row := by omega
    rw [hdiv, testBit_bitsToNat]
  rw [hrow_eq]
  have hdiv : bitsToNat u / 128 = k / 128 := rfl
  have hfin : (⟨(bitsToNat u % 128) / 2 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) =
      ⟨t.val / 2, by omega⟩ := Fin.ext (by change (k % 128) / 2 % 2 = t.val / 2; omega)
  have hmod2u : bitsToNat u % 128 % 2 = t.val % 2 := by change k % 128 % 2 = t.val % 2; omega
  rw [hdiv, hfin, hmod2u]
  fin_cases t
  · change Lvm6.StepH.IR.coordE2 _ 0 = _; simp only [Lvm6.StepH.IR.coordE2, show (0 : ℕ) < 2 by norm_num,
      show (0 : ℕ) % 2 = 0 by norm_num, ↓reduceIte]; exact congrArg (fun z : K => point (Subfield32.decode z.toUInt64.toNat % 4294967296)) (Lvm6.X.coord0_E2 _).symm
  · change Lvm6.StepH.IR.coordE2 _ 1 = _; simp only [Lvm6.StepH.IR.coordE2, show (1 : ℕ) < 2 by norm_num,
      show (1 : ℕ) % 2 ≠ 0 by norm_num, ↓reduceIte]; exact congrArg (fun z : K => point (Subfield32.decode z.toUInt64.toNat / 4294967296)) (Lvm6.X.coord0_E2 _).symm
  · change Lvm6.StepH.IR.coordE2 _ 2 = _; simp only [Lvm6.StepH.IR.coordE2, show ¬ (2 : ℕ) < 2 by norm_num,
      show (2 : ℕ) % 2 = 0 by norm_num, ↓reduceIte]; exact congrArg (fun z : K => point (Subfield32.decode z.toUInt64.toNat % 4294967296)) (Lvm6.X.coord1_E2 _).symm
  · change Lvm6.StepH.IR.coordE2 _ 3 = _; simp only [Lvm6.StepH.IR.coordE2, show ¬ (3 : ℕ) < 2 by norm_num,
      show (3 : ℕ) % 2 ≠ 0 by norm_num, ↓reduceIte]; exact congrArg (fun z : K => point (Subfield32.decode z.toUInt64.toNat / 4294967296)) (Lvm6.X.coord1_E2 _).symm

private theorem domBEquiv_toK (p : Fin (2 ^ 25)) :
    toK (domBEquiv 25 (by decide) p : B32) = Lvm6.Subfield32.point p.val := by
  apply (algebraMap K E2).injective
  rw [toK_emb, ← coe_B32]
  exact domB_coe 25 (by decide) p

private theorem decoded_eval_eq_unpackGVec (σ : Sp) (hs : stdSplit σ) {U : Tup E2 5}
    {Tc : Lvm6.Subfield32.X.CT E2 5} (hRep : Lvm6.Subfield32.X.RepT 549 Tc U) (p : Fin (2 ^ 25)) :
    toK (ev (decoded σ (tableB σ U)) (domBEquiv 25 (by decide) p)) =
      encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec (gColsOf Tc)) p.val := by
  have hev : ∀ P : B32[X], toK (ev P (domBEquiv 25 (by decide) p)) =
      (P.map toK).eval (Lvm6.Subfield32.point p.val) := fun P => by
    rw [ev, Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.eval_map_apply, domBEquiv_toK p]
  rw [hev, decoded, Polynomial.map_sum, eval_finsetSum, encN]
  rw [← Finset.sum_filter_of_ne (p := fun u : Bit17 => bitsToNat u < 69888) fun u _ hne => by
    by_contra hge
    apply hne
    rw [cellUnit, ite_eq_right hge, zero_mul, Polynomial.map_zero, eval_zero]]
  refine Finset.sum_bij (fun u hu => ⟨bitsToNat u, (mem_filter.mp hu).2⟩)
    (fun _ _ => mem_univ _)
    (fun u1 _ u2 _ h => (bitsEquiv 17).injective (Fin.ext (by
      rw [bitsEquiv_val, bitsEquiv_val]; exact congrArg Fin.val h)))
    (fun k _ => by
      have hbv : bitsToNat ((bitsEquiv 17).symm ⟨k.val, lt_trans k.isLt (by norm_num)⟩) = k.val := by
        rw [← bitsEquiv_val, Equiv.apply_symm_apply]
      exact ⟨(bitsEquiv 17).symm ⟨k.val, lt_trans k.isLt (by norm_num)⟩,
        mem_filter.mpr ⟨mem_univ _, hbv.symm ▸ k.isLt⟩, Fin.ext hbv⟩)
    (fun u hu => ?_)
  have hk : bitsToNat u < 69888 := (mem_filter.mp hu).2
  rw [cellUnit, ite_eq_left hk, Polynomial.map_mul, map_C, eval_mul, eval_C,
    atom_map_toK σ hs, mul_comm, tableB_eq_unpackGVec σ hs hRep u hk,
    Algebra.algebraMap_self, RingHom.id_apply]

private theorem encN_hi6 (N : ℕ) (hN : 65542 ≤ N) (g : ℕ → K) (p : ℕ) :
    (∑ s ∈ range 6, g s * (novelX Lvm6.Subfield32.point (2 ^ 16 + s)).eval (Lvm6.Subfield32.point p)) =
      encN Lvm6.Subfield32.point (fun x : Fin N => if 65536 ≤ x.val ∧ x.val < 65542 then g (x.val - 65536) else 0) p := by
  unfold encN
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hinj6 : Set.InjOn (fun s : Fin 6 => (⟨2 ^ 16 + s.val, by omega⟩ : Fin N)) ↑(univ : Finset (Fin 6)) :=
    fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_subset (s₁ := (univ : Finset (Fin 6)).image fun s => (⟨2 ^ 16 + s.val, by omega⟩ : Fin N)) (subset_univ _)]
  · rw [Finset.sum_image hinj6]
    refine sum_congr rfl fun s _ => ?_
    rw [ite_eq_left (by omega : 65536 ≤ 2 ^ 16 + s.val ∧ 2 ^ 16 + s.val < 65542),
      show 2 ^ 16 + s.val - 65536 = s.val by omega]
  · intro x _ hnot
    have hne : ¬ (65536 ≤ x.val ∧ x.val < 65542) := fun h =>
      hnot (mem_image.mpr ⟨⟨x.val - 65536, by omega⟩, mem_univ _,
        Fin.ext (show 2 ^ 16 + (x.val - 65536) = x.val by omega)⟩)
    rw [ite_eq_right hne, zero_mul]

private theorem hiEval_eq_highF (hi : List E2) (p : Fin (2 ^ 25)) :
    (highF 16 6 hi).eval (dom0 p) = Lvm6.StepH.IR.hiEval hi p.val := by
  have hvan : ∀ s < 6, (vanNF 16 * novelF s : E2[X]) = novelF (2 ^ 16 + s) := fun s hs => by
    rw [vanNF, novelF, novelF,
      Lvm6.Subfield32.X.novel_two_pow_add (by norm_num : 16 < 64) (by omega : s < 2 ^ 16),
      Polynomial.map_mul, mul_comm]
  rw [highF, mul_sum, eval_finsetSum]
  have hterm : ∀ s ∈ range 6,
      (vanNF 16 * (C (hi.getD s 0) * novelF s)).eval (dom0 p) =
      ⟨(hi.getD s 0).re * (novelX Lvm6.Subfield32.point (2 ^ 16 + s)).eval (Lvm6.Subfield32.point p.val),
       (hi.getD s 0).im * (novelX Lvm6.Subfield32.point (2 ^ 16 + s)).eval (Lvm6.Subfield32.point p.val)⟩ := fun s hs => by
    have hs6 := mem_range.mp hs
    have hss64 : 2 ^ 16 + s < 2 ^ 64 := lt_of_lt_of_le (show 2 ^ 16 + s < 65542 by omega) (by norm_num)
    rw [mul_left_comm, hvan s hs6, eval_mul, eval_C,
      novelF, ← Lvm6.Subfield32.X.novelX_ptK hss64,
      show dom0 p = algebraMap K E2 (Lvm6.Subfield32.point p.val) from rfl,
      eval_map_algebraMap, aeval_algebraMap_apply]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [sum_congr rfl hterm]
  unfold Lvm6.StepH.IR.hiEval Lvm6.StepH.IR.hiReVec Lvm6.StepH.IR.hiImVec
  apply QuadraticAlgebra.ext
  · rw [re_sum]; dsimp only; exact encN_hi6 (2 ^ 25) (by norm_num) (fun s => (hi.getD s 0).re) p.val
  · rw [im_sum]; dsimp only; exact encN_hi6 (2 ^ 25) (by norm_num) (fun s => (hi.getD s 0).im) p.val

private theorem rowWord_eq_f6_hiEval (rs : List (Rnd E2)) (hi : List E2) (cs : Caps)
    (wd : ℕ) (Wc : LeanVM.Protocol.Compile.Word) (hc0 : cs[0]? = some (25, wd, Wc))
    (p : Fin (2 ^ 25)) :
    rowWord (rs.map StepH.rnd) (wordsF hi) (firstW cs) (domBEquiv 25 (by decide) p) =
      foldsQ dom0 6 rs (Q0 cs) lane0 p + Lvm6.StepH.IR.hiEval hi p.val := by
  have hfw : firstW cs = Wc := by simp [firstW, List.getD_eq_getElem?_getD, hc0]
  rw [rowWord, Equiv.symm_apply_apply, hfw]
  have hv := Lvm6.Subfield32.Fast.valsE_eq true 25 6 16 (by norm_num) (by norm_num) (by norm_num)
    (rs.map StepH.rnd) (wordsF hi) (fun _ : Fin 1 => p) [Wc p.val] 0 p.val rfl
    (fun s => FE2.ofE2 (laneVal true (Wc p.val) s)) (fun s => by simp [rowAt, FE2.toE2_ofE2])
  rw [dec_rnd_roundtrip, words_inv] at hv
  have hvr : Vrow (rs.map StepH.rnd) (wordsF hi) p.val (Wc p.val) =
      (Lvm6.Subfield32.Fast.valAtF 16 6 (rs.map StepH.rnd) (wordsF hi) p.val
        (fun s => FE2.ofE2 (laneVal true (Wc p.val) s))).toE2 := rfl
  rw [hvr, ← hv, valsE, Lvm6.Subfield32.Deployed.foldsQ_eq_foldRowE, e2_sub_eq_add, hiEval_eq_highF]
  refine congrArg (· + Lvm6.StepH.IR.hiEval hi p.val)
    (congrArg (fun g => Lvm6.Subfield32.Deployed.foldRowE (dom0 p) 6 rs g lane0) (_root_.funext fun v => ?_))
  simp only [Q0, Lvm6.Subfield32.Deployed.wordE, hc0, rowAt, Fin.val_zero, List.getD_cons_zero]
  rw [Nat.mod_eq_of_lt p.isLt]

/-! ### Part 2: Monadic `FH` Helpers, `afterFH`, and `sampleFH` -/

private theorem vp_bind_assoc {α β γ : Type} (p : VerifierProgram α)
    (f : α → VerifierProgram β) (g : β → VerifierProgram γ) :
    ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) :=
  VerifierProgram.bind_assoc p f g

private theorem allRS_commits : ∀ {l : List Ev}, BLD.AllRS l → commits l = []
  | [], _ => rfl
  | e :: es, h => by
    have he := h e (List.mem_cons_self ..)
    have hes : BLD.AllRS es := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases he with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [commits, allRS_commits hes]

private theorem queryOpenings_run {i : ℕ} {ps : List ℕ} {l : List Ev} {rows : List (List K)}
    (h : (VerifierProgram.queryOpenings i ps).after l = some (.ret rows)) :
    l = [.query rows] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.queryOpenings, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.queryOpenings, VerifierProgram.after] at h
    rename_i rs
    obtain ⟨rfl, hr⟩ := after_ret_eq h
    cases hr; rfl

private theorem e2Reads_eq_readFs : ∀ k, e2Reads k = readFs chalE2 k
  | 0 => rfl
  | k + 1 => by
    show (e2Read >>= fun x => e2Reads k >>= fun xs => pure (x :: xs)) =
      (readF chalE2 >>= fun x => readFs chalE2 k >>= fun xs => pure (x :: xs))
    simp only [e2Reads_eq_readFs k]; rfl

private theorem e2Reads_run : ∀ (k : ℕ) {l : List Ev} {xs : List E2},
    (e2Reads k).after l = some (.ret xs) →
    l.length = k ∧ xs.length = k ∧ commits l = [] ∧
      ∀ i < k, Lvm6.StepH.Fill.readAt l i (xs.getD i 0)
  | 0, l, xs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    cases h2
    exact ⟨rfl, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, l, xs, h => by
    obtain ⟨x, l₁, l₂, rfl, h1, h2⟩ := BLD.abr h
    obtain ⟨e, rfl, rfl⟩ := e2Read_run h1
    obtain ⟨ys, l₃, l₄, rfl, h3, h4⟩ := BLD.abr h2
    obtain ⟨rfl, rfl⟩ := BLD.pure_run h4
    obtain ⟨hl, hxl, hcm, hra⟩ := e2Reads_run k h3
    simp only [List.append_nil, List.singleton_append]
    refine ⟨by simp [hl], by simp [hxl], by simp [commits, hcm], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨e, rfl, rfl⟩
    | succ i => exact hra i (by omega)

private theorem drawsE2_run (n : ℕ) {l : List Ev} {sv : List E2}
    (h : (drawsE2 n).after l = some (.ret sv)) :
    l.length = n ∧ sv.length = n ∧ commits l = [] ∧
      ∀ i < n, Lvm6.StepH.Fill.sampleAt l i (sv.getD i 0) := by
  have heq : drawsE2 n = drawN n (fun cs => .ret (cs.map e2OfE)) := by
    have hr : ∀ p : VerifierProgram (List E2), p.bind VerifierProgram.ret = p := fun p => by
      induction p <;> simp_all [VerifierProgram.bind]
    exact (hr _).symm.trans (drawN_eq VerifierProgram.ret n).symm
  rw [heq] at h
  obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run n l h
  obtain ⟨rfl, hret⟩ := after_ret_eq hf
  have hsv : sv = cs.map e2OfE := VerifierProgram.ret.inj hret
  subst hsv
  simp only [List.append_nil]
  refine ⟨by simp [hlen], by simp [hlen], commits_map_sample cs, fun i hi => ?_⟩
  refine ⟨cs[i]'(by omega), ?_, ?_⟩
  · simp [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < cs.length)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : i < cs.length)]

private def readScalarASpec : ASpecFam VerifierProgram.readScalar (fun _ => True) (fun _ _ => True) εIB_enn :=
  ASpecFam.ofNoQuery
    (fun l i ps k h => by
      cases l with
      | nil => simp [VerifierProgram.readScalar, VerifierProgram.after] at h
      | cons e es => cases e <;> cases es <;> simp [VerifierProgram.readScalar, VerifierProgram.after] at h)
    (reach_noGrind_zero (fun _ => trivial))
    (Spec.readE (Post := fun _ _ => True) (fun _ _ _ => trivial) bot_le)

private def sepASpec : ASpecFam chalE2.sep (fun _ => True) (fun _ _ => True) εIB_enn :=
  ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2.sepSpec (fun _ => True) εIB_enn 0)

private def e2ReadsASpec (k : ℕ) : ASpecFam (e2Reads k) (fun _ => True) (fun _ _ => True) εIB_enn := by
  rw [e2Reads_eq_readFs]
  exact Wide17.readsA (fun _ => True) k

private theorem finPQP_noCommit (w : HW) (t : E2) (s : HS) (v : List E2)
    (l : List Ev) (b : Bool) (h : (finPQP chalE2T HFin w t s v).after l = some (.ret b)) :
    commits l = [] := by
  unfold finPQP termPQ at h
  obtain ⟨bo, l1, l2, rfl, h1, h2⟩ := BLD.abr h
  obtain ⟨γv, l3, l4, rfl, h3, h4⟩ := BLD.abr h2
  obtain ⟨rv, l5, l6, rfl, h5, h6⟩ := BLD.abr h4
  obtain ⟨_, lsep, l7, rfl, hsep, h7⟩ := BLD.abr h6
  obtain ⟨qv, lq, l8, rfl, hq, h8⟩ := BLD.abr h7
  obtain ⟨rows, l9, l10, rfl, h9, h10⟩ := BLD.abr h8
  have hc1 : commits l1 = [] := by
    unfold HFin TermP1.V2 TermP1.innerD at h1
    obtain ⟨_, a1, b1, rfl, p1, q1⟩ := BLD.abr h1
    obtain ⟨_, a2, b2, rfl, p2, q2⟩ := BLD.abr q1
    obtain ⟨_, a3, b3, rfl, p3, q3⟩ := BLD.abr q2
    obtain ⟨_, a4, b4, rfl, p4, q4⟩ := BLD.abr q3
    obtain ⟨_, a5, b5, rfl, p5, q5⟩ := BLD.abr q4
    obtain ⟨_, a6, b6, rfl, p6, q6⟩ := BLD.abr q5
    obtain ⟨_, a7, b7, rfl, p7, q7⟩ := BLD.abr q6
    obtain ⟨rfl, _⟩ := BLD.pure_run q7
    obtain ⟨_, hr1, _⟩ := BLD.roundsD_run 17 p1
    obtain ⟨_, hr2, _⟩ := BLD.readFs_run 35 p2
    obtain ⟨rfl, _⟩ := BLD.require_run p3
    obtain ⟨_, hr4, _⟩ := BLD.grpT_run _ _ p4
    obtain ⟨rfl, _⟩ := BLD.require_run p5
    obtain ⟨_, hr6, _⟩ := BLD.readFs_run 15 p6
    obtain ⟨rfl, _⟩ := BLD.require_run p7
    simp [VerifierProgram.commits_app, allRS_commits hr1, allRS_commits hr2,
      allRS_commits hr4, allRS_commits hr6]
  have hcsep : commits lsep = [] := by
    change (Lvm.E2V.e2Sep).after lsep = some (.ret _) at hsep
    unfold Lvm.E2V.e2Sep at hsep
    obtain ⟨_, s1, s2, rfl, hs1, hs2⟩ := BLD.abr hsep
    obtain ⟨rfl, _⟩ := BLD.pure_run hs2
    unfold VerifierProgram.sampleChallenge at hs1
    rcases s1 with _ | ⟨e, _ | _⟩
    · simp [VerifierProgram.after] at hs1
    · cases e <;> simp [VerifierProgram.after] at hs1
      rfl
    · cases e <;> simp [VerifierProgram.after] at hs1
  obtain ⟨_, hr3, _⟩ := BLD.grpT_run _ _ h3
  obtain ⟨_, hr5, _⟩ := BLD.readFs_run _ h5
  obtain ⟨_, hrq, _⟩ := BLD.grpT_run _ _ hq
  have hl9 := queryOpenings_run h9
  have hc10 : commits l10 = [] := by
    split_ifs at h10
    · obtain ⟨rfl, _⟩ := BLD.pure_run h10; rfl
    · rcases l10 with _ | ⟨e, es⟩
      · cases h10
      · simp [VerifierProgram.after] at h10
  simp [VerifierProgram.commits_app, hc1, allRS_commits hr3, allRS_commits hr5, hcsep,
    allRS_commits hrq, hl9, hc10, commits]

theorem afterFH (σ : Sp) (hs : stdSplit σ) (V : D → E2)
    {p : Bit10 → E2} {o : Out E2} {chi pins h r : List FE2} {z : FE2} {m : Fin 19 → FE2}
    (hl : Link p o chi pins h r z m)
    (rs : List RndF) (hi : List FE2) (sv v : List E2) (h₀ : List Ev)
    (hV : V = rowWord rs hi (firstW (commits h₀)))
    (hc0 : ∃ wd Wc, (commits h₀)[0]? = some (25, wd, Wc))
    (hcap : CapOK (commits h₀)) (hsm : SmpGood HFin.N (HFin.word (commits h₀)) (gv sv)) :
    FH (chalE2T.grpT 4852237182748 5 >>= fun qv =>
        afterP rs hi chi pins h r (z :: List.ofFn m) (wordsF sv) (wordsF v) (wordsF qv)) h₀
      (fun b h' => b = true → commits h' = commits h₀ ∧
        FinishFacts σ V p o (commits h₀) (gv sv) v (h'.drop (h₀.length + 9))) := by
  have hassoc : (chalE2T.grpT 4852237182748 5 >>= fun qv =>
      afterP rs hi chi pins h r (z :: List.ofFn m) (wordsF sv) (wordsF v) (wordsF qv)) =
      ((chalE2T.grpT 4852237182748 5 >>= fun qv =>
        VerifierProgram.queryOpenings 0 (posListF 25 5 24 (wordsF qv)) >>= fun rows =>
        pure (qv, rows)) >>= fun qr =>
      finishP chi pins h r (z :: List.ofFn m) (wordsF qr.1) (wordsF sv) (wordsF v)
        (valuesP rs hi (wordsF qr.1) qr.2)) := by
    unfold afterP
    rw [vp_bind_assoc]
    refine congrArg (chalE2T.grpT 4852237182748 5 >>= ·) (funext fun qv => ?_)
    rw [vp_bind_assoc]
    refine congrArg (VerifierProgram.queryOpenings 0 (posListF 25 5 24 (wordsF qv)) >>= ·) (funext fun rows => rfl)
  rw [hassoc]
  refine FH.bindSpec (queryASpecH σ hs p o rs hi (namedTable σ (gv sv) v)
    (fun cs => cs = commits h₀) (fun cs hcs => hcs ▸ hc0)) rfl ?_
  rintro ⟨qv, rows⟩ l hrun ⟨hcm, hqg⟩
  obtain ⟨qv', l₁, l₂, rfl, h1, h2⟩ := BLD.abr hrun
  obtain ⟨rows', l₃, l₄, rfl, h3, h4⟩ := BLD.abr h2
  obtain ⟨rfl, hpair⟩ := BLD.pure_run h4
  cases hpair
  obtain ⟨hl1, _, _⟩ := BLD.grpT_run 4852237182748 5 h1
  have hl3 := queryOpenings_run h3
  have hlen_l : (l₁ ++ (l₃ ++ [])).length = 8 := by simp [hl1, hl3]
  rw [hcm] at hqg
  rw [← hV] at hqg
  refine (finishFH σ hs V hl rs hi qv rows (h₀ ++ (l₁ ++ (l₃ ++ []))) sv v
    (hcm.symm ▸ hcap) (by rw [hcm]; exact hsm) (by rw [hcm]; exact hqg)).weaken ?_
  intro b lfin hfin_run hfin hb
  have hcm_fin : commits (h₀ ++ (l₁ ++ (l₃ ++ [])) ++ lfin) = commits h₀ := by
    rw [VerifierProgram.commits_app, hcm]
    have hno : commits lfin = [] := by
      unfold finishP at hfin_run
      obtain ⟨_, la, lb, rfl, ha, hb'⟩ := BLD.abr hfin_run
      obtain ⟨_, rfl, _⟩ := e2Read_run ha
      obtain ⟨_, lc, ld, rfl, hc', hd'⟩ := BLD.abr hb'
      obtain ⟨rfl, _⟩ := BLD.require_run hc'
      have hnd := finPQP_noCommit _ _ _ _ ld b hd'
      simp [commits, hnd]
    rw [hno, List.append_nil]
  refine ⟨hcm_fin, ?_⟩
  have hlen : (h₀ ++ (l₁ ++ (l₃ ++ []))).length + 1 = h₀.length + 9 := by
    rw [List.length_append, hlen_l]
  rw [hlen, hcm] at hfin
  exact hfin hb

theorem sampleFH (σ : Sp) (hs : stdSplit σ)
    {p : Bit10 → E2} {o : Out E2} {chi pins h r : List FE2} {z : FE2} {m : Fin 19 → FE2}
    (hl : Link p o chi pins h r z m)
    (rs : List RndF) (hi : List FE2) (h₀ : List Ev)
    (hstart : Start (commits h₀)) :
    FH (sampleP rs hi chi pins h r (z :: List.ofFn m)) h₀
      (fun b h' => b = true →
        ∃ (sv v : List E2),
          (commits h').length = 2 ∧ (commits h')[0]? = (commits h₀)[0]? ∧
          (∀ k : Fin 304, Lvm6.StepH.Fill.sampleAt h' (h₀.length + 2 + k.val) (gv sv k)) ∧
          (∀ k < 152, Lvm6.StepH.Fill.readAt h' (h₀.length + 306 + k) (v.getD k 0)) ∧
          FinishFacts σ (rowWord rs hi (firstW (commits h₀))) p o (commits h') (gv sv) v
            (h'.drop (h₀.length + 468))) := by
  unfold sampleP
  refine FH.bindSpec readScalarASpec trivial fun _ l10 h10 _ => ?_
  have hl10 := BLD.readScalar_run h10
  have hcm10 : commits (h₀ ++ l10) = commits h₀ := by rw [hl10, commits_append_read]
  have hassoc1 : (VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 304 >>= fun sv =>
      VerifierProgram.require (smpOKF (wordsF sv) = true) >>= fun _ =>
      e2Reads 152 >>= fun v => chalE2.sep >>= fun _ =>
      chalE2T.grpT 4852237182748 5 >>= fun qv =>
      afterP rs hi chi pins h r (z :: List.ofFn m) (wordsF sv) (wordsF v) (wordsF qv)) =
      ((VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 304) >>= fun sv =>
      VerifierProgram.require (smpOKF (wordsF sv) = true) >>= fun _ =>
      e2Reads 152 >>= fun v => chalE2.sep >>= fun _ =>
      chalE2T.grpT 4852237182748 5 >>= fun qv =>
      afterP rs hi chi pins h r (z :: List.ofFn m) (wordsF sv) (wordsF v) (wordsF qv)) := by
    rw [vp_bind_assoc]
  rw [hassoc1]
  refine FH.bindSpec (capDrawSpec (fun cs => cs = commits h₀)
    (fun cs => ∃ W1, cs = commits h₀ ++ [(22, 64, W1)])
    (fun cs W hcs _ => ⟨W, hcs ▸ rfl⟩)) hcm10 fun sv l1112 h1112 hsmp => ?_
  obtain ⟨_, l11, l12, rfl, h11, h12⟩ := BLD.abr h1112
  obtain ⟨W1, rfl⟩ := readCommitment_run h11
  obtain ⟨hl12, _, hcm12, hsat12⟩ := drawsE2_run 304 h12
  obtain ⟨⟨W1', hcs2⟩, hsm_imp⟩ := hsmp
  refine FH.req fun hsmp_ok => ?_
  have hsm := hsm_imp hsmp_ok
  refine FH.bindSpec (e2ReadsASpec 152) trivial fun v l14 h14 _ => ?_
  obtain ⟨hl14, _, hcm14, hrat14⟩ := e2Reads_run 152 h14
  refine FH.bindSpec sepASpec trivial fun _ l15 h15 _ => ?_
  obtain ⟨bsep, rfl⟩ := e2Sep_run h15
  set h_pre := h₀ ++ l10 ++ ([Ev.commit 22 64 W1] ++ l12) ++ l14 ++ [Ev.sample bsep]
  have hlen0 : (commits h₀).length = 1 := hstart.1
  have hcs_pre : commits h_pre = commits h₀ ++ [(22, 64, W1')] := by
    have h1 : commits (h₀ ++ l10 ++ ([Ev.commit 22 64 W1] ++ l12)) = commits h₀ ++ [(22, 64, W1')] := hcs2
    simp only [h_pre, VerifierProgram.commits_app, h1, hcm14, commits, List.append_nil]
  have hc0_pre : (commits h_pre)[0]? = (commits h₀)[0]? := by
    rw [hcs_pre, List.getElem?_append_left (by omega)]
  have hcap_pre : CapOK (commits h_pre) := by
    refine ⟨by rw [hcs_pre, List.length_append, hlen0]; rfl, 64, W1', ?_⟩
    rw [hcs_pre, List.getElem?_append_right (by omega), hlen0, Nat.sub_self]; rfl
  have hfw_pre : firstW (commits h_pre) = firstW (commits h₀) := by
    simp [firstW, List.getD_eq_getElem?_getD, hc0_pre]
  have hc0_ex : ∃ wd Wc, (commits h_pre)[0]? = some (25, wd, Wc) := by
    rw [hc0_pre]; exact hstart.2
  have hsm_pre : SmpGood HFin.N (HFin.word (commits h_pre)) (gv sv) := by
    have : commits h_pre = commits (h₀ ++ l10 ++ ([Ev.commit 22 64 W1] ++ l12)) := by
      rw [hcs_pre, hcs2]
    rwa [this]
  have hlen_pre : h_pre.length = h₀.length + 459 := by
    simp only [h_pre, List.length_append, hl10, List.length_singleton, hl12, hl14]
  refine (afterFH σ hs (rowWord rs hi (firstW (commits h₀))) hl rs hi sv v h_pre
    (by rw [hfw_pre]) hc0_ex hcap_pre hsm_pre).weaken ?_
  intro b laft _ haft hb
  obtain ⟨hcm_end, hfin⟩ := haft hb
  refine ⟨sv, v, by rw [hcm_end, hcap_pre.1], by rw [hcm_end, hc0_pre], ?_, ?_, ?_⟩
  · intro k
    obtain ⟨c, hc, heq⟩ := hsat12 k.val k.isLt
    refine ⟨c, ?_, ?_⟩
    · have hidx : h₀.length + 2 + k.val < h_pre.length := by rw [hlen_pre]; omega
      rw [List.getElem?_append_left hidx]
      have hre : h_pre = (h₀ ++ l10 ++ [Ev.commit 22 64 W1]) ++ (l12 ++ (l14 ++ [Ev.sample bsep])) := by
        simp only [h_pre, List.append_assoc]
      have hlp : (h₀ ++ l10 ++ [Ev.commit 22 64 W1]).length = h₀.length + 2 := by
        simp [hl10]
      rw [hre, List.getElem?_append_right (by omega), hlp,
        show h₀.length + 2 + k.val - (h₀.length + 2) = k.val by omega,
        List.getElem?_append_left (by rw [hl12]; exact k.isLt)]
      exact hc
    · rw [heq]; rfl
  · intro k hk
    obtain ⟨c, hc, heq⟩ := hrat14 k hk
    refine ⟨c, ?_, heq⟩
    have hidx : h₀.length + 306 + k < h_pre.length := by rw [hlen_pre]; omega
    rw [List.getElem?_append_left hidx]
    have hre : h_pre = (h₀ ++ l10 ++ [Ev.commit 22 64 W1] ++ l12) ++ (l14 ++ [Ev.sample bsep]) := by
      simp only [h_pre, List.append_assoc]
    have hlp : (h₀ ++ l10 ++ [Ev.commit 22 64 W1] ++ l12).length = h₀.length + 306 := by
      simp [hl10, hl12]
    rw [hre, List.getElem?_append_right (by omega), hlp,
      show h₀.length + 306 + k - (h₀.length + 306) = k by omega,
      List.getElem?_append_left (by omega)]
    exact hc
  · rw [hcm_end]
    rw [hlen_pre, show h₀.length + 459 + 9 = h₀.length + 468 by omega] at hfin
    exact hfin

/-! ### Part 3: RBR Transfer (`stepHGen` → `FH` for `scP` and `whirStepH`) -/

private theorem rbr_bind {A B : Type} {π : Proto A} {f : A → Proto B} {P : B → Prop} :
    (π.bind f).RBR P ↔ π.RBR (fun a => (f a).RBR P) := by
  induction π with
  | done a => rfl
  | send Msg next ih => exact forall_congr' fun m => ih m
  | coin ε Ch next ih =>
    constructor
    · rintro ⟨bad, hb, hg⟩; exact ⟨bad, hb, fun c hc => (ih c).mp (hg c hc)⟩
    · rintro ⟨bad, hb, hg⟩; exact ⟨bad, hb, fun c hc => (ih c).mpr (hg c hc)⟩

private def grpASpec (T k : ℕ) (hT : T ≤ 2 ^ 64) (Good : (Fin (k + 1) → E2) → Prop)
    (hesc : grpTE E2 T k (fun u => ¬ Good u) ≤ εIB_enn) :
    ASpecFam (chalE2T.grpT T k) (fun _ => True) (fun v _ => Good (gv v)) εIB_enn :=
  (ASpecFam.ofNoQuery (noQuery_grp6T T k) (reach_noGrind_zero (noGrind_grp6T T k))
    (chalE2T.grpSpecT T k hT (fun _ => True) (fun u _ => Good u) εIB_enn εIB_lt_one
      (fun _ _ => hesc))).mono (fun _ _ => trivial) (fun _ _ h => h) le_rfl

private theorem pr_le_enn {Ch : Type} [Fintype Ch] [Nonempty Ch] {bad : Ch → Prop} {ε : ℝ≥0}
    (h : Pr bad ≤ ε) :
    ((univ.filter bad).card : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
  have hr : ((univ.filter bad).card : ℝ≥0) / (Fintype.card Ch : ℝ≥0) ≤ ε := by
    rw [← NNReal.coe_le_coe]; push_cast; exact h
  have := ENNReal.coe_le_coe.mpr hr
  rwa [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero), ENNReal.coe_natCast, ENNReal.coe_natCast] at this

private theorem cube_esc_le (bad : E2 → Prop) (h : Pr bad ≤ (2 : ℝ≥0) / Fintype.card E2) :
    grpTE E2 (2 ^ 62) 0 (fun u => bad (u 0)) ≤ εIB_enn := by
  have hcard : (univ.filter fun u : Fin 1 → E2 => bad (u 0)).card = (univ.filter bad).card := by
    refine card_bij (fun u _ => u 0) (fun u hu => by simpa using hu)
      (fun u _ v _ huv => funext fun i => by rw [Fin.eq_zero i]; exact huv)
      (fun x hx => ⟨fun _ => x, by simpa using hx, rfl⟩)
  unfold grpTE
  rw [hcard, pow_one]
  have hp : ((univ.filter bad).card : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ≤
      (((2 : ℝ≥0) / (Fintype.card E2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := pr_le_enn h
  refine le_trans (mul_le_mul' le_rfl hp) ?_
  rw [← εIB_coe, thrP, card_E2]
  have hnum : ((2 ^ 62 : ℕ) : ℝ≥0) / (2 ^ 64 : ℝ≥0) * ((2 : ℝ≥0) / ((2 ^ 128 : ℕ) : ℝ≥0)) ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB, εIBU]; norm_num
  have hnum' := ENNReal.coe_le_coe.mpr hnum
  have hcast : ((2 ^ 62 : ℕ) : ℝ≥0∞) / (2 ^ 64 : ℝ≥0∞) * (((2 : ℝ≥0) / ((2 ^ 128 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((((2 ^ 62 : ℕ) : ℝ≥0) / (2 ^ 64 : ℝ≥0) * ((2 : ℝ≥0) / ((2 ^ 128 : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num)]
    simp [ENNReal.coe_natCast]
  rw [hcast]
  exact hnum'

private theorem chi_esc_le (bad : (Fin 8 → P17aOne.GensIm) → Prop) (h : Pr bad ≤ eps1) :
    grpTE E2 (2 ^ 64) 7 (fun u => ∃ hz : ∀ j, u j ∈ P17aOne.GensIm, bad (fun j => ⟨u j, hz j⟩)) ≤ εIB_enn := by
  letI : Nonempty P17aOne.GensIm := ⟨⟨⟨0, 1⟩, by rw [P17aOne.mem_GensIm]; decide⟩⟩
  have hcard : (univ.filter fun u : Fin (7 + 1) → E2 =>
      ∃ hz : ∀ j, u j ∈ P17aOne.GensIm, bad (fun j => ⟨u j, hz j⟩)).card ≤
      (univ.filter bad).card := by
    refine card_le_card_of_injOn
      (fun u => fun j => if hz : u j ∈ P17aOne.GensIm then ⟨u j, hz⟩ else ⟨⟨0, 1⟩, by rw [P17aOne.mem_GensIm]; decide⟩)
      (fun u hu => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
        obtain ⟨hz, hbad⟩ := hu
        convert hbad using 1; funext j; simp [hz j])
      (fun u hu v hv huv => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hv
        obtain ⟨hzu, _⟩ := hu; obtain ⟨hzv, _⟩ := hv
        funext j
        have := congrArg Subtype.val (congrFun huv j)
        simpa [hzu j, hzv j] using this)
  unfold grpTE thrP
  have hthr : ((2 ^ 64 : ℕ) : ℝ≥0∞) / (2 ^ 64 : ℝ≥0∞) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by finiteness)
  rw [hthr, one_mul]
  have hden : (Fintype.card (Fin 8 → P17aOne.GensIm) : ℝ≥0∞) ≤ (Fintype.card E2 : ℝ≥0∞) ^ (7 + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast Nat.pow_le_pow_left (card_le_univ P17aOne.GensIm) 8
  have hmain := ((ENNReal.div_le_div (Nat.cast_le.mpr hcard) hden).trans (pr_le_enn h)).trans_eq
    (show (eps1 : ℝ≥0∞) = εIB_enn by rw [← εIB_coe]; rfl)
  refine le_trans (le_of_eq ?_) hmain
  exact congrArg (fun s : Finset (Fin (7 + 1) → E2) => (s.card : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ (7 + 1))
    (Finset.filter_congr_decidable _ _ _)

private theorem zeta_esc_le (bad : P17aOne.GensIm × (Fin 19 → E2) → Prop) (h : Pr bad ≤ eps2) :
    grpTE E2 (2 ^ 54) 19 (fun u => ∃ hz : u 0 ∈ P17aOne.GensIm,
      bad (⟨scale (u 0), (scale_gen (u 0)).mpr hz⟩, fun j : Fin 19 => u j.succ)) ≤ εIB_enn := by
  have : Nonempty P17aOne.GensIm := ⟨⟨⟨0, 1⟩, by rw [P17aOne.mem_GensIm]; decide⟩⟩
  have hcard : (univ.filter fun u : Fin (19 + 1) → E2 => ∃ hz : u 0 ∈ P17aOne.GensIm,
      bad (⟨scale (u 0), (scale_gen (u 0)).mpr hz⟩, fun j : Fin 19 => u j.succ)).card ≤
      (univ.filter bad).card := by
    refine card_le_card_of_injOn
      (fun u => (if hz : u 0 ∈ P17aOne.GensIm then ⟨scale (u 0), (scale_gen (u 0)).mpr hz⟩
          else ⟨⟨0, 1⟩, by rw [P17aOne.mem_GensIm]; decide⟩, fun j : Fin 19 => u j.succ))
      (fun u hu => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
        obtain ⟨hz, hbad⟩ := hu
        simpa [hz] using hbad)
      (fun u hu v hv huv => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        obtain ⟨hzu, _⟩ := hu; obtain ⟨hzv, _⟩ := hv
        rw [Prod.mk.injEq] at huv
        funext i
        refine Fin.cases ?_ (fun j => congrFun huv.2 j) i
        have hs : scale (u 0) = scale (v 0) := by
          have := congrArg Subtype.val huv.1
          simpa [hzu, hzv] using this
        exact mul_left_cancel₀ scale_ne hs)
  unfold grpTE
  have hden_nat : Fintype.card (P17aOne.GensIm × (Fin 19 → E2)) ≤ Fintype.card E2 ^ (19 + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      show 19 + 1 = 1 + 19 from rfl, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ (card_le_univ P17aOne.GensIm)
  have hden : (Fintype.card (P17aOne.GensIm × (Fin 19 → E2)) : ℝ≥0∞) ≤ (Fintype.card E2 : ℝ≥0∞) ^ (19 + 1) := by
    exact_mod_cast hden_nat
  have h1 : ((univ.filter fun u : Fin (19 + 1) → E2 => ∃ hz : u 0 ∈ P17aOne.GensIm,
      bad (⟨scale (u 0), (scale_gen (u 0)).mpr hz⟩, fun j : Fin 19 => u j.succ)).card : ℝ≥0∞) /
      (Fintype.card E2 : ℝ≥0∞) ^ (19 + 1) ≤ (eps2 : ℝ≥0∞) :=
    (ENNReal.div_le_div (Nat.cast_le.mpr hcard) hden).trans (pr_le_enn h)
  refine le_trans (mul_le_mul' le_rfl (le_trans (le_of_eq ?_) h1)) ?_
  · exact congrArg (fun s : Finset (Fin (19 + 1) → E2) => (s.card : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ (19 + 1))
      (Finset.filter_congr_decidable _ _ _)
  rw [← εIB_coe, thrP]
  have hnum : ((2 ^ 54 : ℕ) : ℝ≥0) / (2 ^ 64 : ℝ≥0) * eps2 = εIB := by
    rw [← NNReal.coe_inj]; push_cast [eps2, εIB, εIBU]; norm_num
  have hcast : ((2 ^ 54 : ℕ) : ℝ≥0∞) / (2 ^ 64 : ℝ≥0∞) * (eps2 : ℝ≥0∞) =
      ((((2 ^ 54 : ℕ) : ℝ≥0) / (2 ^ 64 : ℝ≥0) * eps2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num)]
    simp
  rw [hcast, hnum]

private theorem cubeRounds_FH : ∀ (k : ℕ) (w : (Fin k → Bool) → Dual E2 (E2[X] × E2)) (v : E2)
    (P : ((Fin k → E2) × Dual E2 (E2[X] × E2) × E2) → Prop)
    (pref : List E2) (h₀ : List Ev),
    (cubeRounds k w v).RBR P →
    FH (CNPD.roundsD k (v, pref)) h₀
      (fun st h' => commits h' = commits h₀ ∧ h'.length = h₀.length + 4 * k ∧
        ∃ r : Fin k → E2, st.2 = pref ++ List.ofFn r ∧
          P (r, ∑ u : Fin k → Bool, eqw r u • w u, st.1))
  | 0, w, v, P, pref, h₀, hrbr => by
    unfold cubeRounds Proto.RBR at hrbr
    refine ⟨(ASpecFam.ret (Post := fun st h => commits h = commits h₀ ∧ h.length = h₀.length + 4 * 0 ∧
        ∃ r : Fin 0 → E2, st.2 = pref ++ List.ofFn r ∧
          P (r, ∑ u : Fin 0 → Bool, eqw r u • w u, st.1)) (v, pref)).mono
      (fun h hh => ?_) (fun _ _ hp => hp) le_rfl⟩
    subst hh
    refine ⟨rfl, by simp, ![], by simp, ?_⟩
    rw [Fintype.sum_subsingleton _ ![]]
    simp only [eqw, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact hrbr
  | k + 1, w, v, P, pref, h₀, hrbr => by
    unfold CNPD.roundsD CNPD.roundD
    rw [vp_bind_assoc]
    refine FH.bindSpec (Wide17.readsA (fun _ => True) 2) trivial fun m l1 h1 _ => ?_
    obtain ⟨hl1, hrs1, _⟩ := BLD.readFs_run 2 h1
    let q : E2[X] := C (m.getD 0 0) + C (v + m.getD 1 0) * X + C (m.getD 1 0) * X ^ 2
    have hq_deg : q.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    have hq_sum : q.eval 0 + q.eval 1 = v := by
      simp only [q, eval_add, eval_mul, eval_C, eval_X, eval_pow, mul_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, mul_one, one_pow]
      have h0 : m.getD 0 0 + m.getD 0 0 = 0 := by rw [← two_mul, two_E2, zero_mul]
      have h1' : m.getD 1 0 + m.getD 1 0 = 0 := by rw [← two_mul, two_E2, zero_mul]
      linear_combination h0 + h1'
    obtain ⟨bad, hbad, hnext⟩ := hrbr ⟨q, hq_deg, hq_sum⟩
    rw [vp_bind_assoc]
    refine FH.bindSpec (grpASpec (2 ^ 62) 0 (by norm_num) (fun u => ¬ bad (u 0))
      (by simpa [not_not] using cube_esc_le bad hbad)) trivial fun rv l2 h2 hgood => ?_
    obtain ⟨hl2, hrs2, _⟩ := BLD.grpT_run (2 ^ 62) 0 h2
    have hnext' : (cubeRounds k (fun b => (1 - gv (k := 1) rv 0) • w (Fin.cons false b) +
        gv (k := 1) rv 0 • w (Fin.cons true b)) (q.eval (gv (k := 1) rv 0))).RBR
        (fun o => P (Fin.cons (gv (k := 1) rv 0) o.1, o.2)) :=
      rbr_bind.mp (hnext (gv (k := 1) rv 0) hgood)
    have hval_eq : m.getD 0 0 + gv (k := 1) rv 0 * (v + m.getD 1 0) +
        gv (k := 1) rv 0 ^ 2 * m.getD 1 0 = q.eval (gv (k := 1) rv 0) := by
      simp only [q, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
    change FH (CNPD.roundsD k (m.getD 0 0 + gv (k := 1) rv 0 * (v + m.getD 1 0) +
        gv (k := 1) rv 0 ^ 2 * m.getD 1 0, pref ++ [gv (k := 1) rv 0])) (h₀ ++ l1 ++ l2) _
    rw [hval_eq]
    refine (cubeRounds_FH k _ _ _ (pref ++ [gv (k := 1) rv 0]) (h₀ ++ l1 ++ l2) hnext').weaken ?_
    intro st l3 _ ⟨hcm3, hlen3, r', hst2, hP⟩
    have hcm12 : commits (h₀ ++ l1 ++ l2) = commits h₀ := by
      simp only [VerifierProgram.commits_app, allRS_commits hrs1, allRS_commits hrs2, List.append_nil]
    refine ⟨hcm3.trans hcm12, ?_, Fin.cons (gv (k := 1) rv 0) r', ?_, ?_⟩
    · rw [hlen3, List.length_append, List.length_append, hl1, hl2]; omega
    · rw [hst2, List.append_assoc, List.singleton_append, List.ofFn_succ]; rfl
    · have hsum : (∑ u : Fin (k + 1) → Bool, eqw (Fin.cons (gv (k := 1) rv 0) r') u • w u) =
          ∑ b : Fin k → Bool, eqw r' b • ((1 - gv (k := 1) rv 0) • w (Fin.cons false b) +
            gv (k := 1) rv 0 • w (Fin.cons true b)) := sum_eqw_cons _ _ _
      rwa [hsum]

/-! ### Part 4: Unified Core `whirStepH_core` → `seamDoom_stepH` & `seamGoodMA_stepH` -/

private theorem roundsPT_noCommit {T : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsPT chalE2T T j).after l = some (.ret rs) → commits l = []
  | 0, _, _, h => by obtain ⟨rfl, _⟩ := BLD.pure_run h; rfl
  | j + 1, _, _, h => by
    obtain ⟨_, l1, l2, rfl, h1, h2⟩ := BLD.abr h
    obtain ⟨_, l3, l4, rfl, h3, h4⟩ := BLD.abr h2
    obtain ⟨rfl, _⟩ := BLD.pure_run h4
    have hc1 : commits l1 = [] := by
      unfold roundPT at h1
      obtain ⟨_, _, _, rfl, p1, q1⟩ := BLD.abr h1
      obtain ⟨_, _, _, rfl, p2, q2⟩ := BLD.abr q1
      obtain ⟨_, _, _, rfl, p3, q3⟩ := BLD.abr q2
      obtain ⟨_, _, _, rfl, p4, q4⟩ := BLD.abr q3
      obtain ⟨_, _, _, rfl, p5, q5⟩ := BLD.abr q4
      obtain ⟨rfl, _⟩ := BLD.pure_run q5
      obtain ⟨_, rfl, _⟩ := BLD.readF_run p1
      obtain ⟨_, rfl, _⟩ := BLD.readF_run p2
      obtain ⟨_, rfl, _⟩ := BLD.readF_run p3
      obtain ⟨_, rfl, _⟩ := BLD.readF_run p4
      obtain ⟨_, hrs5, _⟩ := BLD.grpT_run T 1 p5
      simp [VerifierProgram.commits_app, commits, allRS_commits hrs5]
    simp [VerifierProgram.commits_app, hc1, roundsPT_noCommit j h3]

private theorem stepH_valid_rbr (σ : Sp) (V : D → E2) (cl : StackClaim6) (rs : List (Rnd E2)) :
    ∃ f : (Fin 8 → E2) → (Fin 4 → Fin 8 → E2) → Input,
      (stepHGen (c := 4) (e := 19) (τ := 8) 64 P17aOne.GensIm (ωStepH cl rs)
        (foldsC 6 rs cl.2) eps1 eps2).RBR fun o =>
      ∀ G, o.Valid σ bFmt (bFmt.coord 0) MathBridge.xs V (fun _ => 0) 69888 1563868 G →
      (∑ u, ωStepH cl rs u (PolyMultLevels.fold bFmt fun a => (f o.χ o.π (a, u) : B32[X]), 0)) =
        foldsC 6 rs cl.2 ∧
      ({x ∈ passes V σ o.ζ o.Z G | ev (σ.word bFmt (f o.χ o.π)) x ≠ V x} : Finset D).card ≤ 18 := by
  obtain ⟨hce, hej, hN, hA, hn, hj, hJ, h1b, h2b⟩ := stepHC4Check_sound stepHC4_final_P1_546_dom25
  have hsize : D.card = 2 ^ 25 := card_DomB _ _
  obtain ⟨f, hf_rbr⟩ := folded_step_sound_gen (Rd := E2) (H := 64) (N := 69888) (As := 1563868) (j₁ := 18)
    (τ := 8) (Dom := D) (Z := P17aOne.GensIm) (εz := (2 : ℝ≥0)⁻¹ ^ 120)
    (εζ := (2 : ℝ≥0)⁻¹ ^ 120) (ε₁ := eps1) (ε₂ := eps2)
    σ bFmt coord_ne MathBridge.xs xs_degree (fun _ => P17aOne.gen_of_mem_GensIm)
    (by decide) hce hej (by decide) hN hA (by rw [hsize]; exact hn)
    (by rw [hsize, card_E2, card_B32]; exact hj) (by rw [hsize]; exact hJ)
    (by positivity) (by positivity) (by rw [hsize, P17aOne.card_GensIm]; exact h1b)
    (by rw [P17aOne.card_GensIm]; exact h2b) V (ωStepH cl rs) (fun _ => 0) (foldsC 6 rs cl.2)
  refine ⟨f, hf_rbr.mono ?_⟩
  intro o ho G hv
  obtain ⟨hclaim, herr⟩ := ho G hv.1 hv.2.1 hv.2.2
  refine ⟨hclaim, ?_⟩
  dsimp only [passes, ψ]
  rw [filter_congr_decidable _ _ _] at herr
  exact herr

theorem whirStepH_core (cl : StackClaim6) (hma : MA 22 (w₀B cl).2) (b : Bool) :
    Nonempty (ASpecFam (whirStepH cl)
      (fun h => FirstPre cl b (commits h))
      (fun res h' => res = true → b = false ∧ GStepH cl h') εIB_enn) := by
  obtain ⟨σ, hs⟩ := stdSplit_exists
  refine byInput fun h₀ hpre => ?_
  suffices hsuff : FH (whirStepH cl) h₀ (fun res h' => res = true →
      b = false ∧ ((whirStepH cl).after (h'.drop h₀.length) = some (.ret true) → GStepH cl h')) by
    refine hsuff.weaken fun res l ha hmid hb => ?_
    obtain ⟨hbf, hG⟩ := hmid hb
    exact ⟨hbf, hG (by rw [List.drop_left, ha, hb])⟩
  have hstart : Start (commits h₀) := hpre.1
  obtain ⟨wd0, Wc0, hc0⟩ := hstart.2
  unfold whirStepH
  refine FH.bindSpec (firstSpec cl b) hpre fun rs l0 h0 hfp => ?_
  obtain ⟨hrslen, hrs_at⟩ := Lvm6.Subfield32.X.roundsPT_run 6 h0
  have hl0 : l0.length = 42 := by
    have := Lvm6.Subfield32.Deployed.follows_roundsPT 5706722233742883 6
    exact (Lvm6.X.after_length _ this h0).trans (by decide)
  have hcm0 : commits (h₀ ++ l0) = commits h₀ := by
    rw [VerifierProgram.commits_app, roundsPT_noCommit 6 h0, List.append_nil]
  refine FH.bindSpec (e2ReadsASpec 6) trivial fun hi l1 h1 _ => ?_
  obtain ⟨hl1, hhilen, hcm1, hhi_at⟩ := e2Reads_run 6 h1
  let rsF := rs.map StepH.rnd
  let hiF := wordsF hi
  let V : D → E2 := rowWord rsF hiF (firstW (commits h₀))
  obtain ⟨f, hf_rbr⟩ := stepH_valid_rbr σ V cl rs
  obtain ⟨bad1, hbad1, hnext1⟩ := hf_rbr
  refine FH.bindSpec (grpASpec (2 ^ 64) 7 (by norm_num)
    (fun u => ∀ hz : ∀ j, u j ∈ P17aOne.GensIm, ¬ bad1 (fun j => ⟨u j, hz j⟩))
    (by simpa [not_forall, not_not] using chi_esc_le bad1 hbad1)) trivial fun chi l2 h2 hgood1 => ?_
  obtain ⟨hl2, hrs2, hchi_val⟩ := BLD.grpT_run (2 ^ 64) 7 h2
  refine FH.req fun hvalidPins => ?_
  have hchi_mem : ∀ j : Fin 8, gv chi j ∈ P17aOne.GensIm := fun j => by
    rw [P17aOne.mem_GensIm]
    have hlen_chi : chi.length = 8 := by rw [hchi_val]; simp
    have hall := List.all_eq_true.mp hvalidPins
    have hmem : FE2.ofE2 (gv chi j) ∈ wordsF chi := by
      rw [wordsF, List.mem_map]
      refine ⟨gv chi j, ?_, rfl⟩
      rw [gv, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    have him := of_decide_eq_true (hall _ hmem)
    simpa [FE2.toE2_ofE2] using (toE2_im_ne_zero (FE2.ofE2 (gv chi j))).mpr him
  refine FH.bindSpec (e2ReadsASpec 32) trivial fun pins l4 h4 _ => ?_
  obtain ⟨hl4, _, hcm4, _⟩ := e2Reads_run 32 h4
  have hrbr_cube := rbr_bind.mp (hnext1 (fun j => ⟨gv chi j, hchi_mem j⟩) (hgood1 hchi_mem)
    (pinAt (wordsF pins)))
  unfold scP
  have hdst : Lvm6.Subfield32.Fast.dSt (foldsCF 6 rsF (FE2.ofE2 cl.2), []) = (foldsC 6 rs cl.2, []) := by
    simp only [Lvm6.Subfield32.Fast.dSt, List.map_nil, Prod.mk.injEq, and_true]
    rw [← Lvm6.V.foldsC_eq 6 rsF (FE2.ofE2 cl.2), dec_rnd_roundtrip, FE2.toE2_ofE2]
  rw [hdst]
  refine (cubeRounds_FH 10 (ωStepH cl rs) (foldsC 6 rs cl.2) _ [] _ hrbr_cube).thenDo fun st l5 _ ⟨hcm5, hlen5, rvec, hrvec, hrbr_h⟩ => ?_
  generalize hLout : (∑ u : Bit10, eqw rvec u • ωStepH cl rs u) = Lout at hrbr_h
  refine FH.bindSpec (e2ReadsASpec 64) trivial fun h_ev l6 h6 _ => ?_
  obtain ⟨hl6, hhlen, hcm6, _⟩ := e2Reads_run 64 h6
  refine FH.req fun hcheckSC => ?_
  generalize hhP : hPoly h_ev = hP
  obtain ⟨bad2, hbad2, hnext2⟩ := hrbr_h hP
  refine FH.bindSpec (grpASpec (2 ^ 54) 19 (by norm_num)
    (fun u => ∀ hz : u 0 ∈ P17aOne.GensIm, ¬ bad2 (⟨scale (u 0), (scale_gen (u 0)).mpr hz⟩, fun j : Fin 19 => u j.succ))
    (by simpa [not_forall, not_not] using zeta_esc_le bad2 hbad2)) trivial fun zs l8 h8 hgood2 => ?_
  obtain ⟨x_z, c_z, cs_z, hl8_eq, hcs_len, hzs_eq⟩ := BLD.grp6P_run (powOKT (2 ^ 54)) h8
  refine FH.req fun hzim => ?_
  let z0 : FE2 := FE2.ofE2 (e2OfE c_z)
  let m0 : Fin 19 → FE2 := fun j => FE2.ofE2 (e2OfE (cs_z[j.val]'(by omega)))
  have hzs_w : wordsF zs = z0 :: List.ofFn m0 := by
    rw [hzs_eq, wordsF, List.map_cons, List.map_map]
    refine congrArg (z0 :: ·) (List.ext_getElem (by rw [List.length_map, hcs_len, List.length_ofFn]) fun i _ _ => ?_)
    simp only [m0, List.getElem_map, List.getElem_ofFn, Function.comp_apply]
  have hzim0 : z0.im ≠ 0 := by
    rw [hzs_w, List.getD_cons_zero] at hzim
    exact hzim
  have hz_gen : IsGenerator B32 z0.toE2 := ze_gen z0 hzim0
  have hz_mem : (gv (k := 20) zs 0) ∈ P17aOne.GensIm := by
    rw [P17aOne.mem_GensIm, gv, hzs_eq, Fin.val_zero, List.getD_cons_zero]
    have : z0.toE2 = e2OfE c_z := FE2.toE2_ofE2 _
    rw [← this]; exact (toE2_im_ne_zero z0).mpr hzim0
  have hst2_len : st.2.length = 10 := by rw [hrvec]; simp
  let o : Out E2 :=
    ⟨fun j => gv chi j, pinAt (wordsF pins),
      (rvec, Lout, st.1),
      hP.1, scale z0.toE2, fun j => (m0 j).toE2⟩
  have ho_sound : ∀ G, o.Valid σ bFmt (bFmt.coord 0) MathBridge.xs V (fun _ => 0) 69888 1563868 G →
      (∑ u, ωStepH cl rs u (PolyMultLevels.fold bFmt fun a => (f o.χ o.π (a, u) : B32[X]), 0)) =
        foldsC 6 rs cl.2 ∧
      ({x ∈ passes V σ o.ζ o.Z G | ev (σ.word bFmt (f o.χ o.π)) x ≠ V x} : Finset D).card ≤ 18 := by
    have hζeq : scale (gv (k := 20) zs 0) = o.ζ :=
      congrArg scale (by rw [gv, hzs_eq]; simp [z0, FE2.toE2_ofE2])
    have hZeq : (fun j : Fin 19 => gv (k := 20) zs j.succ) = o.Z := funext fun j => by
      simp [o, gv, hzs_eq, m0, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : j.val < cs_z.length), FE2.toE2_ofE2]
    have hg2 := hnext2 (⟨scale (gv (k := 20) zs 0), (scale_gen _).mpr hz_mem⟩,
      fun j : Fin 19 => gv (k := 20) zs j.succ) (hgood2 hz_mem)
    dsimp only [Proto.RBR] at hg2
    intro G hv
    have hg2' := hg2 G
    rw [hζeq, hZeq] at hg2'
    exact hg2' hv
  have ho1 : o.out.1 = linOut (wordsF st.2) := by
    funext i
    simp only [o, linOut, wordsF, hrvec, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
      FE2.toE2_ofE2]
  have houter : outerVal o (fun _ => 0) = o.out.2.2 := by
    rw [outerVal_eq_outerCalc cl hma rs st.2 h_ev hst2_len o ho1 hLout.symm (congrArg Subtype.val hhP.symm)]
    have := outer_guard cl rsF (FE2.ofE2 st.1) (wordsF st.2) (wordsF h_ev) hcheckSC
    rw [FE2.toE2_ofE2] at this
    exact this.symm
  have hlink : Link (fun _ => 0) o (wordsF chi) (wordsF pins) (wordsF h_ev) (wordsF st.2) z0 m0 :=
    { chiEq := funext fun j => by
        simp [o, gv, wordsF, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases chi[j.val]? <;> simp [FE2.toE2_ofE2]
      pinsEq := rfl
      rEq := ho1
      zEq := rfl
      mEq := rfl
      hEq := by change hP.1.eval _ = _; rw [← hhP]; exact hPoly_eval h_ev hhlen z0
      outer := houter
      gen := hz_gen }
  rw [hzs_w]
  set h_mid := h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6 ++ l8
  have hcm_mid : commits h_mid = commits h₀ := by
    have hcm8 : commits l8 = [] := by
      rw [hl8_eq]; simp [commits, commits_map_sample]
    have hcm2 : commits l2 = [] := allRS_commits hrs2
    have hcm_before5 : commits (h₀ ++ l0 ++ l1 ++ l2 ++ l4) = commits h₀ := by
      simp only [VerifierProgram.commits_app, hcm0, hcm1, hcm2, hcm4, List.append_nil]
    have hcm_5 : commits (h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5) = commits h₀ := hcm5.trans hcm_before5
    simp only [h_mid, VerifierProgram.commits_app, hcm_5, hcm6, hcm8, List.append_nil]
  have hlen_mid : h_mid.length = h₀.length + 214 := by
    have hl8 : l8.length = 21 := by rw [hl8_eq]; simp [hcs_len]
    have hlen_before5 : (h₀ ++ l0 ++ l1 ++ l2 ++ l4).length = h₀.length + 89 := by
      simp only [List.length_append, hl0, hl1, hl2, hl4]
    simp only [h_mid, List.length_append, hlen5, hlen_before5, hl6, hl8]
  refine (sampleFH σ hs hlink rsF hiF h_mid (hcm_mid.symm ▸ hstart)).weaken ?_
  intro b_res l_samp _ hsamp hb_res
  obtain ⟨sv, v, _, hcs0_eq, hsmp_at, hans_at, hfin⟩ := hsamp hb_res
  rw [hcm_mid] at hfin hcs0_eq
  obtain ⟨w_fin, t_fin, hFinal, hNamed⟩ := hfin
  obtain ⟨bo, γv, rv, hRun, hΘ, hGoodS⟩ := hFinal
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq hΘ
  obtain ⟨D0, P0, hnm0, _, _, _, _, _⟩ := hGoodS S0 hS0_sub hS0_card
  have hVal0 : o.Valid σ bFmt (bFmt.coord 0) MathBridge.xs V (fun _ => 0) 69888 1563868
      (decoded σ (tableB σ (readT D0 P0))) := by
    rwa [NamedValid, named_eq σ (gv sv) v _ D0 P0 hnm0] at hNamed
  obtain ⟨hclaim0, herr0⟩ := ho_sound _ hVal0
  obtain ⟨cRe0, cIm0, hUfull_eq, hUlow_ev, hDegU, hWtU⟩ := claim_eq_foldsW cl hma rs hi σ hs (f o.χ o.π) hclaim0
  set Ulow := σ.word bFmt (f o.χ o.π)
  set Ufull : Tup E2 0 := fun _ =>
    (∑ x : Fin 65536, C (⟨cRe0 x, cIm0 x⟩ : E2) * novelF x.val) + highF 16 6 hi
  have hQ0_eq : Q0 (commits (h_mid ++ l_samp)) = Q0 (commits h₀) := by
    funext u p; unfold Q0 Lvm6.Subfield32.Deployed.wordE; rw [hcs0_eq]
  have hAgree_of : ∀ (cs' : Caps) (rs' : List (Rnd E2)) (Uf : Tup E2 0),
      rs' = rs → Q0 cs' = Q0 (commits h₀) → Uf lane0 = Ulow + highF 16 6 hi →
      ∀ G, o.Valid σ bFmt (bFmt.coord 0) MathBridge.xs V (fun _ => 0) 69888 1563868 G →
      ({x ∈ passes V σ o.ζ o.Z G | ev Ulow x ≠ V x} : Finset D).card ≤ 18 →
      1500066 ≤ (agree dom0 Uf (foldsQ dom0 6 rs' (Q0 cs'))).card := by
    intro cs' rs' Uf hrs' hcs' hUf G hVG herrG
    rw [hrs']
    let e := domBEquiv 25 (by decide)
    let goodD : Finset D := (passes V σ o.ζ o.Z G).filter fun x => ev Ulow x = V x
    have hcard_good : 1563868 - 18 ≤ goodD.card := by
      have h1 : goodD.card + ({x ∈ passes V σ o.ζ o.Z G | ev Ulow x ≠ V x} : Finset D).card =
          (passes V σ o.ζ o.Z G).card :=
        Finset.card_filter_add_card_filter_not (s := passes V σ o.ζ o.Z G) (p := fun x => ev Ulow x = V x)
      have h2 : (passes V σ o.ζ o.Z G).card ≤ goodD.card + 18 := by
        rw [← h1]; exact Nat.add_le_add_left herrG goodD.card
      exact Nat.sub_le_of_le_add (hVG.1.2.2.trans h2)
    have hsub : goodD.map e.symm.toEmbedding ⊆ agree dom0 Uf (foldsQ dom0 6 rs (Q0 cs')) := by
      intro p hp
      rw [mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have heq_ev := (mem_filter.mp hx).2
      rw [LeanVM.Protocol.Whir.AffineCombiner.mem_agree]
      intro u
      have hu : u = lane0 := Subsingleton.elim _ _
      subst hu
      dsimp only [Equiv.coe_toEmbedding]
      rw [hUf, eval_add, hcs']
      have hx_eq : e (e.symm x) = x := e.apply_symm_apply x
      have hdom_eq : dom0 (e.symm x) = algebraMap B32 E2 (x : B32) := by
        have := congrArg (fun y : D => algebraMap B32 E2 (y : B32)) hx_eq
        rw [← this]
        exact (domB_coe 25 (by decide) (e.symm x)).symm
      have hU_ev : Ulow.eval (dom0 (e.symm x)) = V (e (e.symm x)) := by
        rw [hdom_eq, show Ulow.eval (algebraMap B32 E2 (x : B32)) = ev Ulow x from rfl, heq_ev, hx_eq]
      rw [hU_ev]
      dsimp only [V, e]
      rw [rowWord_eq_f6_hiEval rs hi (commits h₀) wd0 Wc0 hc0 (e.symm x), hiEval_eq_highF]
      have h2 : Lvm6.StepH.IR.hiEval hi (e.symm x).val + Lvm6.StepH.IR.hiEval hi (e.symm x).val = 0 := by
        rw [← two_mul, two_E2, zero_mul]
      linear_combination h2
    calc 1500066 ≤ 1563868 - 18 := by norm_num
      _ ≤ goodD.card := hcard_good
      _ = (goodD.map e.symm.toEmbedding).card := (card_map _).symm
      _ ≤ _ := card_le_card hsub
  have hAgree0 := hAgree_of (commits (h_mid ++ l_samp)) rs Ufull rfl hQ0_eq hUfull_eq _ hVal0 herr0
  rw [hcm0] at hfp
  have hb_false : b = false := hfp.live Ufull hDegU (by rwa [← hQ0_eq]) hWtU
  refine ⟨hb_false, fun ha_whir => ⟨h₀.length, ?_, ha_whir, ?_⟩⟩
  · have hpref : h_mid ++ l_samp = h₀ ++ (l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6 ++ l8 ++ l_samp) := by
      simp only [h_mid, List.append_assoc]
    rw [hpref, List.take_left, hstart.1]
  · let a : Lvm6.StepH.Fill.Args :=
      { cs := commits (h_mid ++ l_samp)
        rs0 := rs
        hi0 := hi
        zeta := z0.toE2
        Z := fun j => (m0 j).toE2
        ss := gv sv
        vv := v
        l2 := (h_mid ++ l_samp).drop (h₀.length + 682) }
    have hl2_eq : a.l2 = (h_mid ++ l_samp).drop (h_mid.length + 468) := by
      show (h_mid ++ l_samp).drop (h₀.length + 682) = _
      rw [hlen_mid]
    refine ⟨a, w_fin, t_fin, bo, γv, rv, rfl, ?_, ?_, hl2_eq ▸ hRun, hΘ, ?_⟩
    · intro hN641
      refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, fun k hk => ?_, fun k _ => ?_⟩
      · obtain ⟨c, c', h1', h2', ha1, ha2⟩ := hrs_at k hk
        have hget : (rs.map fun r => (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : k < rs.length), Option.map_some, Option.getD_some]
        rw [hget]
        refine ⟨⟨c, ?_, ha1.symm⟩, ⟨c', ?_, ha2.symm⟩⟩
        · simp only [h_mid, List.append_assoc]
          rw [List.getElem?_append_right (by omega), hN641,
            show 646 + 7 * k - 641 = 7 * k + 5 by omega, List.getElem?_append_left (by omega)]
          exact h1'
        · simp only [h_mid, List.append_assoc]
          rw [List.getElem?_append_right (by omega), hN641,
            show 647 + 7 * k - 641 = 7 * k + 6 by omega, List.getElem?_append_left (by omega)]
          exact h2'
      · obtain ⟨c, hc, heq⟩ := hhi_at k hk
        refine ⟨c, ?_, heq⟩
        simp only [h_mid, List.append_assoc]
        rw [List.getElem?_append_right (by omega), hN641,
          show 683 + k - 641 = 42 + k by omega, List.getElem?_append_right (by omega), hl0,
          Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
        exact hc
      · refine ⟨c_z, ?_, (FE2.toE2_ofE2 _).symm⟩
        have hlen6 : (h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6).length = 834 := by
          have hlen_before5 : (h₀ ++ l0 ++ l1 ++ l2 ++ l4).length = h₀.length + 89 := by
            simp only [List.length_append, hl0, hl1, hl2, hl4]
          simp only [List.length_append, hlen5, hlen_before5, hl6, hN641]
        have hre : h_mid ++ l_samp = (h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6) ++ (l8 ++ l_samp) := by
          simp only [h_mid, List.append_assoc]
        rw [hre, List.getElem?_append_right (by omega), hlen6, hl8_eq]; rfl
      · refine ⟨cs_z[k.val]'(by omega), ?_, (FE2.toE2_ofE2 _).symm⟩
        have hlen6 : (h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6).length = 834 := by
          have hlen_before5 : (h₀ ++ l0 ++ l1 ++ l2 ++ l4).length = h₀.length + 89 := by
            simp only [List.length_append, hl0, hl1, hl2, hl4]
          simp only [List.length_append, hlen5, hlen_before5, hl6, hN641]
        have hre : h_mid ++ l_samp = (h₀ ++ l0 ++ l1 ++ l2 ++ l4 ++ l5 ++ l6) ++ (l8 ++ l_samp) := by
          simp only [h_mid, List.append_assoc]
        rw [hre, List.getElem?_append_right (by omega), hlen6, hl8_eq,
          show 836 + k.val - 834 = (k.val + 1) + 1 by omega,
          List.cons_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hcs_len]), List.getElem?_map,
          List.getElem?_eq_getElem (by omega : k.val < cs_z.length)]; rfl
      · have := hsmp_at k
        rwa [hlen_mid, hN641, show 641 + 214 + 2 + k.val = 857 + k.val by omega] at this
      · have := hans_at k hk
        rwa [hlen_mid, hN641, show 641 + 214 + 306 + k = 1161 + k by omega] at this
      · simp only [a, List.getElem?_drop, hN641, show 641 + 682 + k = 1323 + k by omega]
    · change GoodRs dom0 (fun s => (midB0L.par s).A) d0 6 1 rs (Q0 (commits (h_mid ++ l_samp))) (W0 cl) cl.2
      rw [hQ0_eq]; exact hfp.2.2
    · intro S hS_sub hS_card
      obtain ⟨D, P, hnm, hmon, hpin, hker_ne, hker_mul, _⟩ := hGoodS S hS_sub hS_card
      refine ⟨D, P, hmon, hpin, hker_ne, hker_mul, fun Tc hRep => ?_⟩
      intro f6 Zf
      have hVG : o.Valid σ bFmt (bFmt.coord 0) MathBridge.xs V (fun _ => 0) 69888 1563868
          (decoded σ (tableB σ (readT D P))) := by
        rwa [NamedValid, named_eq σ (gv sv) v _ D P hnm] at hNamed
      obtain ⟨_, herrG⟩ := ho_sound _ hVG
      let psiP : ℕ → Polynomial K := fun a' =>
        if ha : a' < 4 then (ψ σ (scale a.zeta) (fun l : Fin 19 => Zf l.val) ⟨a', ha⟩).map toK else 0
      have hZ_eq : (fun l : Fin 19 => Zf l.val) = o.Z := funext fun l => by
        simp only [Zf, dite_eq_left l.isLt, o, a]
      have hfd := fun (a' : Fin 4) => fd_ok σ hs.1 a.zeta hz_gen Zf a'
      let e := domBEquiv 25 (by norm_num)
      have hVeq_all : ∀ p : Fin (2 ^ 25), V (e p) = f6 p.val + Lvm6.StepH.IR.hiEval a.hi0 p.val := fun p => by
        have hf6p : f6 p.val = foldsQ dom0 6 rs (Q0 (commits (h_mid ++ l_samp))) lane0 p := by
          simp only [f6, dite_eq_left p.isLt, a]
        rw [hf6p, hQ0_eq]
        exact rowWord_eq_f6_hiEval rs hi (commits h₀) wd0 Wc0 hc0 p
      have hpass_iff : ∀ p : Fin (2 ^ 25),
          e p ∈ passes V σ o.ζ o.Z (decoded σ (tableB σ (readT D P))) ↔
          (∑ a' ∈ range 4, (psiP a').eval (Lvm6.Subfield32.point p.val) *
              Lvm6.StepH.IR.coordE2 (f6 p.val + Lvm6.StepH.IR.hiEval a.hi0 p.val) a') =
            encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec (gColsOf Tc)) p.val := fun p => by
        simp only [passes, passing, mem_filter, mem_univ, true_and]
        have htoK_inj : Function.Injective toK := fun x y hxy =>
          (algebraMap B32 E2).injective (by rw [← toK_emb, ← toK_emb, hxy])
        rw [← htoK_inj.eq_iff, decoded_eval_eq_unpackGVec σ hs hRep p, map_sum,
          ← Fin.sum_univ_eq_sum_range, eq_comm]
        have hlhs : (∑ x : Fin 4, toK (ev (ψ σ o.ζ o.Z x) (e p) *
              (bFmt.repr (V (e p))) x)) =
            ∑ i : Fin 4, (psiP i.val).eval (Lvm6.Subfield32.point p.val) *
              Lvm6.StepH.IR.coordE2 (f6 p.val + Lvm6.StepH.IR.hiEval a.hi0 p.val) i.val := by
          refine sum_congr rfl fun a' _ => ?_
          rw [map_mul, ← toK_bFmt_coord _ a', Basis.coord_apply, hVeq_all p]
          refine congrArg (· * _) ?_
          simp only [psiP, dite_eq_left a'.isLt, hZ_eq]
          rw [ev, Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.eval_map_apply, domBEquiv_toK p]
        rw [hlhs]
      refine ⟨psiP, cRe0, cIm0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a' ha'
        simp only [psiP, dite_eq_left ha']
        exact (hfd ⟨a', ha'⟩).1
      · intro a' ha' j hj
        simp only [psiP, dite_eq_left ha']
        exact (hfd ⟨a', ha'⟩).2 j hj
      · have hcard_eq : (passes V σ o.ζ o.Z (decoded σ (tableB σ (readT D P)))).card =
            ((range (2 ^ 25)).filter fun p =>
              (∑ a' ∈ range 4, (psiP a').eval (Lvm6.Subfield32.point p) *
                  Lvm6.StepH.IR.coordE2 (f6 p + Lvm6.StepH.IR.hiEval a.hi0 p) a') =
                encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec (gColsOf Tc)) p).card := by
          refine card_bij (fun x _ => (e.symm x).val) (fun x hx => ?_)
            (fun x _ y _ hxy => e.symm.injective (Fin.ext hxy))
            (fun p hp => ⟨e ⟨p, mem_range.mp (mem_filter.mp hp).1⟩, ?_, by simp⟩)
          · rw [mem_filter, mem_range]
            refine ⟨(e.symm x).isLt, (hpass_iff (e.symm x)).mp (by rwa [e.apply_symm_apply])⟩
          · exact (hpass_iff ⟨p, mem_range.mp (mem_filter.mp hp).1⟩).mpr (mem_filter.mp hp).2
        rw [← hcard_eq]
        exact hVG.1.2.2
      · refine (card_le_card_of_injOn
          (fun j => if hj : j < 2 ^ 25 then e ⟨j, hj⟩ else e ⟨0, by norm_num⟩)
          (fun j hj => ?_) (fun j1 hj1 j2 hj2 hjeq => ?_)).trans herrG
        · simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at hj
          have hmem_filt := List.mem_of_mem_take hj.1
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem_filt
          have hj_lt : j < 2 ^ 25 := hmem_filt.1
          simp only [dite_eq_left hj_lt, coe_filter, Set.mem_ofPred_eq]
          refine ⟨(hpass_iff ⟨j, hj_lt⟩).mpr hmem_filt.2, ?_⟩
          intro heq_uv
          have hdom_eq : dom0 ⟨j, hj_lt⟩ = algebraMap B32 E2 ((e ⟨j, hj_lt⟩ : B32)) :=
            (domB_coe 25 (by decide) ⟨j, hj_lt⟩).symm
          have hev_u : ev Ulow (e ⟨j, hj_lt⟩) =
              ⟨encN Lvm6.Subfield32.point cRe0 j, encN Lvm6.Subfield32.point cIm0 j⟩ := by
            rw [ev, ← hdom_eq]; exact hUlow_ev ⟨j, hj_lt⟩
          have heq_f : f6 j + Lvm6.StepH.IR.hiEval a.hi0 j =
              ⟨encN Lvm6.Subfield32.point cRe0 j, encN Lvm6.Subfield32.point cIm0 j⟩ :=
            (hVeq_all ⟨j, hj_lt⟩).symm.trans (heq_uv.symm.trans hev_u)
          rcases hj.2 with hre | him
          · rw [heq_f] at hre; exact hre (by dsimp only)
          · rw [heq_f] at him; exact him (by dsimp only)
        · simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at hj1 hj2
          have h1' := (List.mem_filter.mp (List.mem_of_mem_take hj1.1)).1
          have h2' := (List.mem_filter.mp (List.mem_of_mem_take hj2.1)).1
          rw [List.mem_range] at h1' h2'
          simp only [dite_eq_left h1', dite_eq_left h2'] at hjeq
          exact congrArg Fin.val (e.injective hjeq)
      · exact hDegU
      · exact hAgree_of a.cs a.rs0 _ rfl hQ0_eq hUfull_eq _ hVG herrG
      · have hU_eq : (fun _ : Fin 0 → Bool =>
            (∑ x : Fin 65536, Polynomial.C (⟨cRe0 x, cIm0 x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) +
              Lvm6.Subfield32.Deployed.highF 16 6 a.hi0) = Ufull := rfl
        have hW0 : Subfield32.Deployed.WtE.den (w₀B cl) = W0 cl := rfl
        rw [hW0, hU_eq]
        exact hWtU

/-- **Step H doom seam** (`SeamDoom whirStepH`). -/
theorem seamDoom_stepH : Lvm6.Whir.PQ.SeamDoom whirStepH := fun cl hma => by
  obtain ⟨sf⟩ := whirStepH_core cl hma true
  refine ⟨sf.mono (fun h hh => doomFirst cl h ⟨hh.1, hh.2.1⟩ hh.2.2) (fun b _ hb => ?_) le_rfl⟩
  cases b with
  | false => rfl
  | true => exact absurd (hb rfl).1 (by decide)

/-- **Step H good-history seam** (under `MA 22 (w₀B cl).2`, discharged in `foundAdaptiveW`). -/
theorem seamGoodMA_stepH :
    ∀ cl : StackClaim6, MA 22 (w₀B cl).2 →
      Nonempty (ASpecFam (whirStepH cl)
        (fun h => (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc))
        (fun b h => b = true → GStepH cl h) εIB_enn) := fun cl hma => by
  obtain ⟨sf⟩ := whirStepH_core cl hma false
  exact ⟨sf.mono (fun h hh => ⟨hh, fun hf => absurd hf (by decide)⟩) (fun _ _ hb h => (hb h).2) le_rfl⟩

end Lvm6.StepH.Seam
end



section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Lvm6.StepH.Seam

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ
open Lvm6.CompactB Lvm6.XB Lvm6.Cert Lvm6.Subfield32.Deployed Lvm6.Subfield32.Fast.StepH
open Lvm6.Whir.PQ.BLD (bFmt)
open LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir (bitsToNat bitsToNat_lt bitsToNat_testBit)
open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)
open Lvm.Bip (ExBip VBip SameNQ nodup_snd_of_not_fullBad)
open Lvm6.BipBridge (front_histB_mchg rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad)
open Lvm6.Subfield32.Snd (ok₂)
open Polynomial Finset
open scoped NNReal ENNReal

/-! ### Step H Extractor Descent, Replay, and Certificate -/

/-- The two-tree Step H chain messages and fill sources lie in the compact front's regions. -/
theorem regionsB_stepH : RegionsB := by
  refine ⟨?_, Lvm6.StepH.Fill.srcsB_inRegion8⟩
  unfold Lvm6.XB.msgsB inRegion8; decide +kernel

/-- Level-0 transition for Step H: expand + 6 folds (`tr0IRB`), followed by the Step H glue (`stepHFullGlueIR`). -/
def trStepH0 : XIR :=
  .seq (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0))
       (Lvm6.StepH.IR.stepHFullGlueIR Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0))

/-- Level-0 `LevelX` for Step H (same `gsB0`, `BD 0`, `colBD 0`, `strD 0` as `LvB FDep 0`). -/
def lvStepH0 : LevelX :=
  ⟨trStepH0, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩

/-- Complete back half of the Step H shape-B extractor:
`fillStepH ; bld ; x2PD ; levelX 0 lvStepH0 ; finXB`. -/
def descStepH : XIR :=
  .seq Lvm6.StepH.Fill.bridge (.seq (Lvm6.Subfield32.Desc.levelX 0 lvStepH0) Lvm6.XB.finXB)

private def lv0GroupsStepH : XIR :=
  .seq (.blk [.const rRd 0])
    (Lvm6.Subfield32.Desc.groupsX (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0)
      Lvm6.Subfield32.Desc.gsB0)

/-- Fast structural + budget bounds for `tr0IRB`, `lv0GroupsStepH`, and `finXB`:
`wellFormed`/`fixed`/`hasOutF` come in 0 ms from `Subfield32.descB_checked`;
`cost`/`sizeIR` are checked per-component so `decide +kernel` stays tiny and fast. -/
private theorem lv0Fixed_parts :
    let t0 := Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)
    Lvm6.Subfield32.Static.wellFormed t0 = true ∧
    Lvm6.Subfield32.Static.fixed t0 = true ∧
    Lvm6.FD.hasOutF t0 = false ∧
    Lvm6.Subfield32.Static.wellFormed lv0GroupsStepH = true ∧
    Lvm6.Subfield32.Static.fixed lv0GroupsStepH = true ∧
    Lvm6.FD.hasOutF lv0GroupsStepH = false ∧
    Lvm6.Subfield32.Static.wellFormed Lvm6.XB.finXB = true ∧
    Lvm6.Subfield32.Static.fixed Lvm6.XB.finXB = true ∧
    Lvm6.FD.hasOutF Lvm6.XB.finXB = false := by
  obtain ⟨hw, hf, ho, -, -⟩ := Lvm6.Subfield32.descB_checked
  have hdesc : Lvm6.Subfield32.Desc.descB FDep =
      .seq (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB FDep 2))
      (.seq (Lvm6.Subfield32.Desc.levelX 1 (Lvm6.Subfield32.Desc.LvB FDep 1))
      (.seq (Lvm6.Subfield32.Desc.levelX 0 (Lvm6.Subfield32.Desc.LvB FDep 0)) Lvm6.XB.finXB)) := rfl
  have hlv0 : Lvm6.Subfield32.Desc.levelX 0 (Lvm6.Subfield32.Desc.LvB FDep 0) =
      .seq (.seq (Lvm6.X.glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (FDep.hi 0)
        (XGB.colBD 0) (XGB.strD 0))
        (Lvm6.Subfield32.Desc.tr0IRB (XGB.ht6 0) (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)))
        lv0GroupsStepH := rfl
  have hht0 : XGB.ht6 0 = 25 := rfl
  have sw : ∀ p q, Lvm6.Subfield32.Static.wellFormed (.seq p q) =
      (Lvm6.Subfield32.Static.wellFormed p && Lvm6.Subfield32.Static.wellFormed q) := fun _ _ => rfl
  have sf : ∀ p q, Lvm6.Subfield32.Static.fixed (.seq p q) =
      (Lvm6.Subfield32.Static.fixed p && Lvm6.Subfield32.Static.fixed q) := fun _ _ => rfl
  have sh : ∀ p q, Lvm6.FD.hasOutF (.seq p q) =
      (Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q) := fun _ _ => rfl
  rw [hdesc, hlv0, sw, sw, sw, sw, sw] at hw
  rw [hdesc, hlv0, sf, sf, sf, sf, sf] at hf
  rw [hdesc, hlv0, sh, sh, sh, sh, sh] at ho
  rw [hht0] at hw hf ho
  simp only [Bool.and_eq_true, Bool.or_eq_false_iff] at hw hf ho
  exact ⟨hw.2.2.1.1.2, hf.2.2.1.1.2, ho.2.2.1.1.2,
         hw.2.2.1.2, hf.2.2.1.2, ho.2.2.1.2,
         hw.2.2.2, hf.2.2.2, ho.2.2.2⟩

private theorem lv0Fixed_budget :
    let t0 := Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)
    cost t0 0 + cost lv0GroupsStepH 0 + cost Lvm6.XB.finXB 0 ≤ 98000000000000 ∧
    sizeIR t0 + sizeIR lv0GroupsStepH + sizeIR Lvm6.XB.finXB ≤ 197000 := by
  decide +kernel

theorem descStepH_checked :
    WF descStepH ∧ NoLoopT descStepH ∧ (∀ t, outs descStepH t = 0) ∧
    (∀ t, cost descStepH t ≤ 245000000000000) ∧ sizeIR descStepH ≤ 512000 := by
  open Lvm6.Subfield32.Static in
  have hbr := Lvm6.StepH.Fill.prices.2
  have hfill := Lvm6.StepH.Fill.fillChecked
  have hterm := Lvm6.Whir.PQ.BLD.terminalPrice
  have hglue_wf := Lvm6.StepH.IR.stepHFullGlueIR_wf Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)
  have hglue_nl := Lvm6.StepH.IR.stepHFullGlueIR_noLoopT Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)
  have hglue_ho := Lvm6.StepH.IR.stepHFullGlueIR_hasOutF Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)
  have hglue_c := Lvm6.StepH.IR.stepHFullGlueIR_cost Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0) 0
  have hglue_s := Lvm6.StepH.IR.stepHFullGlueIR_size Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)
  obtain ⟨hw_t0, hf_t0, ho_t0, hw_gs, hf_gs, ho_gs, hw_fin, hf_fin, ho_fin⟩ := lv0Fixed_parts
  obtain ⟨hcF, hsF⟩ := lv0Fixed_budget
  have hlv : Lvm6.Subfield32.Desc.levelX 0 lvStepH0 = .seq trStepH0 lv0GroupsStepH := rfl
  have ho_seq : ∀ a b, Lvm6.FD.hasOutF (.seq a b) = (Lvm6.FD.hasOutF a || Lvm6.FD.hasOutF b) := fun _ _ => rfl
  have sc : ∀ a b, cost (.seq a b) 0 = cost a 0 + cost b 0 + 1 := fun _ _ => rfl
  have ss : ∀ a b, sizeIR (.seq a b) = sizeIR a + sizeIR b + 1 := fun _ _ => rfl
  have hwf_desc : WF descStepH := by
    rw [descStepH, hlv, trStepH0]
    exact ⟨(wellFormed_iff _).1 hbr.1, ⟨⟨(wellFormed_iff _).1 hw_t0, hglue_wf⟩, (wellFormed_iff _).1 hw_gs⟩, (wellFormed_iff _).1 hw_fin⟩
  have hnl_desc : NoLoopT descStepH := by
    rw [descStepH, hlv, trStepH0]
    exact ⟨(fixed_iff _).1 hbr.2.1, ⟨⟨(fixed_iff _).1 hf_t0, hglue_nl⟩, (fixed_iff _).1 hf_gs⟩, (fixed_iff _).1 hf_fin⟩
  have ho_desc : Lvm6.FD.hasOutF descStepH = false := by
    rw [descStepH, hlv, trStepH0, ho_seq, ho_seq, ho_seq, ho_seq,
      hbr.2.2.1, ho_t0, hglue_ho, ho_gs, ho_fin]
    rfl
  have hc_br : cost Lvm6.StepH.Fill.bridge 0 ≤ 56196798531848 := by
    rw [Lvm6.StepH.Fill.bridge, sc]
    exact (Nat.add_le_add_right (Nat.add_le_add hfill.2.2.2.1 hterm.1.le) 1).trans (by decide)
  have hs_br : sizeIR Lvm6.StepH.Fill.bridge ≤ 249101 := by
    rw [Lvm6.StepH.Fill.bridge, ss]
    exact (Nat.add_le_add_right (Nat.add_le_add hfill.2.2.2.2 hterm.2.le) 1).trans (by decide)
  have hc0 : cost descStepH 0 ≤ 245000000000000 := by
    rw [descStepH, hlv, trStepH0, sc, sc, sc, sc]
    generalize cost Lvm6.StepH.Fill.bridge 0 = c_br at hc_br ⊢
    generalize cost (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) 0 = c_t0 at hcF ⊢
    generalize cost (Lvm6.StepH.IR.stepHFullGlueIR Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)) 0 = c_gl at hglue_c ⊢
    generalize cost lv0GroupsStepH 0 = c_gs at hcF ⊢
    generalize cost Lvm6.XB.finXB 0 = c_fn at hcF ⊢
    omega
  have hs0 : sizeIR descStepH ≤ 512000 := by
    rw [descStepH, hlv, trStepH0, ss, ss, ss, ss]
    generalize sizeIR Lvm6.StepH.Fill.bridge = s_br at hs_br ⊢
    generalize sizeIR (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) = s_t0 at hsF ⊢
    generalize sizeIR (Lvm6.StepH.IR.stepHFullGlueIR Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)) = s_gl at hglue_s ⊢
    generalize sizeIR lv0GroupsStepH = s_gs at hsF ⊢
    generalize sizeIR Lvm6.XB.finXB = s_fn at hsF ⊢
    omega
  refine ⟨hwf_desc, hnl_desc, fun t => Lvm6.Subfield32.Static.outs_zero _ t ho_desc, fun t => ?_, hs0⟩
  rw [Lvm6.Subfield32.Static.cost_fixed _ t hnl_desc]
  exact hc0

theorem descOkGB_stepH : XB.DescOkGB descStepH where
  wf := descStepH_checked.1
  noLoopT := descStepH_checked.2.1
  outs := descStepH_checked.2.2.1
  cost := descStepH_checked.2.2.2.1

theorem sizeIR_descStepH : sizeIR descStepH ≤ 512000 := descStepH_checked.2.2.2.2

/-- Opening length identity: `N₀ = 641` for every Step H replay. -/
theorem n0_eq_stepH {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hs : List.Forall₂ (XB.EvSrcB S π L) XB.srcsB h) {cl : StackClaim6} {N₀ : ℕ} {b : Bool}
    (hN : (whirStepH cl).after (h.drop N₀) = some (.ret b)) : N₀ = 641 := by
  have h1 := Lvm6.X.after_length _ (follows_whirStepH cl) hN
  have h2 := hs.length_eq
  rw [XB.fill_okB.2.2.2.1] at h2
  have hdiff : (opsOf (levsB P17B) (sched6B P17B)).length =
      641 + (opsOf (levsB P17B) (openPartB P17B)).length ∧
      0 < (opsOf (levsB P17B) (openPartB P17B)).length := by
    rw [Lvm6.KBB.Four.scheduleParts, opsOpen_eq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hpre : 1 + ((opsOf (levsB P17B) (commitPartB P17B)).length +
        ((opsOf (levsB P17B) Lvm6.KBB.Four.phaseItems).length +
          (opsOf (levsB P17B) (ringPartB P17B)).length)) = 641 := by decide +kernel
    have hpos : 0 < opsH.length := by decide
    omega
  rw [List.length_drop] at h1
  omega

/-- Representation of `Ufull = msgPoly(cRe, cIm) + highF 16 6 hi` in `CT E2 0`. -/
private noncomputable def tc0Of (cRe cIm : Fin 65536 → K) (hi : List E2) : Lvm6.Subfield32.X.CT E2 0 :=
  fun _ x => if hx : x < 65536 then ⟨cRe ⟨x, hx⟩, cIm ⟨x, hx⟩⟩ else hi.getD (x - 65536) 0

private theorem repT_Ufull (cRe cIm : Fin 65536 → K) (hi : List E2) :
    let Ufull : Tup E2 0 := fun _ =>
      (∑ x : Fin 65536, Polynomial.C (⟨cRe x, cIm x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) +
        Lvm6.Subfield32.Deployed.highF 16 6 hi
    Lvm6.Subfield32.X.RepT (dB 0) (tc0Of cRe cIm hi) Ufull := by
  intro Ufull u
  have hd0 : dB 0 = 2 ^ 16 - 1 + 6 := rfl
  rw [hd0]
  show (∑ x : Fin 65536, Polynomial.C (⟨cRe x, cIm x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) +
      Lvm6.Subfield32.Deployed.highF 16 6 hi =
    ∑ x : Fin (2 ^ 16 - 1 + 6 + 1), Polynomial.C (tc0Of cRe cIm hi u x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X])
  have hlow : (∑ x : Fin 65536, Polynomial.C (⟨cRe x, cIm x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) =
      Lvm6.Subfield32.Deployed.msgPolyF 16 (fun v => tc0Of cRe cIm hi u (bitsToNat v)) := by
    rw [Lvm6.Subfield32.X.msgPolyF_eq_sum 16 (fun x => tc0Of cRe cIm hi u x),
      ← Fin.sum_univ_eq_sum_range (fun x : ℕ => Polynomial.C (tc0Of cRe cIm hi u x) * Lvm6.Subfield32.Deployed.novelF x) (2 ^ 16)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [tc0Of, dite_eq_left x.isLt]
  rw [hlow]
  exact Lvm6.Subfield32.X.msg_high_rep (κ := 16) (ℓ := 6) (by decide) (by decide)
    (fun x => tc0Of cRe cIm hi u x) hi fun s _ => by
      simp only [tc0Of]
      rw [dite_eq_right (by omega), show 2 ^ 16 + s - 65536 = s by omega]

private theorem colsRep_tc0 {M : Mem} {cRe cIm : Fin 65536 → K} {hi : List E2}
    (hRe : ∀ x < 65542, rdK M (XGB.colBD 0 + x) = if hx : x < 65536 then cRe ⟨x, hx⟩ else (hi.getD (x - 65536) 0).re)
    (hIm : ∀ x < 65542, rdK M (XGB.colBD 0 + XGB.strD 0 + x) = if hx : x < 65536 then cIm ⟨x, hx⟩ else (hi.getD (x - 65536) 0).im) :
    ColsRep (dB 0) (fun q x => rdK M (XGB.colBD 0 + XGB.strD 0 * q + x)) (tc0Of cRe cIm hi) := by
  intro u i x hx
  have hx' : x < 65542 := hx
  have hu : bitsToNat u = 0 := by have := bitsToNat_lt u; omega
  rw [hu, Nat.mul_zero, Nat.zero_add]
  fin_cases i
  · change rdK M (XGB.colBD 0 + XGB.strD 0 * 0 + x) = Lvm6.X.basisE2.coord 0 (tc0Of cRe cIm hi u x)
    rw [Nat.mul_zero, Nat.add_zero, hRe x hx', Lvm6.X.coord0_E2]
    dsimp only [tc0Of]
    split_ifs <;> rfl
  · change rdK M (XGB.colBD 0 + XGB.strD 0 * 1 + x) = Lvm6.X.basisE2.coord 1 (tc0Of cRe cIm hi u x)
    rw [Nat.mul_one, hIm x hx', Lvm6.X.coord1_E2]
    dsimp only [tc0Of]
    split_ifs <;> rfl

private theorem holdsW_of_frame {M₁ M₂ : Mem} {buf h m : ℕ} {W : Wd E2 (2 ^ h) m}
    (hW : HoldsW M₁ buf h m W)
    (hfr : ∀ x, buf ≤ x → x < buf + 2 * 2 ^ (h + m) → rd M₂ x = rd M₁ x) :
    HoldsW M₂ buf h m W := fun p u => by
  have hp := p.isLt
  have hu := bitsToNat_lt u
  have hlt : 2 * (p.val * 2 ^ m + bitsToNat u) + 1 < 2 * 2 ^ (h + m) := by
    rw [Nat.pow_add]
    have h1 : p.val * 2 ^ m + bitsToNat u < 2 ^ h * 2 ^ m := by nlinarith
    omega
  have e0 : rd M₂ (buf + 2 * (p.val * 2 ^ m + bitsToNat u)) = rd M₁ (buf + 2 * (p.val * 2 ^ m + bitsToNat u)) :=
    hfr _ (Nat.le_add_right _ _) (by omega)
  have e1 : rd M₂ (buf + 2 * (p.val * 2 ^ m + bitsToNat u) + 1) = rd M₁ (buf + 2 * (p.val * 2 ^ m + bitsToNat u) + 1) :=
    hfr _ (by omega) (by omega)
  exact (Lvm6.X.rdE2_of_frame e0 e1).trans (hW p u)

private theorem chainW_of_frame {M₁ M₂ : Mem} {h : ℕ} (hh : h ≤ 64) :
    ∀ {m j : ℕ} {bf : ℕ → ℕ} {ch : List (E2 × E2)} {W : Wd E2 (2 ^ h) (m + j)},
      Lvm6.Subfield32.X.ChainW M₁ h hh m j bf ch W →
      (∀ k ≤ j, ∀ x, bf k ≤ x → x < bf k + bsz h m j k → rd M₂ x = rd M₁ x) →
      Lvm6.Subfield32.X.ChainW M₂ h hh m j bf ch W
  | m, 0, bf, ch, W, hC, hfr =>
    holdsW_of_frame hC fun x hx1 hx2 =>
      hfr 0 le_rfl x hx1 (by
        have hb : bsz h m 0 0 = 2 * 2 ^ (h + m) := by simp [bsz]
        rwa [hb])
  | m, j + 1, bf, ch, W, ⟨h0, hr⟩, hfr =>
    ⟨holdsW_of_frame h0 fun x hx1 hx2 =>
       hfr 0 (Nat.zero_le _) x hx1 (by
         have hb : bsz h m (j + 1) 0 = 2 * 2 ^ (h + (m + j + 1)) := by
           unfold bsz; exact congrArg (fun e => 2 * 2 ^ e) (by omega)
         rwa [hb]),
     chainW_of_frame hh hr fun k hk x hx1 hx2 =>
       hfr (k + 1) (Nat.succ_le_succ hk) x hx1 (by
         have heq : bsz h m (j + 1) (k + 1) = bsz h m j k := by
           unfold bsz; exact congrArg (fun e => 2 * 2 ^ e) (by omega)
         rwa [heq])⟩

private theorem tabW_of_frame {M₁ M₂ : Mem} {j m tb tS : ℕ} {bf : ℕ → ℕ} {n : ℕ}
    (hT : TabW M₁ j m tb tS bf n)
    (hfr1 : ∀ x, tb ≤ x → x < tb + 2 * n → rd M₂ x = rd M₁ x)
    (hfr2 : ∀ x, tS ≤ x → x < tS + 2 * n → rd M₂ x = rd M₁ x) :
    TabW M₂ j m tb tS bf n := fun r hr => by
  obtain ⟨a1, a2, a3, a4⟩ := hT r hr
  exact ⟨(hfr1 _ (Nat.le_add_right _ _) (by omega)).trans a1,
         (hfr1 _ (by omega) (by omega)).trans a2,
         (hfr2 _ (Nat.le_add_right _ _) (by omega)).trans a3,
         (hfr2 _ (by omega) (by omega)).trans a4⟩

private theorem chainW6_bot {M : Mem} (hh : 25 ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)}
    {W : Wd E2 (2 ^ 25) (0 + 6)}
    (hC : Lvm6.Subfield32.X.ChainW M 25 hh 0 6 bf (rs.map fun r => (r.α, r.β)) W) :
    ∀ p, ∀ hp : p < 2 ^ 25, rdE2 M (bf 6 + 2 * p) =
      foldsQ (Lvm6.Subfield32.Deployed.domE 25 hh) 6 rs W lane0 ⟨p, hp⟩ := by
  have step : ∀ {m j : ℕ} {bf : ℕ → ℕ} {rs : List (Rnd E2)} {W : Wd E2 (2 ^ 25) (m + j)},
      Lvm6.Subfield32.X.ChainW M 25 hh m j bf (rs.map fun r => (r.α, r.β)) W →
      HoldsW M (bf j) 25 m (foldsQ (Lvm6.Subfield32.Deployed.domE 25 hh) j rs W) := by
    intro m j
    induction j with
    | zero => intro bf rs W h; exact h
    | succ j ih =>
      intro bf rs W ⟨_, hr⟩
      cases rs with
      | nil =>
        change Lvm6.Subfield32.X.ChainW M 25 hh m j (fun k => bf (k + 1)) []
          (foldQ (Lvm6.Subfield32.Deployed.domE 25 hh) 0 0 W) at hr
        exact ih (rs := []) hr
      | cons r rs' =>
        change Lvm6.Subfield32.X.ChainW M 25 hh m j (fun k => bf (k + 1)) (rs'.map fun r => (r.α, r.β))
          (foldQ (Lvm6.Subfield32.Deployed.domE 25 hh) r.α r.β W) at hr
        exact ih (rs := rs') hr
  have hbot := step hC
  intro p hp
  have h := hbot ⟨p, hp⟩ lane0
  have hl : bitsToNat lane0 = 0 := by have := bitsToNat_lt lane0; omega
  rw [hl, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h
  exact h

private theorem lvRunD_0B_stepH (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    {Gcols : ℕ → ℕ → BF64} {ζ : E2} {Z : ℕ → E2} {hi : List E2}
    {psiP : ℕ → Polynomial BF64} {cRe cIm : Fin 65536 → BF64}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
      (∀ p < 2 ^ 25, c.2.2 p = List.replicate 21 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
      ∀ p < 2 ^ 25, ∀ t < 43, rdK s.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (FDep.ch 0) 6 rs)
    (hGcols : ∀ q < 64, ∀ c < 546, rdK s.M (XGB.colBD 2 + q * XGB.strD 2 + c) = Gcols q c)
    (hZetaVal : rdE2 s.M Lvm6.StepH.Fill.zetaAddr = ζ)
    (hZVals : ∀ l < 19, rdE2 s.M (Lvm6.StepH.Fill.zAddr + 2 * l) = Z l)
    (hHiVals : ∀ k < 6, rdE2 s.M (FDep.hi 0 + 2 * k) = hi.getD k 0)
    (hPsiDeg : ∀ a < 4, (psiP a).degree < (8192 : ℕ))
    (hPsiPt : ∀ a < 4, ∀ j < 8192, (psiP a).eval (Lvm6.Subfield32.point j) =
      Lvm6.StepH.IR.psiPointFormula ζ a
        ((novelX Lvm6.Subfield32.point 1024).eval (Lvm6.Subfield32.point j))
        (encN Lvm6.Subfield32.point (fun l : Fin 19 => Lvm6.StepH.IR.maskCoeff Z a l.val) j))
    (hPassCard : 1563868 ≤ ((Finset.range (2 ^ 25)).filter fun p =>
      (∑ a ∈ Finset.range 4, (psiP a).eval (Lvm6.Subfield32.point p) *
          Lvm6.StepH.IR.coordE2 ((if hp : p < 2 ^ 25 then
            foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 rs
              (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs) lane0 ⟨p, hp⟩
          else 0) + Lvm6.StepH.IR.hiEval hi p) a) =
        encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec Gcols) p).card)
    (hErr : ((((List.range (2 ^ 25)).filter fun p => decide (
        (∑ a ∈ Finset.range 4, (psiP a).eval (Lvm6.Subfield32.point p) *
            Lvm6.StepH.IR.coordE2 ((if hp : p < 2 ^ 25 then
              foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 rs
                (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs) lane0 ⟨p, hp⟩
            else 0) + Lvm6.StepH.IR.hiEval hi p) a) =
          encN Lvm6.Subfield32.point (Lvm6.StepH.IR.unpackGVec Gcols) p)).take 1563868).toFinset.filter fun j =>
        ((if hp : j < 2 ^ 25 then
            foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 rs
              (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs) lane0 ⟨j, hp⟩
          else 0) + Lvm6.StepH.IR.hiEval hi j).re ≠ encN Lvm6.Subfield32.point cRe j ∨
        ((if hp : j < 2 ^ 25 then
            foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 rs
              (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs) lane0 ⟨j, hp⟩
          else 0) + Lvm6.StepH.IR.hiEval hi j).im ≠ encN Lvm6.Subfield32.point cIm j).card ≤ 18) :
    Lvm6.Subfield32.XGB.LvRun I 0 lvStepH0 s 25 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 6 ncB0 86 0
      (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) rs
      (Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1))) (tc0Of cRe cIm hi) := by
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e60 : 43 * 2 ^ 25 = 1442840576 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := Lvm6.Subfield32.XB.numB0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layB0
  have hcF : ∀ k < 6, regs ≤ FDep.ch 0 k ∧ FDep.ch 0 k + 4 ≤ XGB.wB6 0 := fun k hk =>
    XGB.cellsOK.1 0 (by norm_num) k hk
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := hrows
  -- Step 1: run tr0IRB
  have htr0 := Lvm6.Subfield32.XB.tr0IRB_sem I (h := 25) (by norm_num)
    (base := XGB.wB6 0) (bf := XGB.bfD 0) (ch := FDep.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0)
    (rs.map fun r => (r.α, r.β)) s hM (by decide +kernel)
    (by rw [e60, hw0]; norm_num) (Or.inl (by rw [e60]; exact (n1 0 (by norm_num)).2.2.1)) row hrow
    (cs := [c]) rfl hc1 hcr
    (fun k hk => ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk => ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' => Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by decide +kernel) (by decide +kernel) (le_trans (by decide +kernel) hsz) (le_trans (by decide +kernel) hsz) n3 (fun k hk => hch k hk)
  have hz1 : (semXIR I (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s).M.size = s.M.size := size_sem ..
  have htr_seq : semXIR I lvStepH0.tr s =
      semXIR I (Lvm6.StepH.IR.stepHFullGlueIR Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0))
        (semXIR I (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s) := by
    change semXIR I trStepH0 s = _
    rw [trStepH0, semXIR_seq]
  generalize semXIR I (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s = s1 at htr0 hz1 htr_seq
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := htr0
  rw [hweq] at t1
  have htr_low : ∀ x, regs ≤ x → x < 33604032 → rd s1.M x = rd s.M x := fun x hx hlt =>
    t6 x hx
      (fun k hk => Or.inl (lt_of_lt_of_le hlt (by interval_cases k <;> decide +kernel)))
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
  have htr_col2 : ∀ x, XGB.colBD 2 ≤ x → x < XGB.colBD 2 + 64 * XGB.strD 2 → rd s1.M x = rd s.M x := fun x hlo hhi =>
    t6 x (le_trans (by decide +kernel) hlo)
      (fun k hk => by
        interval_cases k
        · exact Or.inr (le_trans (by decide +kernel) hlo)
        · exact Or.inr (le_trans (by decide +kernel) hlo)
        · exact Or.inl (lt_of_lt_of_le hhi (by decide +kernel))
        · exact Or.inl (lt_of_lt_of_le hhi (by decide +kernel))
        · exact Or.inl (lt_of_lt_of_le hhi (by decide +kernel))
        · exact Or.inl (lt_of_lt_of_le hhi (by decide +kernel))
        · exact Or.inl (lt_of_lt_of_le hhi (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le hhi (by decide +kernel)))
      (Or.inl (lt_of_lt_of_le hhi (by decide +kernel)))
  -- Step 2: run stepHFullGlueIR on s1
  let f6 : ℕ → E2 := fun p =>
    if hp : p < 2 ^ 25 then
      foldsQ (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) 6 rs
        (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs) lane0 ⟨p, hp⟩
    else 0
  have hf6_s1 : ∀ p < 2 ^ 25, rdE2 s1.M (XGB.bfD 0 6 + 2 * p) = f6 p := fun p hp => by
    simp only [f6, dite_eq_left hp]
    exact chainW6_bot (by norm_num) t1 p hp
  have hG1 : ∀ q < 64, ∀ c < 546, rdK s1.M (XGB.colBD 2 + q * XGB.strD 2 + c) = Gcols q c := fun q hq c hc => by
    have hlo : XGB.colBD 2 ≤ XGB.colBD 2 + q * XGB.strD 2 + c := by omega
    have hhi : XGB.colBD 2 + q * XGB.strD 2 + c < XGB.colBD 2 + 64 * XGB.strD 2 := by
      have hs2 : XGB.strD 2 = 2 ^ 22 := rfl
      rw [Nat.add_assoc, hs2]
      exact Nat.add_lt_add_left (by clear * - hq hc; omega) (XGB.colBD 2)
    exact (congrArg Lvm.X.wK (htr_col2 _ hlo hhi)).trans (hGcols q hq c hc)
  have hZeta1 : rdE2 s1.M Lvm6.StepH.Fill.zetaAddr = ζ :=
    (Lvm6.X.rdE2_of_frame (htr_low _ (by decide +kernel) (by decide +kernel))
      (htr_low _ (by decide +kernel) (by decide +kernel))).trans hZetaVal
  have hZ1 : ∀ l < 19, rdE2 s1.M (Lvm6.StepH.Fill.zAddr + 2 * l) = Z l := fun l hl =>
    (Lvm6.X.rdE2_of_frame
      (htr_low _ (le_trans (by decide +kernel) (Nat.le_add_right _ _))
        (lt_of_lt_of_le (show Lvm6.StepH.Fill.zAddr + 2 * l < Lvm6.StepH.Fill.zAddr + 38 by omega) (by decide +kernel)))
      (htr_low _ (le_trans (by decide +kernel) (show Lvm6.StepH.Fill.zAddr ≤ Lvm6.StepH.Fill.zAddr + 2 * l + 1 by omega))
        (lt_of_lt_of_le (show Lvm6.StepH.Fill.zAddr + 2 * l + 1 < Lvm6.StepH.Fill.zAddr + 38 by omega) (by decide +kernel)))).trans (hZVals l hl)
  have hHi1 : ∀ k < 6, rdE2 s1.M (FDep.hi 0 + 2 * k) = hi.getD k 0 := fun k hk =>
    (Lvm6.X.rdE2_of_frame
      (htr_low _ (le_trans (by decide +kernel) (Nat.le_add_right _ _))
        (lt_of_lt_of_le (show FDep.hi 0 + 2 * k < FDep.hi 0 + 12 by omega) (by decide +kernel)))
      (htr_low _ (le_trans (by decide +kernel) (show FDep.hi 0 ≤ FDep.hi 0 + 2 * k + 1 by omega))
        (lt_of_lt_of_le (show FDep.hi 0 + 2 * k + 1 < FDep.hi 0 + 12 by omega) (by decide +kernel)))).trans (hHiVals k hk)
  have hFG := Lvm6.StepH.IR.stepHFullGlueIR_sem I s1 t3
    (by rw [hz1]; exact le_trans (by decide +kernel) hsz)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hG1 hZeta1 hZ1 hHi1 hf6_s1 hPsiDeg hPsiPt hPassCard hErr
  generalize semXIR I (Lvm6.StepH.IR.stepHFullGlueIR Lvm6.StepH.Fill.zetaAddr Lvm6.StepH.Fill.zAddr (FDep.hi 0)) s1 = s2 at hFG htr_seq
  obtain ⟨gRe, gIm, gInv, gO, gSz, gFr⟩ := hFG
  have hs2_eq : semXIR I lvStepH0.tr s = s2 := htr_seq
  -- Preserve ChainW and TabW across stepHFullGlueIR (all bfD 0 0..6, tbD 0, tSD 0 are < colBD 0 < hTb)
  have hfr_below_c0 : ∀ x, regs ≤ x → x < XGB.colBD 0 → rd s2.M x = rd s1.M x := fun x hx hlt =>
    gFr x hx
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
      (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt (by decide +kernel)))
  have t1' : Lvm6.Subfield32.X.ChainW (semXIR I lvStepH0.tr s).M 25 (by norm_num) 0 6 (XGB.bfD 0)
      (rs.map fun r => (r.α, r.β)) (Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1))) := by
    rw [hs2_eq, Lvm6.Subfield32.XB.midB0_word_take cs]
    exact chainW_of_frame (by norm_num) t1 fun k hk x hx1 hx2 =>
      hfr_below_c0 x (le_trans (n1 k hk).1 hx1) (lt_of_lt_of_le hx2 (n1 k hk).2.2.2)
  have t2' : TabW (semXIR I lvStepH0.tr s).M 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6 := by
    rw [hs2_eq]
    exact tabW_of_frame t2
      (fun x hx1 hx2 => hfr_below_c0 x (le_trans (by decide +kernel) hx1) (lt_of_lt_of_le hx2 (by decide +kernel)))
      (fun x hx1 hx2 => hfr_below_c0 x (le_trans (by decide +kernel) hx1) (lt_of_lt_of_le hx2 (by decide +kernel)))
  have hC2 : ColsRep (dB 0) (fun q x => rdK s2.M (XGB.colBD 0 + XGB.strD 0 * q + x)) (tc0Of cRe cIm hi) :=
    colsRep_tc0 gRe gIm
  have hM0 : 2 ^ 34 ≤ (semXIR I lvStepH0.tr s).M.size := by rw [hs2_eq, gSz, hz1]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I 0 lvStepH0 s s2 (h := 25) rfl (by norm_num)
    (fun _ => True) (gO.trans t4) hC2 (fun x _ hlx => absurd hlx (Nat.not_lt_zero x))
    t1' t2' (hs2_eq ▸ gInv) (by rw [hs2_eq]) (fun _ _ _ => by rw [hs2_eq])
    (fun _ _ _ => trivial) (by decide +kernel) (fun x hx => absurd hx (Nat.not_lt_zero x))
    (fun k hk => by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' => Lvm6.Subfield32.XB.grpsOKB0 _ hM0 t2' hL')
    Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.1 Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.2

/-- **The Step H descent (`DescendsPQ`)**: from any good replay `h_rep` satisfying `found ∧ RGBG GStepH`,
`descStepH` writes `pick6 IDB h` into the extractor heap. -/
theorem descendsStepH :
    Lvm6.Whir.PQ.Rep.DescendsPQ descStepH (Lvm6.KBB.Four.RGBG GStepH)
      (Lvm6.KBB.Four.progW whirStepH V.base6.Ti) := by
  intro Φ vk c π front raw L x h h_rep hE hsnq hpost hπ hexp hM hDom hFB
  obtain ⟨⟨hp, -⟩, cl, hma, ht, N₀, -, hWhirAcc, a, w, σt, bo, γv, rv, haCs, hAtLog, hGoodRs,
    hRunFin, hAgCard, hPinAll⟩ := hpost
  obtain ⟨hSep, -, hcm, hfor⟩ := front_histB_mchg Φ vk (Lvm6.KBB.Four.progW whirStepH V.base6.Ti) (ok₂ vk)
    (nodup_snd_of_not_fullBad hFB) (follows_progStepH x) (qlen_progStepH x) hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC regionsB_stepH (c := c) hπ hexp hM hDom.2.1 hDom.2.2
    (notStateHit_of_notFullBad hFB) hSep
  have hfor' := Lvm6.BipBridge.SameNQ.evSrcB hfor hsnq
  have hcm' : commits h_rep = (List.range 2).map (fun i =>
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
        rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (XB.capB raw i) p)) :=
    (Lvm.Bip.SameNQ.commits_eq hsnq).symm.trans hcm
  have hN0 : N₀ = 641 := n0_eq_stepH hfor' hWhirAcc
  have hAt : Lvm6.StepH.Fill.AtLog h_rep a := hAtLog hN0
  let inp := extractorInput c π L
  let I := inp.toArray
  let s0 := frontStBC inp
  have hsz0 : 2 ^ 34 ≤ s0.M.size := by
    simp only [s0, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hpre_eq : ∀ (d : XIR) (xs : List Word), preOutBC frontAllBC d xs = semXIR xs.toArray d (frontStBC xs) :=
    fun _ _ => rfl
  have hpre : preOutBC frontAllBC descStepH inp =
      semXIR I Lvm6.XB.finXB (semXIR I (Lvm6.Subfield32.Desc.levelX 0 lvStepH0)
        (semXIR I Lvm6.StepH.Fill.bridge s0)) := by
    rw [hpre_eq, descStepH, semXIR_seq, semXIR_seq]
  dsimp only [s0] at hsz0 hpre
  generalize frontStBC inp = t0 at hsz0 hpre m1 m2 m3 m4 m5
  -- Tree-1 word holds in t0.M at XGB.wB6 1
  have hWord1 : HoldsW t0.M (XGB.wB6 1) 22 (0 + 5) (BLD.wordOf a.cs) := by
    rw [haCs]
    change HoldsW t0.M (XGB.wB6 1) 22 (0 + 5)
      (Lvm6.Subfield32.Deployed.wordE false 1 (0 + 5) 22 ((commits h_rep).take (1 + 1)))
    have hlen : 1 < (commits h_rep).length := by rw [hcm']; simp
    have hg1 : (commits h_rep).getD 1 default =
        (22, 0 + 64, fun p => List.replicate 0 0 ++
          rowsBMchg 1 (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx 1)).getD default)))
            (XB.capB raw 1) p) := by
      rw [hcm', List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]; rfl
    refine Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 22) (ℓ := 5) hlen (by rw [hg1]) rfl rfl ?_
    intro p hp t ht'
    rw [hg1]
    change rdK t0.M (wBB 1 + occB 1 * p + t) = _
    simpa only [zpB, List.replicate_zero, List.nil_append, Nat.zero_add] using m3 1 (by decide) p hp t ht'
  -- Run StepH.Fill.bridge (fillStepH ; bld ; x2PD)
  have hFront : Lvm6.StepH.Fill.Front t0.M a ((schemeBU Φ vk (Lvm6.KBB.Four.progW whirStepH V.base6.Ti) (ok₂ vk)).atS x)
      front raw L h_rep :=
    ⟨m1, hsz0, hWord1, rfl, hM, hfor', m5, m4, hAt⟩
  have hSolved := Lvm6.StepH.Fill.bridge_sem I t0 a hFront
  generalize semXIR I Lvm6.StepH.Fill.bridge t0 = s1 at hSolved hpre
  obtain ⟨S, hSsub, hScard, hK⟩ := hSolved w σt bo γv rv hRunFin hAgCard
  obtain ⟨D, P, hMon, hPin, hNz, hMul, hTcAll⟩ := hPinAll S hSsub hScard
  obtain ⟨hRepAt2, hInv1, hSz1, hOut1, hCells1, hFr1⟩ := hK hNz D P hMon hPin hMul
  have hsz1 : 2 ^ 34 ≤ s1.M.size := hSz1.symm ▸ hsz0
  obtain ⟨Tc, hRepT2, hColsN2⟩ := hRepAt2
  obtain ⟨psiP, cRe, cIm, hPsiDeg, hPsiPt, hPassCard, hErr, hDeg, hAgree, hWt⟩ := hTcAll Tc hRepT2
  -- Extract Gcols from hColsN2
  have hGcols : ∀ q < 64, ∀ c < 546, rdK s1.M (XGB.colBD 2 + q * XGB.strD 2 + c) = gColsOf Tc q c := by
    intro q hq c hc
    let u : Fin (0 + 5) → Bool := fun j => (q / 2).testBit j
    have hu : bitsToNat u = q / 2 := LeanVM.Protocol.Whir.bitsToNat_testBit (by omega)
    let i : Fin 2 := ⟨q % 2, Nat.mod_lt _ (by decide)⟩
    have hi : 2 * bitsToNat u + i.val = q := by rw [hu]; dsimp only [i]; omega
    have hc' := hColsN2 u i (by rw [hi]; exact hq) c (by omega)
    rw [hi] at hc'
    change rdK s1.M (XGB.colBD 2 + XGB.strD 2 * q + c) = _ at hc'
    rw [Nat.mul_comm q (XGB.strD 2), hc']
    simp only [gColsOf, ite_eq_left hq]; rfl
  -- Tree-0 rows survive StepH.Fill.bridge (134M..1577M ⊂ [33.604M, 1.9B))
  have hRows0 : ∃ (row : ℕ → List BF64) (c0 : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c0.1 = 25 ∧
      (∀ p < 2 ^ 25, c0.2.2 p = List.replicate 21 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c0] =
        Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (commits h_rep) ∧
      ∀ p < 2 ^ 25, ∀ t < 43, rdK s1.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0 := by
    have hlen : 0 < (commits h_rep).length := by rw [hcm']; simp
    have hg0 : (commits h_rep).getD 0 default =
        (25, 21 + 43, fun p => List.replicate 21 0 ++
          rowsBMchg 0 (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx 0)).getD default)))
            (XB.capB raw 0) p) := by
      rw [hcm', List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]; rfl
    refine Lvm6.Subfield32.XB.rows0_bridgeB hlen (by rw [hg0]) ?_ ?_
    · intro p t ht'
      rw [hg0, List.getD_append _ _ _ _ (by simp [ht']), List.getD_replicate]; simp [ht']
    · intro p hp t ht'
      have hw0 : XGB.wB6 0 = 134217728 := rfl
      have hreg : regs = 256 := rfl
      have hp' : p < 33554432 := hp
      have hreg_x : regs ≤ XGB.wB6 0 + 43 * p + t := by rw [hreg, hw0]; omega
      have hlo_x : 33604032 ≤ XGB.wB6 0 + 43 * p + t := by rw [hw0]; omega
      have hhi_x : XGB.wB6 0 + 43 * p + t < 1900000000 := by rw [hw0]; omega
      unfold rdK
      rw [hFr1 _ hreg_x hlo_x hhi_x, hg0,
        List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
      exact m3 0 (by decide) p hp t ht'
  -- Run level 0 (`lvRunD_0B_stepH` -> `levelX_run`)
  let Zf : ℕ → E2 := fun l => if hl : l < 19 then a.Z ⟨l, hl⟩ else 0
  have hZ1' : ∀ l < 19, rdE2 s1.M (Lvm6.StepH.Fill.zAddr + 2 * l) = Zf l := fun l hl => by
    simp only [Zf, dite_eq_left hl]; exact hCells1.mask ⟨l, hl⟩
  have hLv0 := lvRunD_0B_stepH I s1 hInv1 hsz1 hRows0 hCells1.ch hGcols hCells1.zeta hZ1' hCells1.hi
    hPsiDeg hPsiPt (by rw [← haCs]; exact hPassCard) (by rw [← haCs]; exact hErr)
  let Ufull : Tup E2 0 := fun _ =>
    (∑ x : Fin 65536, Polynomial.C (⟨cRe x, cIm x⟩ : E2) * Lvm6.Subfield32.Deployed.novelF x.val) +
      Lvm6.Subfield32.Deployed.highF 16 6 a.hi0
  have hAout : Lvm6.Whir.aOut (fun s => (midB0L.par s).A) (1500066 - 6) 1 6 = 1500066 := by
    decide +kernel
  have h3r : ∀ s, 1 ≤ s → s < 1 + 6 → dB 0 + 3 ≤ (midB0L.par s).A := fun s h1 h2 =>
    Lvm6.X.h3_of_round (Lvm6.Subfield32.Deployed.ladB_ok.1.hpar s h1 h2).1 (by decide) (by decide +kernel)
  have hLvRun := Lvm6.Subfield32.XGB.levelX_run I 0 lvStepH0 s1 (fun _ => rfl) hLv0
    (by rwa [Lvm6.Subfield32.XB.midB0_word_take])
    Lvm6.Subfield32.Deployed.ladB_ok.1.hchain
    Lvm6.Subfield32.Deployed.ladB_ok.1.ha
    h3r (repT_Ufull cRe cIm a.hi0) hDeg
    (by rw [show midB0L.t₀ = 1 from rfl, hAout, Lvm6.Subfield32.XB.midB0_word_take, ← haCs]; exact hAgree)
    hWt
  have hsz2 : (semXIR I (Lvm6.Subfield32.Desc.levelX 0 lvStepH0) s1).M.size = s1.M.size := size_sem ..
  generalize semXIR I (Lvm6.Subfield32.Desc.levelX 0 lvStepH0) s1 = s2 at hLvRun hsz2 hpre
  obtain ⟨U, hUdeg, hUag, hUwt, hUrep, hUinv, hUout, -⟩ := hLvRun
  -- Final level-0 map (`finXB`)
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep I s2 U hUrep hUinv
    (hUout.trans (hOut1.trans m2)) (hsz2.symm ▸ hsz1)
  rw [Lvm6.BipBridge.SameNQ.pick6_IDB hsnq,
    Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hUdeg, by rwa [Lvm6.Subfield32.XB.midB0_word_take] at hUag, hUwt⟩,
    hpre]
  exact ⟨y1, y2, y3⟩

/-- Twin replay for `VSBStepH` (`StepHVerifier.VSBStepH_replays`). -/
theorem twin_stepH :
    Lvm6.Whir.PQ.Rep.TwinPQ Lvm6.Whir.PQ.VS.VSBStepH (Lvm6.KBB.Four.progW whirStepH V.base6.Ti) :=
  Lvm6.Whir.PQ.VS.VSBStepH_replays

/-- **`ReplayB`** for the Step H verifier and extractor. -/
theorem repB_stepH :
    Lvm6.Whir.PQ.Int.Top.ReplayB Lvm6.Whir.PQ.VS.VSBStepH (Lvm6.Whir.PQ.VS.decBPQ descStepH)
      (Lvm6.KBB.Four.RGBG GStepH) (Lvm6.KBB.Four.progW whirStepH V.base6.Ti) :=
  Lvm6.Whir.PQ.Rep.repB_of twin_stepH descendsStepH

/-- **The Step H two-shape submission**. -/
def submissionStepH : Submission :=
  Lvm6.Whir.PQ.VS.submissionPQ Lvm6.Whir.PQ.VS.VSBStepH (Lvm6.Whir.PQ.VS.decBPQ descStepH)

/-- **End-to-end `CertificateR`** for `submissionStepH`, parametric on the two adaptive seams. -/
theorem certifiedStepH_of
    (hDoom : Lvm6.Whir.PQ.SeamDoom whirStepH)
    (hGood : Lvm6.KBB.Four.SeamGoodMA whirStepH GStepH) :
    CertificateR XB.declared6B submissionStepH := by
  have hA : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpecFam (Lvm6.KBB.Four.progW whirStepH V.base6.Ti x) (fun h => h = [])
        (fun b h => b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.KBB.Four.RGBG GStepH h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := fun hB x =>
    (Lvm6.KBB.Four.adaptiveW whirStepH GStepH hDoom hGood V.base6.Ti
      (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono
      (fun _ h => h) (fun _ _ h => h) Params17BS.εIB_coe.ge
  exact Lvm6.Whir.PQ.Int.Top.certifiedPQG submissionStepH Lvm6.Whir.PQ.VS.VSBStepH
    (Lvm6.Whir.PQ.VS.decBPQ descStepH) (Lvm6.KBB.Four.RGBG GStepH)
    (Lvm6.KBB.Four.progW whirStepH V.base6.Ti)
    (Lvm6.Whir.PQ.VS.submissionPQ_eq _ _)
    (Lvm6.Whir.PQ.VS.computesPQ descOkGB_stepH _)
    (Lvm6.Whir.PQ.VS.sizePQ sizeIR_descStepH)
    Lvm6.Whir.PQ.VS.queries_VSBStepH
    Lvm6.Whir.PQ.VS.VSBStepH_off
    (fun hB x => LeanVM.Protocol.Compile.Spec.ofASpecFamNil (hA hB x))
    hA
    follows_progStepH
    mchgProgOK_stepH
    repB_stepH

/-- **End-to-end `CertificateR`** for `submissionStepH`. -/
theorem certifiedStepH : CertificateR XB.declared6B submissionStepH :=
  certifiedStepH_of seamDoom_stepH seamGoodMA_stepH

end Lvm6.StepH.Seam
end
