-- Unpacked multi-segment (D = 4, S = 6, packBits = 0) Keccak GKR layer program with Layer-0 pure-`eq`
-- 9-round `(z, y)` Gruen (`115`/`118`) and Layers 1–3 `080` 9-round `(z, y)` (`E(4)`, linear `b_0`,
-- degree-4 `β` batching at `gC4B = 3`) and doom-calculus spec for Shape B.
import Lvm6KMultiShapeB

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Polynomial Finset
open scoped ENNReal

/-- `errG gC4B 4 ≤ εS` (`4 / 2^131 = 16 / 2^133 ≤ 25 / 2^133 = epsS`). -/
theorem errG_c4B : ((1 : ℕ) : ℝ≥0∞) * errG gC4B 4 + 0 ≤ εS :=
  errG_le_εS (by unfold grpEps epsS gC4B; norm_num)

theorem errG_c4B' : errG gC4B 4 + 0 ≤ εS := by
  simpa using errG_c4B

/-- Degree-4 `β`-batching escape for 5 column evaluations `b_0..b_4` (`horner5`). -/
theorem quartic_escapeG {g : ℕ} (hg : g ≤ 64) {t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 : E2}
    (h : ¬ (t0 = a0 ∧ t1 = a1 ∧ t2 = a2 ∧ t3 = a3 ∧ t4 = a4)) :
    avgE (fun c ↦ indE (powOK g c ∧
      t0 + e2OfE c * (t1 + e2OfE c * (t2 + e2OfE c * (t3 + e2OfE c * t4))) =
      a0 + e2OfE c * (a1 + e2OfE c * (a2 + e2OfE c * (a3 + e2OfE c * a4))))) ≤ errG g 4 := by
  let p : E2[X] := C t0 + C t1 * X + C t2 * X ^ 2 + C t3 * X ^ 3 + C t4 * X ^ 4
  let q : E2[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4
  have hdeg : ∀ x0 x1 x2 x3 x4 : E2,
      (C x0 + C x1 * X + C x2 * X ^ 2 + C x3 * X ^ 3 + C x4 * X ^ 4 : E2[X]).natDegree ≤ 4 := by
    intro x0 x1 x2 x3 x4
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
        ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hne : p ≠ q := by
    intro he
    refine h ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa [p, q] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 1) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 2) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 3) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 4) he; simpa [p, q, coeff_X] using this
  refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
    (sampleG_escape hg hne (hdeg _ _ _ _ _) (hdeg _ _ _ _ _))
  simp only [p, q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hb.2

/-- `080` `b_0` derivation from the 4 sent column values `b4 = [b_1, b_2, b_3, b_4]` and final check `fin`:
`coeff_0 = W_0 + W_3·(1 + b_4) + W_4·b_1`, `const_0` = the `b_0`-free part of `chiCheck9`,
`b_0 = (fin + const_0) · coeff_0⁻¹` (characteristic 2). The `chiCheck9` guard stays (covers `coeff_0 = 0`). -/
def t5B {F : Type} [Field F] (W : ℕ → F) (fin : F) (b4 : List F) : List F :=
  let b1 := b4.getD 0 0
  let b2 := b4.getD 1 0
  let b3 := b4.getD 2 0
  let b4v := b4.getD 3 0
  let coeff0 := W 0 + W 3 * (1 + b4v) + W 4 * b1
  let const0 := W 0 * ((1 + b1) * b2) + W 1 * (b1 + (1 + b2) * b3) +
    W 2 * (b2 + (1 + b3) * b4v) + W 3 * b3 + W 4 * (b4v + b1)
  [(fin + const0) * coeff0⁻¹, b1, b2, b3, b4v]

/-- Generalized unpacked 9-round `(z, y)` layer tail for arbitrary column weights `W : ℕ → E2`:
read `E(4)` (`b_1..b_4`), derive `b_0`, check `chiCheck9 W t = lv.2`, draw `β` at `gC4B = 3`,
produce next claim via `batchWF9`. -/
def layerTailBW (W : ℕ → E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 4 >>= fun b4 ↦
  let t := t5B W lv.2 b4
  VerifierProgram.require (chiCheck9 W t = lv.2) >>= fun _ ↦
  e2Sample gC4B >>= fun beta ↦
  pure ⟨horner5 beta t, [], point, linearTransposeF (batchWF9 lv.1 beta)⟩

/-- Layer `0` (`step = 0`): `h + 3` pack rounds + `9` Gruen `(z, y)` rounds at `rhoPowF ++ ry`
(`rnd 2 2`) + unified 5-column tail (`W = eqAtF rx`). -/
def layer0Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h 0 claim) >>= fun vp ↦
  packRoundsN gC3 (rhoPowF ++ ry) (vp.1 * cPowInvF) >>= fun lv ↦
  layerTailBW (eqAtF rx) vp.2 (lv.2, lv.1)

/-- Layers `1..3` (`step = 1, 2, 3`): `h + 3` pack rounds + `9` plain `(z, y)` rounds (`rnd 3 2`)
+ unified 5-column tail (`W = Wt9F claim.weights · lv.1`). -/
def layer6Multi (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailBW (fun x ↦ Wt9F claim.weights x lv.1) vp.2 lv

/-- All 4 unpacked multi-segment layers (`step = 0` Gruen + `steps = 1, 2, 3` `080` 9-round `(z, y)`). -/
def layers6Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer6Multi h 1 c1 >>= fun c2 ↦
  layer6Multi h 2 c2 >>= fun c3 ↦
  layer6Multi h 3 c3

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Unified 5-column tail spec at `E2` (`point.length = h + 3`, `res2.1.length = 9`). -/
noncomputable def tailSpecMultiW (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (W : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (res2 : List E2 × E2) (hres2 : res2.1.length = 9) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4B 4 + T ≤ εS) :
    Spec (layerTailBW W point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x ∈ range 5, W x *
        (TkB9 (Tq q) h point x res2.1 +
          (1 + TkB9 (Tq q) h point ((x + 1) % 5) res2.1) * TkB9 (Tq q) h point ((x + 2) % 5) res2.1) ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun b4 ↦
    let t := t5B W res2.2 b4
    (Spec.require (Pre := fun hh ↦ b4.length = 3 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        ∑ x ∈ range 5, W x *
          (TkB9 (Tq q) h point x res2.1 +
            (1 + TkB9 (Tq q) h point ((x + 1) % 5) res2.1) * TkB9 (Tq q) h point ((x + 2) % 5) res2.1) ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkB9 (Tq q) h point 0 res2.1 ∧
        t.getD 1 0 = TkB9 (Tq q) h point 1 res2.1 ∧ t.getD 2 0 = TkB9 (Tq q) h point 2 res2.1 ∧
        t.getD 3 0 = TkB9 (Tq q) h point 3 res2.1 ∧ t.getD 4 0 = TkB9 (Tq q) h point 4 res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkBN9W (Tq q) h W point res2.1 res2.2 t (fun x hx ↦ by
          match x with
          | 0 => exact ht.1
          | 1 => exact ht.2.1
          | 2 => exact ht.2.2.1
          | 3 => exact ht.2.2.2.1
          | 4 => exact ht.2.2.2.2
          | n + 5 => omega) hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ horner5 b t =
          TkB9 (Tq q) h point 0 res2.1 + b * (TkB9 (Tq q) h point 1 res2.1 +
            b * (TkB9 (Tq q) h point 2 res2.1 + b * (TkB9 (Tq q) h point 3 res2.1 +
              b * TkB9 (Tq q) h point 4 res2.1))) ∧ R q) (errG gC4B 4)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quartic_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
          (⟨horner5 b t, [], point, linearTransposeF (batchWF9 res2.1 b)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqB9 (Tq q) h point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layer `0` (`step = 0`) spec using 9-round `(z, y)` Gruen `packRoundsN` at `rhoPowF ++ ry`. -/
noncomputable def layerSpecMulti0 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (hh : 3 ≤ h) (rx ry : List E2) (hry : ry.length = 3) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim) (hw : claim.weights = firstWeightsXYF rx ry)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4B 4 + T ≤ εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h hh claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FXB0_eqFamily h Tq rx res.2 ry hry) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (res.1 * cPowInvF) rfl).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          have h1 : res.1 = gtB (Tq q) h (firstWeightsXYF rx ry) res.2 := by
            have h0 := congrArg (· * cPowF) hv
            rw [mul_assoc, mul_comm cPowInvF cPowF, cPowF_mul_inv, mul_one] at h0
            rw [h0, mul_comm _ cPowF, FXB0_nil]
          rw [List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres, hw]
          exact h1, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.2.length = 9 then
      (tailSpecMultiW hst hcard R Tq h (eqAtF rx) res.2 hres (res2.2, res2.1) hres2 hβ).mono
        (fun _ (hd : res2.2.length = (rhoPowF (F := E2) ++ ry).length ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv, List.nil_append, FXB0_full _ _ _ _ _ _ hry hres2, phiB0], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length, hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layers `1..3` spec using 9-round `(z, y)` plain sumcheck (`080`). -/
noncomputable def layerSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (hh : 3 ≤ h) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4B 4 + T ≤ εS) :
    Spec (layer6Multi h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) step h hh claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXB9_plainFamily h claim.weights Tq res.2 1) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 9 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXB9_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres, one_mul], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 9 then
      (tailSpecMultiW hst hcard R Tq h (fun x ↦ Wt9F claim.weights x res2.1) res.2 hres res2 hres2 hβ).mono
        (fun _ (hd : res2.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXB9_full _ _ _ _ _ _ hres2, one_mul, phiB9], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- All 4 unpacked multi-segment layers (`step = 0` Gruen + `steps = 1, 2, 3` `080` 9-round `(z, y)`). -/
noncomputable def layersSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (hh : 3 ≤ h) (rx ry : List E2) (hry : ry.length = 3)
    (hβ : errG gC4B 4 + T ≤ εS) (claim : KClaim E2) (hs : ClaimShapeB h claim)
    (hw : claim.weights = firstWeightsXYF rx ry) :
    Spec (layers6Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 4) h c ∧ R q) hh) εS 0 T :=
  ((layerSpecMulti0 (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 1) h hh rx ry hry claim hs hw
    errG_c4B).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layerSpecMulti (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h hh c1 hc1
      errG_c4B).mono (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c2 ↦
    if hc2 : ClaimShapeB h c2 then
      ((layerSpecMulti (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h hh c2 hc2
        errG_c4B).mono (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c2).2 hc, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c3 ↦
      if hc3 : ClaimShapeB h c3 then
        (layerSpecMulti (T := T) hst hcard R (fun q ↦ statesOfB (Iq q) 4) 3 h hh c3 hc3
          (by rw [Nat.cast_one, one_mul]; exact hβ)).mono
          (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
            ⟨(claimTrueB_round (Iq q) (by omega) h c3).2 hc, hR⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h' ↦ hc3 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc2 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## `MITM-TOP` 2-round meet-in-the-middle top layer (`mitmTopLayer` + `layersMitmMulti`) -/

/-- Dual degree-4 `β`-batching escape: ONE `β` (`gC4B = 3`) batches BOTH `A_0..A_4` and `B_0..B_4`. -/
theorem dual_quartic_escapeG {g : ℕ} (hg : g ≤ 64)
    {t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 u0 u1 u2 u3 u4 b0 b1 b2 b3 b4 : E2}
    (h : ¬ ((t0 = a0 ∧ t1 = a1 ∧ t2 = a2 ∧ t3 = a3 ∧ t4 = a4) ∧
            (u0 = b0 ∧ u1 = b1 ∧ u2 = b2 ∧ u3 = b3 ∧ u4 = b4))) :
    avgE (fun c ↦ indE (powOK g c ∧
      (t0 + e2OfE c * (t1 + e2OfE c * (t2 + e2OfE c * (t3 + e2OfE c * t4))) =
       a0 + e2OfE c * (a1 + e2OfE c * (a2 + e2OfE c * (a3 + e2OfE c * a4))) ∧
       u0 + e2OfE c * (u1 + e2OfE c * (u2 + e2OfE c * (u3 + e2OfE c * u4))) =
       b0 + e2OfE c * (b1 + e2OfE c * (b2 + e2OfE c * (b3 + e2OfE c * b4)))))) ≤ errG g 4 := by
  by_cases ha : t0 = a0 ∧ t1 = a1 ∧ t2 = a2 ∧ t3 = a3 ∧ t4 = a4
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2⟩).trans
      (quartic_escapeG hg fun hb ↦ h ⟨ha, hb⟩)
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.1⟩).trans
      (quartic_escapeG hg ha)

/-- Construct the `(c2, spTop)` claim pair from `MITM-TOP` tail evaluations `(tA, tB)` and challenge `beta`. -/
def mitmMkPair (h : ℕ) (point lv1 : List E2) (beta : E2) (tA tB : List E2) : KClaim E2 × KClaim E2 :=
  let wTop := batchWF9 lv1 beta
  (⟨horner5 beta tA, [], point, linearTransposeF wTop⟩,
   ⟨horner5 beta tB + iotaSB h 0 ⟨0, [], point, wTop⟩, [], point, wTop⟩)

/-- Continuation of `mitmTailB` with `tA`, `tB`, `bwdVal` abstracted as parameters (prevents `let` zeta-blowup). -/
def mitmTailCont (h : ℕ) (Wfwd : ℕ → E2) (point : List E2) (lv : List E2 × E2)
    (tA tB : List E2) (bwdVal : E2) : VerifierProgram (KClaim E2 × KClaim E2) :=
  VerifierProgram.require (chiCheck9 Wfwd tA + bwdVal = lv.2) >>= fun _ ↦
  e2Sample gC4B >>= fun beta ↦
  pure (mitmMkPair h point lv.1 beta tA tB)

/-- `MITM-TOP` 9-scalar tail: read `E(9) = [A_1..A_4, B_0..B_4]`, recover `A_0` linearly via `t5B`,
check `chiCheck9 Wfwd A + chiInvCheck9 Wbwd B = fin`, draw ONE `β` (`gC4B = 3`),
return `(c2, spTop)` (`c2` enters `layer6Multi h 2`, `spTop` is raw top-state claim with `RC_0` removed). -/
def mitmTailB (h : ℕ) (Wfwd Wbwd : ℕ → E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2 × KClaim E2) :=
  e2Reads 9 >>= fun ab9 ↦
  let tB := ab9.drop 4
  let bwdVal := chiInvCheck9 Wbwd tB
  mitmTailCont h Wfwd point lv (t5B Wfwd (lv.2 + bwdVal) (ab9.take 4)) tB bwdVal

/-- `MITM-TOP` top 2-round layer: `h + 3` deg-3 equality rounds (`rnd 3 2`) + `9` deg-4 plain `(z, y)`
rounds (`rnd 4 3`) + `mitmTailB` (`E(9), G(3)`). -/
def mitmTopLayer (h : ℕ) (rxm rzy rc : List E2) : VerifierProgram (KClaim E2 × KClaim E2) :=
  let wFwd := linearTransposeF (mitmOutWt rzy rc)
  let init := iotaSB h 1 ⟨0, [], rxm, wFwd⟩
  sumcheckE2 gC3 init 4 (rxm.map some) >>= fun vp ↦
  sumcheckE2 gC4B vp.2 5 (List.replicate 9 none) >>= fun lv ↦
  mitmTailB h (fun x ↦ Wt9F wFwd x lv.1) (fun x ↦ eqPtPoly rzy lv.1 * eqAtF rc x) vp.1 lv

/-- All 3 layers of `MITM-TOP` (`mitmTopLayer` + `layer6Multi h 2` + `layer6Multi h 3`),
returning `(spBot, spTop)`. -/
def layersMitmMulti (h : ℕ) (rxm rzy rc : List E2) : VerifierProgram (KClaim E2 × KClaim E2) :=
  mitmTopLayer h rxm rzy rc >>= fun p ↦
  layer6Multi h 2 p.1 >>= fun c3 ↦
  layer6Multi h 3 c3 >>= fun spBot ↦
  pure (spBot, p.2)

private theorem mitmRetMono {β : Type} {C : List Ev → Set β} {R : β → Prop}
    {Tq Sq : β → States} {h : ℕ} (hh : 3 ≤ h) {point lv1 : List E2}
    (hpoint : point.length = h + 3) (hlv : lv1.length = 9) (b : E2) (tA tB : List E2)
    (wTop : List E2) (hw : wTop = batchWF9 lv1 b) {hist : List Ev}
    (hd : Doomed C (fun q ↦ (horner5 b tA =
      TkB9 (Tq q) h point 0 lv1 + b * (TkB9 (Tq q) h point 1 lv1 +
        b * (TkB9 (Tq q) h point 2 lv1 + b * (TkB9 (Tq q) h point 3 lv1 +
          b * TkB9 (Tq q) h point 4 lv1))) ∧
      horner5 b tB =
      RkB9 (topXorRc (Sq q)) h point 0 lv1 + b * (RkB9 (topXorRc (Sq q)) h point 1 lv1 +
        b * (RkB9 (topXorRc (Sq q)) h point 2 lv1 + b * (RkB9 (topXorRc (Sq q)) h point 3 lv1 +
          b * RkB9 (topXorRc (Sq q)) h point 4 lv1)))) ∧ R q) hist) :
    let c2 : KClaim E2 := ⟨horner5 b tA, [], point, linearTransposeF wTop⟩
    let spTop : KClaim E2 := ⟨horner5 b tB + iotaSB h 0 ⟨0, [], point, wTop⟩, [], point, wTop⟩
    ClaimShapeB h c2 ∧ ClaimShapeB h spTop ∧
      Doomed C (fun q ↦ ClaimTrueB (Tq q) h c2 ∧ ClaimTrueB (Sq q) h spTop ∧ R q) hist := by
  dsimp only
  refine ⟨⟨hpoint, linearTransposeF_length wTop⟩, ⟨hpoint, ?_⟩,
    Doomed.mono hd fun q ⟨hA, hB, hR⟩ ↦ ?_⟩
  · dsimp only
    rw [hw]
    exact batchWF9_length lv1 b
  refine ⟨⟨?_, ?_⟩, hR⟩
  · have h1 : horner5 b tA = claimSumB (Tq q) h point (linearTransposeF wTop) := hA
    rw [hw] at h1
    exact h1.trans (batch_eqB9 (Tq q) h point lv1 hlv b).symm
  · have h1 : horner5 b tB + iotaSB h 0 ⟨0, [], point, wTop⟩ = claimSumB (Sq q) h point wTop := hB
    have h2 := claimSumB_topXorRc (Sq q) h hh point wTop hpoint
    rw [iota_eqSB h 0 ⟨0, [], point, wTop⟩ hpoint] at h1
    have hadd := congrArg (· + (1 + eqAtF ((point.take h).drop (h - 3)) 7) *
      ∑ m ∈ range 6, eqAtF (point.drop h) m * iotaWF (layerRCB 0 m) wTop) h1
    dsimp only at hadd
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
    have hB' : horner5 b tB = claimSumB (topXorRc (Sq q)) h point (batchWF9 lv1 b) :=
      hw ▸ hadd.trans h2.symm
    exact hB'.trans (batch_eqB9_raw (topXorRc (Sq q)) h point lv1 hlv b).symm

private theorem mitmRetMonoPair {β : Type} {C : List Ev → Set β} {R : β → Prop}
    {Tq Sq : β → States} {h : ℕ} (hh : 3 ≤ h) {point lv1 : List E2}
    (hpoint : point.length = h + 3) (hlv : lv1.length = 9) (b : E2) (tA tB : List E2)
    {hist : List Ev}
    (hd : Doomed C (fun q ↦ (horner5 b tA =
      TkB9 (Tq q) h point 0 lv1 + b * (TkB9 (Tq q) h point 1 lv1 +
        b * (TkB9 (Tq q) h point 2 lv1 + b * (TkB9 (Tq q) h point 3 lv1 +
          b * TkB9 (Tq q) h point 4 lv1))) ∧
      horner5 b tB =
      RkB9 (topXorRc (Sq q)) h point 0 lv1 + b * (RkB9 (topXorRc (Sq q)) h point 1 lv1 +
        b * (RkB9 (topXorRc (Sq q)) h point 2 lv1 + b * (RkB9 (topXorRc (Sq q)) h point 3 lv1 +
          b * RkB9 (topXorRc (Sq q)) h point 4 lv1)))) ∧ R q) hist) :
    ClaimShapeB h (mitmMkPair h point lv1 b tA tB).1 ∧
      ClaimShapeB h (mitmMkPair h point lv1 b tA tB).2 ∧
      Doomed C (fun q ↦ ClaimTrueB (Tq q) h (mitmMkPair h point lv1 b tA tB).1 ∧
        ClaimTrueB (Sq q) h (mitmMkPair h point lv1 b tA tB).2 ∧ R q) hist :=
  mitmRetMono hh hpoint hlv b tA tB (batchWF9 lv1 b) rfl hd

/-- Spec for `mitmTailCont` with `tA`, `tB`, `bwdVal` abstracted as parameters. -/
noncomputable def mitmTailContSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq Sq : β → States) (h : ℕ) (hh : 3 ≤ h) (wFwd rzy rc point : List E2)
    (hpoint : point.length = h + 3) (lv : List E2 × E2) (hlv : lv.1.length = 9)
    (Wfwd : ℕ → E2) (hWfwd : Wfwd = fun x ↦ Wt9F wFwd x lv.1)
    (tA tB : List E2) (bwdVal : E2) (hbwd : bwdVal = chiInvCheck9 (fun x ↦ eqPtPoly rzy lv.1 * eqAtF rc x) tB) :
    Spec (mitmTailCont h Wfwd point lv tA tB bwdVal)
      (Doomed C (fun q ↦ lv.2 = phiMitm (Tq q) (topXorRc (Sq q)) h wFwd rzy rc point lv.1 ∧ R q))
      (fun p hist ↦ ClaimShapeB h p.1 ∧ ClaimShapeB h p.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h p.1 ∧ ClaimTrueB (Sq q) h p.2 ∧ R q) hist) εS 0 0 :=
  (Spec.require (c := chiCheck9 Wfwd tA + bwdVal = lv.2)
    (Pre := Doomed C (fun q ↦ lv.2 = phiMitm (Tq q) (topXorRc (Sq q)) h wFwd rzy rc point lv.1 ∧ R q))
    (Post := fun _ hist ↦ Doomed C (fun q ↦
      ((tA.getD 0 0 = TkB9 (Tq q) h point 0 lv.1 ∧ tA.getD 1 0 = TkB9 (Tq q) h point 1 lv.1 ∧
        tA.getD 2 0 = TkB9 (Tq q) h point 2 lv.1 ∧ tA.getD 3 0 = TkB9 (Tq q) h point 3 lv.1 ∧
        tA.getD 4 0 = TkB9 (Tq q) h point 4 lv.1) ∧
       (tB.getD 0 0 = RkB9 (topXorRc (Sq q)) h point 0 lv.1 ∧
        tB.getD 1 0 = RkB9 (topXorRc (Sq q)) h point 1 lv.1 ∧
        tB.getD 2 0 = RkB9 (topXorRc (Sq q)) h point 2 lv.1 ∧
        tB.getD 3 0 = RkB9 (topXorRc (Sq q)) h point 3 lv.1 ∧
        tB.getD 4 0 = RkB9 (topXorRc (Sq q)) h point 4 lv.1)) ∧ R q) hist)
    fun _ hpre hc ↦ Doomed.mono hpre fun q ⟨⟨hA, hB⟩, hR⟩ ↦
      ⟨final_checkMitm (Tq q) (topXorRc (Sq q)) h wFwd rzy rc point lv.1 lv.2 tA tB
        (fun x hx ↦ by
          match x with
          | 0 => exact hA.1 | 1 => exact hA.2.1 | 2 => exact hA.2.2.1
          | 3 => exact hA.2.2.2.1 | 4 => exact hA.2.2.2.2 | n + 5 => omega)
        (fun x hx ↦ by
          match x with
          | 0 => exact hB.1 | 1 => exact hB.2.1 | 2 => exact hB.2.2.1
          | 3 => exact hB.2.2.2.1 | 4 => exact hB.2.2.2.2 | n + 5 => omega)
        (by rwa [← hWfwd, ← hbwd]), hR⟩).bind' fun _ ↦
    (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard (g := gC4B) _
      (fun b q ↦ (horner5 b tA =
          TkB9 (Tq q) h point 0 lv.1 + b * (TkB9 (Tq q) h point 1 lv.1 +
            b * (TkB9 (Tq q) h point 2 lv.1 + b * (TkB9 (Tq q) h point 3 lv.1 +
              b * TkB9 (Tq q) h point 4 lv.1))) ∧
        horner5 b tB =
          RkB9 (topXorRc (Sq q)) h point 0 lv.1 + b * (RkB9 (topXorRc (Sq q)) h point 1 lv.1 +
            b * (RkB9 (topXorRc (Sq q)) h point 2 lv.1 + b * (RkB9 (topXorRc (Sq q)) h point 3 lv.1 +
              b * RkB9 (topXorRc (Sq q)) h point 4 lv.1)))) ∧ R q) (errG gC4B 4)
      (fun q hq ↦ by
        classical
        by_cases hR : R q
        · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
            (dual_quartic_escapeG (by norm_num) fun heq ↦ hq ⟨heq, hR⟩)
        · exact (avgE_mono fun b ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c4B).bind' fun b ↦
      (Spec.ret (Post := fun p hist ↦ ClaimShapeB h p.1 ∧ ClaimShapeB h p.2 ∧
          Doomed C (fun q ↦ ClaimTrueB (Tq q) h p.1 ∧ ClaimTrueB (Sq q) h p.2 ∧ R q) hist)
        (mitmMkPair h point lv.1 b tA tB)).mono
        (fun _ hd ↦ mitmRetMonoPair hh hpoint hlv b tA tB hd)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-- `MITM-TOP` tail spec: from doom of `lv.2 = phiMitm Tq (topXorRc Sq) ...` to doom of
`ClaimTrueB Tq c2 ∧ ClaimTrueB Sq spTop`. -/
noncomputable def mitmTailSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq Sq : β → States) (h : ℕ) (hh : 3 ≤ h) (wFwd rzy rc point : List E2)
    (hpoint : point.length = h + 3) (lv : List E2 × E2) (hlv : lv.1.length = 9)
    (Wfwd Wbwd : ℕ → E2) (hWfwd : Wfwd = fun x ↦ Wt9F wFwd x lv.1)
    (hWbwd : Wbwd = fun x ↦ eqPtPoly rzy lv.1 * eqAtF rc x) :
    Spec (mitmTailB h Wfwd Wbwd point lv)
      (Doomed C (fun q ↦ lv.2 = phiMitm (Tq q) (topXorRc (Sq q)) h wFwd rzy rc point lv.1 ∧ R q))
      (fun p hist ↦ ClaimShapeB h p.1 ∧ ClaimShapeB h p.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h p.1 ∧ ClaimTrueB (Sq q) h p.2 ∧ R q) hist) εS 0 0 :=
  (e2ReadsSpec (T := 0) hst _ zero_le 8).bind' fun ab9 ↦
    let tB := ab9.drop 4
    let bwdVal := chiInvCheck9 Wbwd tB
    (mitmTailContSpec hst hcard R Tq Sq h hh wFwd rzy rc point hpoint lv hlv Wfwd hWfwd
      (t5B Wfwd (lv.2 + bwdVal) (ab9.take 4)) tB bwdVal (by dsimp only [bwdVal]; rw [hWbwd])).mono
      (fun _ hpre ↦ hpre.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

open Classical in
/-- `MITM-TOP` layer spec: from doom of `iotaSB h 1 ⟨0, [], rxm, wFwd⟩ = FPMitm Tq (topXorRc Sq) ... []`
to doom of `ClaimTrueB Tq c2 ∧ ClaimTrueB Sq spTop`. -/
noncomputable def mitmTopSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq Sq : β → States) (h : ℕ) (hh : 3 ≤ h) (rxm rzy rc : List E2)
    (hrxm : rxm.length = h + 3) (hrzy : rzy.length = 9) :
    Spec (mitmTopLayer h rxm rzy rc)
      (Doomed C (fun q ↦
        iotaSB h 1 ⟨0, [], rxm, linearTransposeF (mitmOutWt rzy rc)⟩ =
          FPMitm (Tq q) (topXorRc (Sq q)) h (linearTransposeF (mitmOutWt rzy rc)) rzy rc rxm [] ∧ R q))
      (fun p hist ↦ ClaimShapeB h p.1 ∧ ClaimShapeB h p.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h p.1 ∧ ClaimTrueB (Sq q) h p.2 ∧ R q) hist) εS 0 0 :=
  let wFwd := linearTransposeF (mitmOutWt rzy rc)
  (Lvm.E2T.eqSumcheckGSpec (T := 0) hst hcard R
    (FPMitm_eqFamily Tq (fun q ↦ topXorRc (Sq q)) h wFwd rzy rc rxm hrxm)
    (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3
    rxm [] (iotaSB h 1 ⟨0, [], rxm, wFwd⟩) rfl).bind' fun vp ↦
  if hvp : vp.1.length = h + 3 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXMitm_plainFamily Tq (fun q ↦ topXorRc (Sq q)) h wFwd rzy rc vp.1)
      (count := 5) (by norm_num) (by norm_num) (g := gC4B) (by norm_num) errG_c4B
      9 [] vp.2 (by simp)).mono
      (fun _ (hd : vp.1.length = rxm.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
        ⟨by rw [hv, List.nil_append, FPMitm_full _ _ _ _ _ _ _ _ hrxm hvp,
          FXMitm_nil _ _ _ _ _ _ _ hrzy], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lv ↦
    if hlv : lv.1.length = 9 then
      (mitmTailSpec hst hcard R Tq Sq h hh wFwd rzy rc vp.1 hvp lv hlv _ _ rfl rfl).mono
        (fun _ (hd : lv.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXMitm_full _ _ _ _ _ _ _ _ hlv], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hlv hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hvp (hh.1.trans hrxm)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- All 3 layers of `MITM-TOP` (`mitmTopLayer` + `layer6Multi h 2` + `layer6Multi h 3`). -/
noncomputable def layersMitmSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (Sq : β → States) (h : ℕ) (hh : 3 ≤ h) (rxm rzy rc : List E2)
    (hrxm : rxm.length = h + 3) (hrzy : rzy.length = 9) :
    Spec (layersMitmMulti h rxm rzy rc)
      (Doomed C (fun q ↦
        iotaSB h 1 ⟨0, [], rxm, linearTransposeF (mitmOutWt rzy rc)⟩ =
          FPMitm (statesOfB (Iq q) 2) (topXorRc (Sq q)) h (linearTransposeF (mitmOutWt rzy rc)) rzy rc rxm [] ∧
          R q))
      (fun p hist ↦ ClaimShapeB h p.1 ∧ ClaimShapeB h p.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 4) h p.1 ∧ ClaimTrueB (Sq q) h p.2 ∧ R q) hist) εS 0 0 :=
  (mitmTopSpec hst hcard R (fun q ↦ statesOfB (Iq q) 2) Sq h hh rxm rzy rc hrxm hrzy).bind' fun p ↦
  if hp1 : ClaimShapeB h p.1 then
  if hp2 : ClaimShapeB h p.2 then
    ((layerSpecMulti (T := 0) hst hcard (fun q ↦ ClaimTrueB (Sq q) h p.2 ∧ R q)
        (fun q ↦ statesOfB (Iq q) 3) 2 h hh p.1 hp1 errG_c4B).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hc, hs, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h p.1).2 hc, hs, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c3 ↦
    if hc3 : ClaimShapeB h c3 then
      ((layerSpecMulti (T := 0) hst hcard (fun q ↦ ClaimTrueB (Sq q) h p.2 ∧ R q)
          (fun q ↦ statesOfB (Iq q) 4) 3 h hh c3 hc3 errG_c4B).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc, hs, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c3).2 hc, hs, hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun spBot ↦
      if hbot : ClaimShapeB h spBot then
        (Spec.ret (Post := fun r hist ↦ ClaimShapeB h r.1 ∧ ClaimShapeB h r.2 ∧
            Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 4) h r.1 ∧ ClaimTrueB (Sq q) h r.2 ∧ R q) hist)
          (spBot, p.2)).mono
          (fun _ hd ↦ ⟨hbot, hp2, hd.2⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hbot hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc3 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hp2 hd.2.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hp1 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

end Lvm6.KBB
