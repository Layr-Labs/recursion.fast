-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B with 9-round `(z, y)` row-local sumcheck (`080`) on all 3 layers and Layer-0 `firstWArr`
-- pure-`eq` 9-round Gruen (`115`/`118`).
import Lvm6KMultiShapeB

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-- Unpacked 9-round `(z, y)` multi-segment layer tail: reads `b_1..b_4` (`E(4)`), derives `b_0`
linearly (`b5Of`), verifies `chiSum5 wx b = lv.2`, draws `β` (`G(3)`), and emits the next `KClaim`
with `batchWF5 lv.1 beta`. -/
def layerTailB5 (wx : ℕ → E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 4 >>= fun b4 ↦
  let b := b5Of wx lv.2 b4
  VerifierProgram.require (chiSum5 wx b = lv.2) >>= fun _ ↦
  e2Sample gC4 >>= fun beta ↦
  pure ⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 lv.1 beta)⟩

/-- Layer `0` (`step = 0`): `h + 3` pack rounds + `9` Gruen `(z, y)` rounds at `rhoPowF ++ ry`
(`rnd 2 2`) + unified 5-column tail (`wx = eqAtF rx`). -/
def layer0Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h 0 claim) >>= fun vp ↦
  packRoundsN gC3 (rhoPowF ++ ry) (vp.1 * cPowInvF) >>= fun lv ↦
  layerTailB5 (eqAtF rx) vp.2 (lv.2, lv.1)

/-- Layers `1` and `2` (`step = 1, 2`): `h + 3` pack rounds + `9` plain `(z, y)` rounds (`rnd 3 2`)
+ unified 5-column tail (`wx = WtF5 claim.weights · lv.1`). -/
def layer6Multi (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailB5 (fun x ↦ WtF5 claim.weights x lv.1) vp.2 lv

/-- All 3 unpacked multi-segment layers (`step = 0` Gruen, `steps = 1, 2` plain 9-round `(z, y)`). -/
def layers6Multi (h : ℕ) (rx ry : List E2) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer6Multi h 1 c1 >>= fun c2 ↦
  layer6Multi h 2 c2

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- Unified 5-column tail spec at `E2` (`gC4 = 3`, degree-4 `β` batching). -/
noncomputable def tailSpecMulti5 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (wx : ℕ → E2) (point : List E2) (hpoint : point.length = h + 3)
    (res2 : List E2 × E2) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerTailB5 wx point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 3).bind' fun b4 ↦
    let b := b5Of wx res2.2 b4
    (Spec.require (Pre := fun hh ↦ b4.length = 3 + 1 ∧ Doomed C (fun q ↦
        res2.2 = ∑ x ∈ range 5, wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x ∧ R q) hh)
      (Post := fun _ hh ↦ Doomed C (fun q ↦
        (∀ k < 5, b.getD k 0 = TkB5 (Tq q) h point k res2.1) ∧ R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦ ⟨by
        rw [← hc, chiSum5]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Finset.mem_range.1 hx
        have h0 := ht x hx'
        have h1 := ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
        have h2 := ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
        dsimp only [b] at h0 h1 h2
        simp only [chi5, h0, h1, h2], hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x res2.1) beta ∧ R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR : R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_, hR⟩)
            have hk' := hall k hk
            simpa [List.getD_eq_getElem?_getD, hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun beta ↦
        (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh)
          (⟨poly5Val b beta, [], point, linearTransposeF (batchWF5 res2.1 beta)⟩ : KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point res2.1 beta).symm, hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layer `0` (`step = 0`) spec using 9-round `(z, y)` Gruen `packRoundsN` at `rhoPowF ++ ry`. -/
noncomputable def layerSpecMulti0 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim) (hw : claim.weights = firstWeightsXYF rx ry)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h claim hshape.1 hv, hR⟩)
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
      (tailSpecMulti5 hst hcard R Tq h (eqAtF rx) res.2 hres (res2.2, res2.1) hβ).mono
        (fun _ (hd : res2.2.length = (rhoPowF (F := E2) ++ ry).length ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv, List.nil_append, FXB0_full _ _ _ _ _ _ hry hres2, phiB0], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length, hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- Layers `1` and `2` spec using 9-round `(z, y)` plain sumcheck (`080`). -/
noncomputable def layerSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer6Multi h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 T :=
  ((packGNSpec (T := 0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
    (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) step h claim hshape.1 hv, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((sumcheckGSpec (T := 0) hst hcard R
      (FXB5_plainFamily h claim.weights Tq res.2) (count := 4) (by norm_num)
      (by norm_num) (g := gC3) (by norm_num) errG_c3 9 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hR⟩ ↦ ⟨by
          rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres], hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 9 then
      (tailSpecMulti5 hst hcard R Tq h (fun x ↦ WtF5 claim.weights x res2.1) res.2 hres res2 hβ).mono
        (fun _ (hd : res2.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXB5_full _ _ _ _ _ hres2, phiB5], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- All 3 unpacked multi-segment layers (`step = 0` Gruen + `steps = 1, 2` 9-round `(z, y)`). -/
noncomputable def layersSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (rx ry : List E2) (hry : ry.length = 3)
    (hβ : errG gC4 4 + T ≤ εS) (claim : KClaim E2) (hs : ClaimShapeB h claim)
    (hw : claim.weights = firstWeightsXYF rx ry) :
    Spec (layers6Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c ∧ R q) hh) εS 0 T :=
  ((layerSpecMulti0 (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 1) h rx ry hry claim hs hw
    errG_c4).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layerSpecMulti (T := 0) hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h c1 hc1
      errG_c4).mono (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c2 ↦
    if hc2 : ClaimShapeB h c2 then
      (layerSpecMulti (T := T) hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h c2 hc2
        (by rw [Nat.cast_one, one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c2).2 hc, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc2 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.KBB
