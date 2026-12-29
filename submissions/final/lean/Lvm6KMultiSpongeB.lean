import Lvm6KMultiShapeB
import Lvm6Ride
import Lvm6KHead
import Lvm6QKFollow

-- Lvm6KMultiLayerB.lean
section
set_option autoImplicit false
namespace Lvm6.KBB
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
def layerTailB5 (wx:ℕ→E2) (point:List E2) (lv:List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 4 >>= fun b4 ↦
  let b:=b5Of wx lv.2 b4
  VerifierProgram.require (chiSum5 wx b=lv.2) >>= fun _ ↦
  e2Sample gC4 >>= fun beta ↦
  pure ⟨poly5Val b beta,[],point,linearTransposeF (batchWF5 lv.1 beta)⟩
def layer0Multi (h:ℕ) (rx ry:List E2) (claim:KClaim E2):VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h 0 claim) >>= fun vp ↦
  packRoundsN gC3 (rhoPowF ++ ry) (vp.1 * cPowInvF) >>= fun lv ↦
  layerTailB5 (eqAtF rx) vp.2 (lv.2,lv.1)
def layer6Multi (h step:ℕ) (claim:KClaim E2):VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailB5 (fun x ↦ WtF5 claim.weights x lv.1) vp.2 lv
def layers6Multi (h:ℕ) (rx ry:List E2) (claim:KClaim E2):VerifierProgram (KClaim E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer6Multi h 1 c1 >>= fun c2 ↦
  layer6Multi h 2 c2
variable {β:Type} {C:List Ev→Set β} [Finite β] {T:ℝ≥0∞}
open Classical in
noncomputable def tailSpecMulti5 (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Tq:β→States) (h:ℕ) (wx:ℕ→E2) (point:List E2) (hpoint:point.length=h + 3)
    (res2:List E2 × E2) (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layerTailB5 wx point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x∧R q))
      (fun c hh ↦ ClaimShapeB h c∧Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh) εS 0 T :=
  (e2ReadsSpec (T:=0) hst _ zero_le 3).bind' fun b4 ↦
    let b:=b5Of wx res2.2 b4
    (Spec.require (Pre:=fun hh ↦ b4.length=3 + 1∧Doomed C (fun q ↦
        res2.2 = ∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x∧R q) hh)
      (Post:=fun _ hh ↦ Doomed C (fun q ↦
        (∀ k < 5,b.getD k 0=TkB5 (Tq q) h point k res2.1)∧R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht,hR⟩ ↦ ⟨by
        rw [← hc,chiSum5]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx':=Finset.mem_range.1 hx
        have h0:=ht x hx'
        have h1:=ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
        have h2:=ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
        dsimp only [b] at h0 h1 h2
        simp only [chi5,h0,h1,h2],hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax:=εS) (T:=T) hst hcard _
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x res2.1) beta∧R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR:R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1,hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_,hR⟩)
            have hk':=hall k hk
            simpa [List.getD_eq_getElem?_getD,hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q:=False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun beta ↦
        (Spec.ret (Post:=fun c hh ↦ ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh)
          (⟨poly5Val b beta,[],point,linearTransposeF (batchWF5 res2.1 beta)⟩:KClaim E2)).mono
          (fun _ hd ↦ ⟨⟨hpoint,linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue,hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point res2.1 beta).symm,hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layerSpecMulti0 (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Tq:β→States) (h:ℕ) (rx ry:List E2) (hry:ry.length=3) (claim:KClaim E2)
    (hshape:ClaimShapeB h claim) (hw:claim.weights=firstWeightsXYF rx ry)
    (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim∧R q))
      (fun c hh ↦ ClaimShapeB h c∧Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh) εS 0 T :=
  ((packGNSpec (T:=0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num:2≤3))
    (by norm_num) (g:=gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h claim hshape.1 hv,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres:res.2.length=h + 3 then
    ((packGNSpec (T:=0) hst hcard R
      (EqFamilyF.mono (FXB0_eqFamily h Tq rx res.2 ry hry) (by norm_num:2≤3))
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (res.1 * cPowInvF) rfl).mono
      (fun _ (hd:res.2.length=claim.point.length∧Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv,hR⟩ ↦ ⟨by
          have h1:res.1=gtB (Tq q) h (firstWeightsXYF rx ry) res.2:=by
            have h0:=congrArg (· * cPowF) hv
            rw [mul_assoc,mul_comm cPowInvF cPowF,cPowF_mul_inv,mul_one] at h0
            rw [h0,mul_comm _ cPowF,FXB0_nil]
          rw [List.nil_append,FPB_full _ _ _ _ _ hshape.1 hres,hw]
          exact h1,hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2:res2.2.length=9 then
      (tailSpecMulti5 hst hcard R Tq h (eqAtF rx) res.2 hres (res2.2,res2.1) hβ).mono
        (fun _ (hd:res2.2.length=(rhoPowF (F:=E2) ++ ry).length∧Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv,List.nil_append,FXB0_full _ _ _ _ _ _ hry hres2,phiB0],hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length,hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layerSpecMulti (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Tq:β→States) (step h:ℕ) (claim:KClaim E2) (hshape:ClaimShapeB h claim)
    (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layer6Multi h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim∧R q))
      (fun c hh ↦ ClaimShapeB h c∧Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh) εS 0 T :=
  ((packGNSpec (T:=0) hst hcard R
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num:2≤3))
    (by norm_num) (g:=gC3) (by norm_num) errG_c3 claim.point []
    (claim.value + iotaSB h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) step h claim hshape.1 hv,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres:res.2.length=h + 3 then
    ((sumcheckGSpec (T:=0) hst hcard R
      (FXB5_plainFamily h claim.weights Tq res.2) (count:=4) (by norm_num)
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 9 [] res.1 (by simp)).mono
      (fun _ (hd:res.2.length=claim.point.length∧Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv,hR⟩ ↦ ⟨by
          rw [hv,FXB5_nil,List.nil_append,FPB_full _ _ _ _ _ hshape.1 hres],hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2:res2.1.length=9 then
      (tailSpecMulti5 hst hcard R Tq h (fun x ↦ WtF5 claim.weights x res2.1) res.2 hres res2 hβ).mono
        (fun _ (hd:res2.1.length=9∧Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦
          ⟨by rw [hv,List.nil_append,FXB5_full _ _ _ _ _ hres2,phiB5],hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layersSpecMulti (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Iq:β→ℕ→ℕ→KeccakState) (h:ℕ) (rx ry:List E2) (hry:ry.length=3)
    (hβ:errG gC4 4 + T≤εS) (claim:KClaim E2) (hs:ClaimShapeB h claim)
    (hw:claim.weights=firstWeightsXYF rx ry) :
    Spec (layers6Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim∧R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h c∧R q) hh) εS 0 T :=
  ((layerSpecMulti0 (T:=0) hst hcard R (fun q ↦ statesOfB (Iq q) 1) h rx ry hry claim hs hw
    errG_c4).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc,hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1:ClaimShapeB h c1 then
    ((layerSpecMulti (T:=0) hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h c1 hc1
      errG_c4).mono (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc,hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc,hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c2 ↦
    if hc2:ClaimShapeB h c2 then
      (layerSpecMulti (T:=T) hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h c2 hc2
        (by rw [Nat.cast_one,one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc,hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h c2).2 hc,hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc2 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
open Lvm6.Ride
def layerTailR (wx:ℕ→E2) (point:List E2) (lv:List E2 × E2):VerifierProgram (KClaim E2 × E2) :=
  e2Reads 5 >>= fun b ↦ e2Sample gC4 >>= fun beta ↦
  pure (⟨poly5Val b beta,[],point,linearTransposeF (batchWF5 lv.1 beta)⟩,lv.2 + chiSum5 wx b)
def layer1R (h:ℕ) (claim:KClaim E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2) :=
  e2Samples gC1 5 >>= fun τ' ↦ e2Sample gC1 >>= fun μ ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 1 claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 5 none) >>= fun l5 ↦
  e2Reads 3 >>= fun abc ↦
  e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρw ↦
  sumcheckE2 gC3 (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) 4 (List.replicate 4 none) >>= fun l4 ↦
  layerTailR (fun x ↦ WtF5 claim.weights x (l5.1 ++ l4.1)) vp.2 (l5.1 ++ l4.1,l4.2) >>= fun t ↦
  pure (t.1,(vp.2 ++ l5.1,γ,l4.1),t.2,ρw)
def layer2R (h:ℕ) (claim:KClaim E2) (K1:E2):VerifierProgram (KClaim E2 × List E2 × E2 × E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h 2 claim + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 9 none) >>= fun lv ↦
  layerTailR (fun x ↦ WtF5 claim.weights x lv.1) vp.2 lv >>= fun t ↦ pure (t.1,lv.1,t.2,ρ2)
def layers6MultiR (h:ℕ) (rx ry:List E2) (claim:KClaim E2) :
    VerifierProgram (KClaim E2 × (List E2 × E2 × List E2) × E2 × E2) :=
  layer0Multi h rx ry claim >>= fun c1 ↦
  layer1R h c1 >>= fun r1 ↦
  layer2R h r1.1 r1.2.2.1 >>= fun r2 ↦
  pure (r2.1,(r1.2.1.1,r1.2.1.2.1,r1.2.1.2.2 ++ r2.2.1),r2.2.2.1,r2.2.2.2 * r1.2.2.2)
open Classical in
noncomputable def tailSpecMulti5P (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Tq:β→States) (h:ℕ) (wx:ℕ→E2) (point:List E2) (hpoint:point.length=h + 3)
    (res2:List E2 × E2) (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layerTailB5 wx point res2)
      (Doomed C (fun q ↦ res2.2 = ∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x∧R q))
      (fun c hh ↦ c.point=point∧ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh) εS 0 T :=
  (e2ReadsSpec (T:=0) hst _ zero_le 3).bind' fun b4 ↦
    let b:=b5Of wx res2.2 b4
    (Spec.require (Pre:=fun hh ↦ b4.length=3 + 1∧Doomed C (fun q ↦
        res2.2 = ∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k res2.1) x∧R q) hh)
      (Post:=fun _ hh ↦ Doomed C (fun q ↦
        (∀ k < 5,b.getD k 0=TkB5 (Tq q) h point k res2.1)∧R q) hh)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht,hR⟩ ↦ ⟨by
        rw [← hc,chiSum5]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx':=Finset.mem_range.1 hx
        have h0:=ht x hx'
        have h1:=ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
        have h2:=ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
        dsimp only [b] at h0 h1 h2
        simp only [chi5,h0,h1,h2],hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax:=εS) (T:=T) hst hcard _
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x res2.1) beta∧R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR:R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1,hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_,hR⟩)
            have hk':=hall k hk
            simpa [List.getD_eq_getElem?_getD,hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q:=False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun beta ↦
        (Spec.ret (Post:=fun c hh ↦ c.point=point∧ClaimShapeB h c ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧R q) hh)
          (⟨poly5Val b beta,[],point,linearTransposeF (batchWF5 res2.1 beta)⟩:KClaim E2)).mono
          (fun _ hd ↦ ⟨rfl,⟨hpoint,linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue,hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point res2.1 beta).symm,hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def tailSpecR (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Tq:β→States) (Kq:β→E2) (h:ℕ) (wx:ℕ→E2) (point:List E2) (hpoint:point.length=h + 3)
    (lv:List E2 × E2) (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layerTailR wx point lv)
      (Doomed C (fun q ↦ lv.2=(∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x) + Kq q ∧
        R q))
      (fun res hh ↦ res.1.point=point∧ClaimShapeB h res.1 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1∧res.2=Kq q∧R q) hh) εS 0 T :=
  (e2ReadsSpec (T:=0) hst _ zero_le 4).bind' fun b ↦
    ((doomE2SampleSpec (εmax:=εS) (T:=T) hst hcard
        (fun q ↦ (∀ k < 5,b.getD k 0=TkB5 (Tq q) h point k lv.1)∧lv.2 + chiSum5 wx b=Kq q∧R q)
        (fun beta q ↦ poly5Val b beta =
          poly5Val ((List.range 5).map fun x ↦ TkB5 (Tq q) h point x lv.1) beta ∧
            lv.2 + chiSum5 wx b=Kq q∧R q)
        (errG gC4 4)
        (fun q hq ↦ by
          by_cases hR:lv.2 + chiSum5 wx b=Kq q∧R q
          · refine (avgE_mono fun beta ↦ indE_mono fun hb ↦ ⟨hb.1,hb.2.1⟩).trans
              (poly5_escapeG (by norm_num) fun hall ↦ hq ⟨fun k hk ↦ ?_,hR⟩)
            have hk':=hall k hk
            simpa [List.getD_eq_getElem?_getD,hk] using hk'
          · exact (avgE_mono fun beta ↦ indE_mono (q:=False) fun heq ↦ hR heq.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
      (fun _ hpre ↦ Doomed.mono hpre.2 fun q ⟨ht,hK,hR⟩ ↦ ⟨by
        have hsum:chiSum5 wx b = ∑ x∈range 5,wx x * chi5 (fun k ↦ TkB5 (Tq q) h point k lv.1) x:=by
          rw [chiSum5]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx':=Finset.mem_range.1 hx
          have h0:=ht x hx'
          have h1:=ht ((x + 1) % 5) (Nat.mod_lt _ (by norm_num))
          have h2:=ht ((x + 2) % 5) (Nat.mod_lt _ (by norm_num))
          simp only [chi5,h0,h1,h2]
        rw [← hsum,← hK,add_comm lv.2,← add_assoc,CharTwo.add_self_eq_zero,zero_add],hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun beta ↦
        (Spec.ret (Post:=fun (res:KClaim E2 × E2) hh ↦ res.1.point=point∧ClaimShapeB h res.1 ∧
            Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1∧res.2=Kq q∧R q) hh)
          ((⟨poly5Val b beta,[],point,linearTransposeF (batchWF5 lv.1 beta)⟩:KClaim E2),
            lv.2 + chiSum5 wx b)).mono
          (fun _ hd ↦ ⟨rfl,⟨hpoint,linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue,hK,hR⟩ ↦
              ⟨htrue.trans (batch_eqB5 (Tq q) h point lv.1 beta).symm,hK,hR⟩⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layerSpecMulti0R (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Rd:Rider β) (Tq:β→States) (h:ℕ) (hh16:h + 3=16) (rx ry:List E2) (hry:ry.length=3)
    (claim:KClaim E2) (hshape:ClaimShapeB h claim) (hw:claim.weights=firstWeightsXYF rx ry)
    (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layer0Multi h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 0) h claim∧ZeroOnF (Rd.δ q) [] 21∧R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h c∧ZeroOnF (Rd.δ q) c.point 21∧R q) hh) εS 0 T :=
  have hp:claim.point.length=16:=hshape.1.trans hh16
  ((packGNSpecDyn (T:=0) hst hcard R (fun acc q ↦ ZeroOnF (Rd.δ q) acc 21)
    (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num:2≤3))
    (by norm_num) (g:=gC3) (by norm_num)
    (fun acc q hacc hne ↦ zeroOn_dyn_escape (by norm_num) Rd.δ 21 (by norm_num) acc q (by omega) hne)
    errG_c3 claim.point [] (claim.value + iotaSB h 0 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hz,hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 0 h claim hshape.1 hv,hz,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres:res.2.length=h + 3 then
    ((packGNSpec (T:=0) hst hcard (fun q ↦ ZeroOnF (Rd.δ q) res.2 21∧R q)
      (EqFamilyF.mono (FXB0_eqFamily h Tq rx res.2 ry hry) (by norm_num:2≤3))
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 (rhoPowF ++ ry) []
      (res.1 * cPowInvF) rfl).mono
      (fun _ (hd:res.2.length=claim.point.length∧Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv,hz,hR⟩ ↦ ⟨by
          have h1:res.1=gtB (Tq q) h (firstWeightsXYF rx ry) res.2:=by
            have h0:=congrArg (· * cPowF) hv
            rw [mul_assoc,mul_comm cPowInvF cPowF,cPowF_mul_inv,mul_one] at h0
            rw [h0,mul_comm _ cPowF,FXB0_nil]
          rw [List.nil_append,FPB_full _ _ _ _ _ hshape.1 hres,hw]
          exact h1,hz,hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2:res2.2.length=9 then
      (tailSpecMulti5P hst hcard (fun q ↦ ZeroOnF (Rd.δ q) res.2 21∧R q) Tq h (eqAtF rx) res.2 hres
          (res2.2,res2.1) hβ).mono
        (fun _ (hd:res2.2.length=(rhoPowF (F:=E2) ++ ry).length∧Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
            dsimp only at hv
            rw [hv,List.nil_append,FXB0_full _ _ _ _ _ _ hry hres2,phiB0],hR⟩)
        (fun c _ hh ↦ ⟨hh.2.1,Doomed.mono hh.2.2 fun q ⟨hc,hz,hR⟩ ↦ ⟨hc,by rw [← hh.1]; exact hz,hR⟩⟩)
        le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 (hh.1.trans (by simp [rhoPowF_length,hry])))
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
def JoinsTo (a b ρ fa fb:E2):Prop:=a + ρ * b=fa + ρ * fb
theorem JoinsTo.of_eq {a b ρ fa fb:E2} (h:a + ρ * b=fa + ρ * fb):JoinsTo a b ρ fa fb:=h
theorem JoinsTo.of_zero {a ρ fa fb:E2} (h:a=fa + ρ * fb):JoinsTo a 0 ρ fa fb:=by
  rw [JoinsTo,mul_zero,add_zero]; exact h
noncomputable def joinSpecK (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) {g:ℕ} (hg:g≤64)
    (a b:E2) (Fa Fb:β→E2) (R:β→Prop) (he:((1:ℕ):ℝ≥0∞) * errG g 1 + T≤εS) :
    Spec (e2Sample g) (Doomed C (fun q ↦ a=Fa q∧b=Fb q∧R q))
      (fun ρ h ↦ Doomed C (fun q ↦ JoinsTo a b ρ (Fa q) (Fb q)∧R q) h) εS 0 T :=
  joinSpec hst hcard hg a b Fa Fb R he
open Classical in
noncomputable def layer1RSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop) (Rd:Rider β)
    (Tq:β→States) (h:ℕ) (hh16:h + 3=16) (claim:KClaim E2) (hshape:ClaimShapeB h claim)
    (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layer1R h claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 1) h claim∧ZeroOnF (Rd.δ q) claim.point 21∧R q))
      (fun res hh ↦ ClaimShapeB h res.1∧res.2.1.1.length=21∧res.2.1.2.2.length=4 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧
          res.2.2.1=res.2.2.2 * Rd.wPl res.2.1.2.1 res.2.1.1 q res.2.1.2.2∧R q) hh) εS 0 T:=by
  have hp:claim.point.length=16:=hshape.1.trans hh16
  unfold layer1R
  refine ((zeroMoreSpec (T:=0) hst hcard (g:=gC1) (by norm_num) Rd.δ
      (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 1) h claim∧R q) claim.point (n:=21) (m:=4) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz,hc,hR⟩ ↦ ⟨hc,hz,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun τ' ↦ ?_
  by_cases hτ':τ'.length=5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hτ' hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hτ:(claim.point ++ τ').length=21:=by simp [hp,hτ']
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num)
      (claim.value + iotaSB h 1 claim) 0
      (fun q ↦ FPB (Tq q) h claim.weights claim.point [])
      (fun q ↦ Rd.zEq (claim.point ++ τ') q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨ha,hb,hR⟩ ↦
      ⟨(Rd.zEq_nil_iff _ hτ q).1 hb.symm,claimTrueB_of_iota (Tq q) 1 h claim hshape.1 ha,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun μ ↦ ?_
  refine ((packGNSpec (T:=0) hst hcard R
      ((EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num:2≤3)).addMul
        (Rd.zEq_eqFamily_take claim.point τ' hτ) (by norm_num) μ)
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaSB h 1 claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨JoinsTo.of_zero hv,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hx16:vp.2.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hx16 (hd.1.trans hp)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hx16':vp.2.length=h + 3:=hx16.trans hh16.symm
  refine ((sumcheckGSpec (T:=0) hst hcard R
      (((FXB5_plainFamily h claim.weights Tq vp.2).le (by norm_num:5≤9)).addMul
        (Rd.zPl_plainFamily τ' vp.2 hτ') le_rfl le_rfl μ)
      (count:=4) (by norm_num) (by norm_num) (g:=gC3) (by norm_num) errG_c3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
      rw [hv,FXB5_nil,List.nil_append,FPB_full _ _ _ _ _ hshape.1 hx16',
        Rd.zEq_bridge claim.point τ' vp.2 hp hτ' hx16 q],hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l5 ↦ ?_
  by_cases hl5:l5.1.length=5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl5 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  have hxs:(vp.2 ++ l5.1).length=21:=by simp [hx16,hl5]
  refine ((e2ReadsSpec (T:=0) hst (fun q ↦ l5.2=FXB5 (Tq q) h claim.weights vp.2 ([] ++ l5.1) +
      μ * Rd.zPl τ' vp.2 q ([] ++ l5.1)∧R q) zero_le 2).mono
    (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc:abc.length=3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  refine ((batch3Spec (T:=0) hst hcard (g:=gC2) (by norm_num) abc habc
      (fun q ↦ Rd.vals q (vp.2 ++ l5.1)) (fun q ↦ Rd.vlen q _)
      (fun q ↦ l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) =
        FXB5 (Tq q) h claim.weights vp.2 l5.1∧R q) errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hH,hR⟩ ↦ ⟨by
      rw [List.nil_append,Rd.zPl_full τ' vp.2 l5.1 hτ' hx16 hl5 q,← hv]
      exact split_add hH.symm,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num)
      (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)))
      (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)
      (fun q ↦ FXB5 (Tq q) h claim.weights vp.2 l5.1)
      (fun q ↦ Rd.wPl γ (vp.2 ++ l5.1) q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hR⟩ ↦
      ⟨by rw [← Rd.wPl_nil γ _ hxs q]; exact hb,ha,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρw ↦ ?_
  refine ((sumcheckGSpec (T:=0) hst hcard R
      ((((FXB5_plainFamily h claim.weights Tq vp.2).shift l5.1).le (N':=4) (by omega)).addMul
        (Rd.wPl_plainFamily γ (vp.2 ++ l5.1)) (by norm_num) (by norm_num) ρw)
      (count:=4) (by norm_num) (by norm_num) (g:=gC3) (by norm_num) errG_c3 4 []
      (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
        ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨JoinsTo.of_eq (by rw [hv,List.append_nil]),hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l4 ↦ ?_
  by_cases hl4:l4.1.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl4 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  refine ((tailSpecR hst hcard R Tq (fun q ↦ ρw * Rd.wPl γ (vp.2 ++ l5.1) q l4.1) h
      (fun x ↦ WtF5 claim.weights x (l5.1 ++ l4.1)) vp.2 hx16' (l5.1 ++ l4.1,l4.2) hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
      dsimp only at hv
      rw [hv,List.nil_append,FXB5_full _ _ _ _ _ (by simp [hl5,hl4]),phiB5],hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret (t.1,(vp.2 ++ l5.1,γ,l4.1),t.2,ρw)).mono
    (fun _ hd ↦ ⟨hd.2.1,hxs,hl4,hd.2.2⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layer2RSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop) (Rd:Rider β)
    (Tq:β→States) (h:ℕ) (claim:KClaim E2) (hshape:ClaimShapeB h claim) (K1 m1 γ:E2)
    (xs y4:List E2) (hy4:y4.length=4) (hβ:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layer2R h claim K1)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) 2) h claim∧K1=m1 * Rd.wPl γ xs q y4∧R q))
      (fun res hh ↦ ClaimShapeB h res.1∧res.2.1.length=9 ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h res.1 ∧
          res.2.2.1=res.2.2.2 * m1 * Rd.wPl γ xs q (y4 ++ res.2.1)∧R q) hh) εS 0 T:=by
  unfold layer2R
  refine ((joinSpec (T:=0) hst hcard (g:=gC1) (by norm_num)
      (claim.value + iotaSB h 2 claim) K1
      (fun q ↦ FPB (Tq q) h claim.weights claim.point [])
      (fun q ↦ m1 * Rd.wPl γ xs q y4) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) 2 h claim hshape.1 ha,hb,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ2 ↦ ?_
  refine ((packGNSpec (T:=0) hst hcard R
      ((EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num:2≤3)).add_const
        (fun q ↦ ρ2 * (m1 * Rd.wPl γ xs q y4)))
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaSB h 2 claim + ρ2 * K1) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨hv,hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp:vp.2.length=h + 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  refine ((sumcheckGSpec (T:=0) hst hcard R
      ((FXB5_plainFamily h claim.weights Tq vp.2).addMul (Rd.wPl_shift γ xs y4) (by norm_num) (by omega)
        (ρ2 * m1))
      (count:=4) (by norm_num) (by norm_num) (g:=gC3) (by norm_num) errG_c3 9 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
      rw [hv,FXB5_nil,List.nil_append,List.append_nil,FPB_full _ _ _ _ _ hshape.1 hvp,mul_assoc],hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  by_cases hlv:lv.1.length=9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hlv hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  refine ((tailSpecR hst hcard R Tq (fun q ↦ ρ2 * m1 * Rd.wPl γ xs q (y4 ++ lv.1)) h
      (fun x ↦ WtF5 claim.weights x lv.1) vp.2 hvp lv hβ).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
      rw [hv,List.nil_append,FXB5_full _ _ _ _ _ hlv,phiB5],hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret (t.1,lv.1,t.2,ρ2)).mono
    (fun _ hd ↦ ⟨hd.2.1,hlv,hd.2.2⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
open Classical in
noncomputable def layersSpecMultiR (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (Rd:Rider β) (Iq:β→ℕ→ℕ→KeccakState) (h:ℕ) (hh16:h + 3=16) (rx ry:List E2)
    (hry:ry.length=3) (hβ:errG gC4 4 + T≤εS) (claim:KClaim E2) (hs:ClaimShapeB h claim)
    (hw:claim.weights=firstWeightsXYF rx ry) :
    Spec (layers6MultiR h rx ry claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim∧ZeroOnF (Rd.δ q) [] 21∧R q))
      (fun res hh ↦ ClaimShapeB h res.1∧res.2.1.1.length=21∧res.2.1.2.2.length=13 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 3) h res.1 ∧
          res.2.2.1=res.2.2.2 * Rd.wPl res.2.1.2.1 res.2.1.1 q res.2.1.2.2∧R q) hh) εS 0 T :=
  ((layerSpecMulti0R (T:=0) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 1) h hh16 rx ry hry claim hs hw
    errG_c4).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc,hz,hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc,hz,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1:ClaimShapeB h c1 then
    ((layer1RSpec (T:=0) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 2) h hh16 c1 hc1 errG_c4).mono
      (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc,hz,hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc,hz,hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r1 ↦
    if hr1:ClaimShapeB h r1.1∧r1.2.1.1.length=21∧r1.2.1.2.2.length=4 then
      ((layer2RSpec (T:=T) hst hcard R Rd (fun q ↦ statesOfB (Iq q) 3) h r1.1 hr1.1 r1.2.2.1 r1.2.2.2
          r1.2.1.2.1 r1.2.1.1 r1.2.1.2.2 hr1.2.2 (by rw [Nat.cast_one,one_mul]; exact hβ)).mono
        (fun _ h' ↦ Doomed.mono h'.2.2.2 fun q ⟨hc,hK,hR⟩ ↦
          ⟨(claimTrueB_round (Iq q) (by omega) h r1.1).2 hc,hK,hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r2 ↦
      (Spec.ret (r2.1,(r1.2.1.1,r1.2.1.2.1,r1.2.1.2.2 ++ r2.2.1),r2.2.2.1,r2.2.2.2 * r1.2.2.2)).mono
        (fun _ hd ↦ ⟨hd.1,hr1.2.1,by simp [hr1.2.2,hd.2.1],hd.2.2⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hr1 ⟨h'.1,h'.2.1,h'.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
end Lvm6.KBB
end

-- Lvm6KMultiHeadB.lean
section
set_option autoImplicit false
namespace Lvm6.KBB
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
section StartB
variable {F:Type} [Field F] [Algebra K F] [CharP F 2] (h:ℕ)
def outClaimsTrueMidB (I:ℕ→ℕ→KeccakState) (inst output:List F):Prop :=
  ∀ l < 25,stepMleK h inst (fun x ↦ laneWord (segStateB I 7 3 x) l)=output.getD l 0
def midAgreeB (I:ℕ→ℕ→KeccakState) (inst:List F):Prop :=
  ∀ m < 7,∀ l < 25,stepMleK h inst (fun x ↦ laneWord (segStateB I m 3 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)
def OpenTrueB (I:ℕ→ℕ→KeccakState) (inst segment rx ry output:List F) (committed:F):Prop :=
  committed=(∑ m∈range 7,eqAtF segment m *
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) +
    eqAtF segment 7 * ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * output.getD l 0
def startDeltaB (I:ℕ→ℕ→KeccakState) (inst output:List F) (u:ℕ):F :=
  if (u / 8) % 8 < 5∧u / 64 < 5 then
    stepMleK h inst (fun w ↦ laneWord (segStateB I (u % 8) 3 w) ((u / 8) % 8 + 5 * (u / 64))) +
      (if u % 8=7 then output.getD ((u / 8) % 8 + 5 * (u / 64)) 0
        else stepMleK h inst (fun w ↦ laneWord (I (u % 8 + 1) w) ((u / 8) % 8 + 5 * (u / 64))))
  else 0
theorem claims_of_zeroOnB (I:ℕ→ℕ→KeccakState) (inst output:List F)
    (hz:ZeroOnF (startDeltaB h I inst output) [] 9) :
    outClaimsTrueMidB h I inst output∧midAgreeB h I inst:=by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_,fun m hm l hl ↦ ?_⟩
  · have:=hz (7 + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    have e1:(7 + 8 * (l % 5 + 8 * (l / 5))) % 8=7:=by omega
    have e2:((7 + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5:=by omega
    have e3:(7 + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5:=by omega
    have el:l % 5 + 5 * (l / 5)=l:=by omega
    rw [startDeltaB,e1,e2,e3,el,ite_eq_left (by omega),ite_eq_left rfl] at this
    exact addF_eq_zero_iff.1 this
  · have:=hz (m + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    have e1:(m + 8 * (l % 5 + 8 * (l / 5))) % 8=m:=by omega
    have e2:((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5:=by omega
    have e3:(m + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5:=by omega
    have el:l % 5 + 5 * (l / 5)=l:=by omega
    rw [startDeltaB,e1,e2,e3,el,ite_eq_left (by omega),ite_eq_right (by omega)] at this
    exact addF_eq_zero_iff.1 this
theorem zeroOn_of_firstB (I:ℕ→ℕ→KeccakState) {inst segment rx ry output:List F}
    (hi:inst.length=h) (hs:segment.length=3) (hrx:rx.length=3) (hry:ry.length=3)
    (committed:F) (hopen:OpenTrueB h I inst segment rx ry output committed)
    (htrue:ClaimTrueB (statesOfB I 0) h (firstClaimB inst segment rx ry [] committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ rx ++ ry) 9:=by
  rw [zeroOnF_full _ (by simp [hs,hrx,hry])]
  rw [ClaimTrueB,firstClaimB_sum h I hi [] committed] at htrue
  change committed + (eqKernelF segment).getD 7 0 * ([]:List F).getD 0 0=_ at htrue
  simp only [List.getD_nil,mul_zero,add_zero] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w∈range (2 ^ 9),eqAtF (segment ++ rx ++ ry) w *
        startDeltaB h I inst output w =
      ∑ m∈range 8,eqAtF segment m *
        ∑ y∈range 8,eqAtF ry y *
          ∑ x∈range 8,eqAtF rx x *
            startDeltaB h I inst output (m + 8 * (x + 8 * y)):=by
    rw [show 2 ^ 9=8 * 64 from rfl,sum_range_mulK 8 64]
    have h64 : ∀ y∈range 8,∑ v∈range 64,
        eqAtF (segment ++ rx ++ ry) (64 * y + v) * startDeltaB h I inst output (64 * y + v) =
        eqAtF ry y * ∑ x∈range 8,eqAtF rx x * ∑ m∈range 8,
          eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y)):=by
      intro y hy
      have hy':=Finset.mem_range.1 hy
      rw [show (64:ℕ)=8 * 8 from rfl,sum_range_mulK 8 8,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx':=Finset.mem_range.1 hx
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm':=Finset.mem_range.1 hm
      have hw:64 * y + (8 * x + m)=m + 8 * (x + 8 * y):=by omega
      rw [hw,List.append_assoc,eqAtF_append,hs,eqAtF_mod segment,hs,
          show (2:ℕ) ^ 3=8 from rfl,
          show (m + 8 * (x + 8 * y)) % 8=m by omega,
          show (m + 8 * (x + 8 * y)) / 8=x + 8 * y by omega,
          eqAtF_append,hrx,eqAtF_mod rx,hrx,
          show (2:ℕ) ^ 3=8 from rfl,
          show (x + 8 * y) % 8=x by omega,show (x + 8 * y) / 8=y by omega]
      ring
    rw [Finset.sum_congr rfl h64]
    have hcomm1:(∑ y∈range 8,eqAtF ry y * ∑ x∈range 8,eqAtF rx x *
        ∑ m∈range 8,eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y))) =
        ∑ y∈range 8,∑ x∈range 8,∑ m∈range 8,
          eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))):=by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomm1]
    trans (∑ y∈range 8,∑ m∈range 8,∑ x∈range 8,
        eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))))
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum,Finset.mul_sum]
  have hxy : ∀ m < 8,
      ∑ y∈range 8,eqAtF ry y * ∑ x∈range 8,eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))):=by
    intro m hm
    rw [show (8:ℕ)=5 + 3 from rfl,Finset.sum_range_add]
    have hy0 : ∑ y∈range 3,eqAtF ry (5 + y) * ∑ x∈range (5 + 3),eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y)))=0:=by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hx0 : ∑ x∈range (5 + 3),eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y)))=0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx':=Finset.mem_range.1 hx
          rw [startDeltaB,ite_eq_right (by omega),mul_zero]
      rw [hx0,mul_zero]
    rw [hy0,add_zero,show (25:ℕ)=5 * 5 from rfl,sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy':=Finset.mem_range.1 hy
    rw [Finset.sum_range_add]
    have hx0 : ∑ x∈range 3,eqAtF rx (5 + x) *
        startDeltaB h I inst output (m + 8 * (5 + x + 8 * y))=0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx':=Finset.mem_range.1 hx
        rw [startDeltaB,ite_eq_right (by omega),mul_zero]
    rw [hx0,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx':=Finset.mem_range.1 hx
    rw [show (5 * y + x) % 5=x by omega,show (5 * y + x) / 5=y by omega]
    ring
  have hm_lt : ∀ m < 7,
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun w ↦ laneWord (segStateB I m 3 w) l) +
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun w ↦ laneWord (I (m + 1) w) l):=by
    intro m hm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'':=Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8=m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5 by omega,
        show l % 5 + 5 * (l / 5)=l by omega,
        ite_eq_left (by omega),ite_eq_right (by omega),mul_add]
  have hm7 :
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (7 + 8 * (l % 5 + 8 * (l / 5))) =
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun w ↦ laneWord (segStateB I 7 3 w) l) +
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * output.getD l 0:=by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'':=Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (7 + 8 * (l % 5 + 8 * (l / 5))) % 8=7 by omega,
        show ((7 + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5 by omega,
        show (7 + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5 by omega,
        show l % 5 + 5 * (l / 5)=l by omega,
        ite_eq_left (by omega),ite_eq_left rfl,mul_add]
  have hsum8 : ∑ m∈range 8,eqAtF segment m *
        ∑ y∈range 8,eqAtF ry y * ∑ x∈range 8,eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ m∈range 8,eqAtF segment m *
        ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) :=
    Finset.sum_congr rfl fun m hm ↦ congrArg (eqAtF segment m * ·) (hxy m (Finset.mem_range.1 hm))
  have hsum7 : ∑ m∈range 7,eqAtF segment m *
        ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      (∑ m∈range 7,eqAtF segment m *
        ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK h inst (fun w ↦ laneWord (segStateB I m 3 w) l)) +
      (∑ m∈range 7,eqAtF segment m *
        ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK h inst (fun w ↦ laneWord (I (m + 1) w) l)):=by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm),mul_add]
  rw [hsplit,hsum8,Finset.sum_range_succ (n:=7),hsum7,hm7]
  rw [Finset.sum_range_succ (n:=7)] at htrue
  linear_combination (-1:F) * htrue + (-1:F) * hopen +
    (CharTwo.two_eq_zero (R:=F)) * committed
end StartB
def midWtB (rseg rxy ϱ:List E2):E2 :=
  ∑ m∈range 8,eqAtF rseg m *
    ∑ l∈range 25,eqAtF ϱ (25 * (m + 1) + l) * (eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5))
def MidSumB (h:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K) (inst rseg rx ry:List E2):E2 :=
  (∑ m∈range 7,eqAtF rseg m * ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
    stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l)))) +
    eqAtF rseg 7 * ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * stepMleK h inst (Y l)
def kHead6Multi (h:ℕ) (inst sl:List E2):VerifierProgram HeadOut :=
  let rx:=(sl.drop 3).take 3
  let ry:=sl.drop 6
  e2Read >>= fun ctot ↦
  layers6Multi h rx ry (firstClaimB inst (sl.take 3) rx ry [] ctot) >>= fun claim ↦
  pure ⟨sl,ctot,claim,[],ctot⟩
def kHead6MultiFlat (h:ℕ) (inst sl:List E2):VerifierProgram HeadOut :=
  let rx:=(sl.drop 3).take 3
  let ry:=sl.drop 6
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi h rx ry (firstClaimB inst (sl.take 3) rx ry [] (e2OfE c)) >>= fun claim ↦
  pure ⟨sl,e2OfE c,claim,[],e2OfE c⟩
theorem kHead6Multi_flat (h:ℕ) (inst sl:List E2) :
    kHead6Multi h inst sl=kHead6MultiFlat h inst sl:=rfl
variable {β:Type} {C:List Ev→Set β} [Finite β]
abbrev HeadPostB (h:ℕ) (I:β→ℕ→ℕ→KeccakState) (col:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop)
    (inst:List E2) (out:HeadOut) (hist:List Ev):Prop :=
  out.sl.length=9∧ClaimShapeB h out.claim ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h out.claim ∧
      MidSumB h (col q) (Y q) inst (out.sl.take 3) ((out.sl.drop 3).take 3) (out.sl.drop 6) =
        out.cout∧R q) hist
def HeadStartB (h:ℕ) (I:ℕ→ℕ→KeccakState) (inst sl output:List E2):Prop :=
  ∃ c,ClaimTrueB (statesOfB I 0) h (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] c) ∧
    OpenTrueB h I inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) output c
open Classical in
noncomputable def headSpecMulti (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (I:β→ℕ→ℕ→KeccakState) (col:β→ℕ→K) (Y:β→ℕ→ℕ→K) (ys:β→List E2) (h:ℕ)
    (hI : ∀ q m,m < 7 → ∀ x,∀ l < 25,
      laneWord (I q (m + 1) x) l=col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst sl:List E2} (hY : ∀ q l,l < 25→(ys q).getD l 0=stepMleK h inst (Y q l))
    (hi:inst.length=h) (hsl:sl.length=9) :
    Spec (kHead6Multi h inst sl)
      (Doomed C (fun q ↦ HeadStartB h (I q) inst sl (ys q)∧R q))
      (HeadPostB (C:=C) h I col Y R inst) εS 0 0 :=
  Spec.congr (kHead6Multi_flat h inst sl).symm <|
    have hs:(sl.take 3).length=3:=by simp [hsl]
    have hry:(sl.drop 6).length=3:=by simp [hsl]
    ((doomRead (T:=0) hst (fun q ↦ HeadStartB h (I q) inst sl (ys q)∧R q) zero_le).mono
      (fun _ hd ↦ hd) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti (T:=0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) (ys q) (e2OfE c)∧R q)
        I h ((sl.drop 3).take 3) (sl.drop 6) hry errG_c4'
        (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] (e2OfE c))
        (firstClaimB_shape (e2OfE c) hi hs) (by simp only [firstClaimB])).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct,hop,hR⟩ ↦
        ⟨⟨e2OfE c,hct,hop⟩,hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc:ClaimShapeB h claim then
      (Spec.ret (Post:=HeadPostB (C:=C) h I col Y R inst)
          (⟨sl,e2OfE c,claim,[],e2OfE c⟩:HeadOut)).mono
        (fun _ (hd:ClaimShapeB h claim∧Doomed C _ _) ↦ ⟨hsl,hc,Doomed.mono hd.2 fun q ⟨hct,hmid,hR⟩ ↦
          ⟨hct,by
            have hsum : ∀ m∈range 7,∑ l∈range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            have hsumY : ∑ l∈range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) * stepMleK h inst (Y q l) =
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  (ys q).getD l 0 :=
              Finset.sum_congr rfl fun l hl' ↦ by rw [hY q l (Finset.mem_range.1 hl')]
            dsimp only at hmid
            rw [OpenTrueB,← hmid,MidSumB,hsumY]
            have hsum7:(∑ m∈range 7,eqAtF (sl.take 3) m *
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l)))) =
                ∑ m∈range 7,eqAtF (sl.take 3) m *
                  ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                    stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              Finset.sum_congr rfl fun m hm ↦ congrArg (eqAtF (sl.take 3) m * ·) (hsum m hm)
            rw [hsum7],hR⟩⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
def kHead6MultiR (h:ℕ) (inst sl:List E2) :
    VerifierProgram (HeadOut × (List E2 × E2 × List E2) × E2 × E2) :=
  let rx:=(sl.drop 3).take 3
  let ry:=sl.drop 6
  e2Read >>= fun ctot ↦
  layers6MultiR h rx ry (firstClaimB inst (sl.take 3) rx ry [] ctot) >>= fun lr ↦
  pure (⟨sl,ctot,lr.1,[],ctot⟩,lr.2)
def kHead6MultiRFlat (h:ℕ) (inst sl:List E2) :
    VerifierProgram (HeadOut × (List E2 × E2 × List E2) × E2 × E2) :=
  let rx:=(sl.drop 3).take 3
  let ry:=sl.drop 6
  VerifierProgram.readScalar >>= fun c ↦
  layers6MultiR h rx ry (firstClaimB inst (sl.take 3) rx ry [] (e2OfE c)) >>= fun lr ↦
  pure (⟨sl,e2OfE c,lr.1,[],e2OfE c⟩,lr.2)
theorem kHead6MultiR_flat (h:ℕ) (inst sl:List E2) :
    kHead6MultiR h inst sl=kHead6MultiRFlat h inst sl:=rfl
abbrev HeadPostR (h:ℕ) (Rd:Lvm6.Ride.Rider β) (I:β→ℕ→ℕ→KeccakState) (col:β→ℕ→K)
    (Y:β→ℕ→ℕ→K) (R:β→Prop) (inst:List E2)
    (out:HeadOut × (List E2 × E2 × List E2) × E2 × E2) (hist:List Ev):Prop :=
  out.1.sl.length=9∧ClaimShapeB h out.1.claim∧out.2.1.1.length=21∧out.2.1.2.2.length=13 ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 3) h out.1.claim ∧
      MidSumB h (col q) (Y q) inst (out.1.sl.take 3) ((out.1.sl.drop 3).take 3) (out.1.sl.drop 6) =
        out.1.cout ∧
      out.2.2.1=out.2.2.2 * Rd.wPl out.2.1.2.1 out.2.1.1 q out.2.1.2.2∧R q) hist
open Classical in
noncomputable def headSpecMultiR (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (Rd:Lvm6.Ride.Rider β)
    (I:β→ℕ→ℕ→KeccakState) (col:β→ℕ→K) (Y:β→ℕ→ℕ→K) (ys:β→List E2) (h:ℕ)
    (hh16:h + 3=16)
    (hI : ∀ q m,m < 7 → ∀ x,∀ l < 25,
      laneWord (I q (m + 1) x) l=col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst sl:List E2} (hY : ∀ q l,l < 25→(ys q).getD l 0=stepMleK h inst (Y q l))
    (hi:inst.length=h) (hsl:sl.length=9) :
    Spec (kHead6MultiR h inst sl)
      (Doomed C (fun q ↦ HeadStartB h (I q) inst sl (ys q)∧ZeroOnF (Rd.δ q) [] 21∧R q))
      (HeadPostR (C:=C) h Rd I col Y R inst) εS 0 0 :=
  Spec.congr (kHead6MultiR_flat h inst sl).symm <|
    have hs:(sl.take 3).length=3:=by simp [hsl]
    have hry:(sl.drop 6).length=3:=by simp [hsl]
    ((doomRead (T:=0) hst (fun q ↦ HeadStartB h (I q) inst sl (ys q)∧ZeroOnF (Rd.δ q) [] 21∧R q)
        zero_le).mono
      (fun _ hd ↦ hd) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMultiR (T:=0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) (ys q) (e2OfE c)∧R q)
        Rd I h hh16 ((sl.drop 3).take 3) (sl.drop 6) hry errG_c4'
        (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] (e2OfE c))
        (firstClaimB_shape (e2OfE c) hi hs) (by simp only [firstClaimB])).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct,hz,hop,hR⟩ ↦
        ⟨⟨e2OfE c,hct,hop⟩,hz,hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun lr ↦
    if hc:ClaimShapeB h lr.1 then
      (Spec.ret (Post:=HeadPostR (C:=C) h Rd I col Y R inst)
          ((⟨sl,e2OfE c,lr.1,[],e2OfE c⟩:HeadOut),lr.2)).mono
        (fun _ (hd:ClaimShapeB h lr.1∧lr.2.1.1.length=21∧lr.2.1.2.2.length=13∧Doomed C _ _) ↦
          ⟨hsl,hc,hd.2.1,hd.2.2.1,Doomed.mono hd.2.2.2 fun q ⟨hct,hmid,hK,hR⟩ ↦
          ⟨hct,hK,by
            have hsum : ∀ m∈range 7,∑ l∈range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            have hsumY : ∑ l∈range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) * stepMleK h inst (Y q l) =
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  (ys q).getD l 0 :=
              Finset.sum_congr rfl fun l hl' ↦ by rw [hY q l (Finset.mem_range.1 hl')]
            dsimp only at hmid
            rw [OpenTrueB,← hmid,MidSumB,hsumY]
            have hsum7:(∑ m∈range 7,eqAtF (sl.take 3) m *
                ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l)))) =
                ∑ m∈range 7,eqAtF (sl.take 3) m *
                  ∑ l∈range 25,(eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                    stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              Finset.sum_congr rfl fun m hm ↦ congrArg (eqAtF (sl.take 3) m * ·) (hsum m hm)
            rw [hsum7],hR⟩⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
end Lvm6.KBB
end

-- Lvm6KMultiSpongeB.lean
section
set_option autoImplicit false
namespace Lvm6.KBB
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
def spWtB {F:Type} [Field F] (rseg w ϱs:List F) (z:ℕ):F :=
  ∑ m∈range 8,eqAtF rseg m * ∑ l∈range 25,eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0
section EndB
variable (h:ℕ)
theorem statesB_3 (col:ℕ→K) (m x:ℕ) {j:ℕ} (hj:j < 1600) :
    statesOfB (inState h col) 3 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64):=by
  show sbit (inState h col m x) j=_
  rw [sbit,lane_inState _ _ _ _ (by omega)]
  rfl
def sliceMleFB (col:ℕ→K) (a:List E2) (o z:ℕ):E2 :=
  ∑ x∈range (2 ^ h),eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)
def GinFB (col:ℕ→K) (claim:KClaim E2) (m x:ℕ):E2 :=
  ∑ j∈range 1600,claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))
theorem GinFB_eq (col:ℕ→K) (claim:KClaim E2) (m x:ℕ) :
    GinFB h col claim m x = ∑ l∈range 25,∑ z∈range 64,claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z):=by
  rw [GinFB,show 1600=25 * 64 from rfl,sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64=l by omega,show (64 * l + z) % 64=z by omega]
def slotWtB (rseg w:List E2) (o z:ℕ):E2 :=
  if o < 200∧z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0
def WsFB (claim:KClaim E2) (z:ℕ) (pt:List E2):E2 :=
  ∑ o∈range (2 ^ 8),eqAtF pt o * slotWtB (claim.point.drop h) claim.weights o z
def QsFB (col:ℕ→K) (a:List E2) (z:ℕ) (pt:List E2):E2 :=
  ∑ o∈range (2 ^ 8),eqAtF pt o * sliceMleFB h col a o z
def FsFB (col:ℕ→K) (claim:KClaim E2) (acc:List E2):E2 :=
  cubeSumF (fun pt ↦ ∑ z∈range 64,
    WsFB h claim z pt * QsFB h col (claim.point.take h) z pt) 8 acc
theorem FsFB_plain {β:Type} (qk:β→ℕ→K) (claim:KClaim E2) :
    PlainFamilyF (fun q acc ↦ FsFB h (qk q) claim acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z∈range 64,
      WsFB h claim z pt * QsFB h (qk q) (claim.point.take h) z pt) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post
theorem FsFB_nil (col:ℕ→K) (claim:KClaim E2) (hshape:ClaimShapeB h claim) :
    FsFB h col claim [] =
      claimSumB (statesOfB (inState h col) 3) h claim.point claim.weights:=by
  have ha:(claim.point.take h).length=h:=by simp [hshape.1]
  rw [FsFB,cubeSumF_nil]
  have hu : ∀ u∈range (2 ^ 8),∑ z∈range 64,WsFB h claim z (bitsF u 8) *
        QsFB h col (claim.point.take h) z (bitsF u 8) =
      ∑ z∈range 64,slotWtB (claim.point.drop h) claim.weights u z *
        sliceMleFB h col (claim.point.take h) u z:=fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [WsFB,QsFB,sum_eqAtF_bitsF (Finset.mem_range.1 hu),sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu,show 2 ^ 8=8 * 25 + 56 from rfl,Finset.sum_range_add,
    sum_range_mulK 8 25]
  have hzero : ∑ x∈range 56,∑ z∈range 64,
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z *
        sliceMleFB h col (claim.point.take h) (8 * 25 + x) z=0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotWtB,ite_eq_right (by omega),zero_mul]
  rw [hzero,add_zero,claimSumB,show 2 ^ (h + 3)=8 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm':=Finset.mem_range.1 hm
  have hR : ∀ x∈range (2 ^ h),
      eqAtF claim.point (2 ^ h * m + x) *
        ∑ j∈range 1600,claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 3 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim m x):=by
    intro x hx
    have hx':=Finset.mem_range.1 hx
    have hd:(2 ^ h * m + x) / 2 ^ h=m:=by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx',zero_add]
    have hmod:(2 ^ h * m + x) % 2 ^ h=x:=by
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append,ha,hd,eqAtF_mod (claim.point.take h),ha,hmod]
    have hGin : ∑ j∈range 1600,claim.weights.getD j 0 *
        bitF (statesOfB (inState h col) 3 m x j)=GinFB h col claim m x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [statesB_3 h col m x (Finset.mem_range.1 hj)]
    rw [hGin]
    ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [GinFB_eq,sliceMleFB,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl':=Finset.mem_range.1 hl
  have hz':=Finset.mem_range.1 hz
  rw [slotWtB,ite_eq_left (show 25 * m + l < 200∧z < 64 by omega),
    show (25 * m + l) / 25=m by omega,show (25 * m + l) % 25=l by omega]
  ring
theorem spWtB_eq (claim:KClaim E2) (slot:List E2) {z:ℕ} (hz:z < 64) :
    spWtB (claim.point.drop h) claim.weights slot z=WsFB h claim z slot:=by
  rw [WsFB,show 2 ^ 8=8 * 25 + 56 from rfl,Finset.sum_range_add,sum_range_mulK 8 25]
  have hzero : ∑ x∈range 56,eqAtF slot (8 * 25 + x) *
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z=0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [slotWtB,ite_eq_right (by omega),mul_zero]
  rw [hzero,add_zero,spWtB]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm':=Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl':=Finset.mem_range.1 hl
  rw [slotWtB,ite_eq_left (show 25 * m + l < 200∧z < 64 by omega),
    show (25 * m + l) / 25=m by omega,show (25 * m + l) % 25=l by omega]
  ring
theorem slices_eqFB (col:ℕ→K) {a slot:List E2} (ha:a.length=h) (hslot:slot.length=8)
    (z:ℕ) :
    ∑ n∈range (2 ^ (h + 8)),eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsFB h col a z slot:=by
  rw [← hslot,col_splitF ha,QsFB,hslot]
  rfl
def BitTrue6 (n:ℕ) (q:ℕ→K) (pt om:List E2) (v:E2):Prop :=
  pt.length=n∧om.length=64 ∧
    ∑ z∈range 64,om.getD z 0 * ∑ x∈range (2 ^ n),eqAtF pt x * bitF ((q x).toBitVec.getLsbD z)=v
def spOmB (claim:KClaim E2) (lv:List E2):List E2 :=
  (List.range 64).map (spWtB (claim.point.drop h) claim.weights lv)
theorem spOmB_length (claim:KClaim E2) (lv:List E2):(spOmB h claim lv).length=64:=by
  simp [spOmB]
theorem spOmB_getD (claim:KClaim E2) (lv:List E2) {z:ℕ} (hz:z < 64) :
    (spOmB h claim lv).getD z 0=spWtB (claim.point.drop h) claim.weights lv z:=by
  rw [List.getD_eq_getElem _ _ (by rw [spOmB_length]; exact hz)]
  simp [spOmB]
theorem final_spFB (col:ℕ→K) (claim:KClaim E2) (hshape:ClaimShapeB h claim)
    {lv:List E2} (hlv:lv.length=8) (value:E2)
    (hb:BitTrue6 (h + 8) col (claim.point.take h ++ lv) (spOmB h claim lv) value) :
    value=FsFB h col claim lv:=by
  have ha:(claim.point.take h).length=h:=by simp [hshape.1]
  rw [FsFB,cubeSumF_full _ hlv,← hb.2.2]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  rw [spOmB_getD h claim lv hz',spWtB_eq h claim _ hz',slices_eqFB h col ha hlv z]
end EndB
structure EndOutB where
  ϱ:List E2
  pt:List E2
  om:List E2
  v:E2
def spongeEnd6Multi (h:ℕ) (claim:KClaim E2):VerifierProgram EndOutB :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  pure ⟨lv.1,claim.point.take h ++ lv.1,spOmB h claim lv.1,lv.2⟩
abbrev SpOutB:Type:=List E2 × List E2 × (HeadOut × EndOutB)
def spongeCore6Multi (h:ℕ) (inst sl:List E2):VerifierProgram (HeadOut × EndOutB) :=
  kHead6Multi h inst sl >>= fun hd ↦ spongeEnd6Multi h hd.claim >>= fun en ↦ pure (hd,en)
def spCaller6Multi (h:ℕ):VerifierProgram SpOutB :=
  e2Samples gC1 h >>= fun r ↦
  gPoint gSegB 8 >>= fun sl ↦
  spongeCore6Multi h r sl >>= fun res ↦
  pure (r,sl.drop 3,res)
theorem spCaller6Multi_eq (m:ℕ) :
    spCaller6Multi (m + 1)=(e2Samples gC1 (m + 1) >>= fun r ↦ gPoint gSegB 8 >>= fun sl ↦
      spongeCore6Multi (m + 1) r sl >>= fun res ↦
        pure (r,sl.drop 3,res)):=rfl
section CallerB
variable (h nt:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K)
def midDeltaB (m l x:ℕ):E2 :=
  kF (laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l) +
    kF (col (x + 2 ^ h * (25 * (m + 1) + l)))
def callDeltaB (w:ℕ):E2 :=
  let t:=w / 2 ^ h
  let x:=w % 2 ^ h
  if t < 175 then midDeltaB h col (t / 25) (t % 25) x
  else if t < 175 + nt then
    kF (Y (t - 175) x) + kF (laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175))
  else 0
theorem valid_of_callDeltaB_zero (hnt:nt≤25)
    (hz:ZeroOnF (callDeltaB h nt col Y) [] (h + 8)) :
    RegionValidB h col∧Lvm.KG.OutRel h nt col Y:=by
  rw [zeroOnF_nil] at hz
  have hp:=Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h,∀ t < 256,callDeltaB h nt col Y (x + 2 ^ h * t)=0 :=
    fun x hx t ht ↦ hz _ (by rw [pow_add]; nlinarith)
  have hmid : ∀ m < 7,∀ x < 2 ^ h,∀ l < 25,
      laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l=col (x + 2 ^ h * (25 * (m + 1) + l)):=by
    intro m hm x hx l hl
    have:=at_ x hx (25 * m + l) (by omega)
    simp only [callDeltaB,Lvm.KG.idx_div h hx,Lvm.KG.idx_mod h hx,
      show 25 * m + l < 175 by omega,ite_true,show (25 * m + l) / 25=m by omega,
      show (25 * m + l) % 25=l by omega,midDeltaB] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv:RegionValidB h col:=by
    intro m hm x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl,← hmid m hm x hx l hl,laneWord,Lvm.KG.lane_ofLane']
  refine ⟨hv,fun l hl x hx ↦ ?_⟩
  have:=at_ x hx (175 + l) (by omega)
  simp only [callDeltaB,Lvm.KG.idx_div h hx,Lvm.KG.idx_mod h hx,
    show ¬ 175 + l < 175 by omega,ite_false,show 175 + l < 175 + nt by omega,ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this),RegionValidB_out hv hx]
theorem callDeltaB_zeroOn {r v:List E2} (hr:r.length=h) (hnt:nt≤25)
    (hout:outClaimsTrueMidB h (inState h col) r v) (hmid:midAgreeB h (inState h col) r)
    (htied : ∀ l < nt,stepMleK h r (Y l)=v.getD l 0) :
    ZeroOnF (callDeltaB h nt col Y) r (h + 8):=by
  intro t ht
  rw [hr,show h + 8 - h=8 by omega] at ht
  unfold foldTF
  rw [hr]
  have e : ∀ w∈range (2 ^ h),callDeltaB h nt col Y (w + 2 ^ h * t) =
      if t < 175 then midDeltaB h col (t / 25) (t % 25) w
      else if t < 175 + nt then
        kF (Y (t - 175) w) + kF (laneWord (roundsFrom 21 3 (inState h col 7 w)) (t - 175))
      else 0:=by
    intro w hw
    have hw':=Finset.mem_range.1 hw
    rw [callDeltaB,Lvm.KG.idx_div h hw',Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm':t / 25 < 7:=by omega
    have hl':t % 25 < 25:=Nat.mod_lt _ (by norm_num)
    have hm:stepMleK h r (fun x ↦ laneWord (roundsFrom (3 * (t / 25)) 3 (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))):=by
      have:=hmid (t / 25) hm' (t % 25) hl'
      have ef:(fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) =
          fun x ↦ laneWord (inState h col (t / 25 + 1) x) (t % 25) :=
        funext fun x ↦ by rw [laneWord_inState h col (t / 25 + 1) x hl']
      rw [ef]
      exact this
    simp only [stepMleK] at hm
    simp only [midDeltaB,mul_add,Finset.sum_add_distrib,hm]
    exact CharTwo.add_self_eq_zero _
  · have h3:=htied (t - 175) (by omega)
    have h4:stepMleK h r (fun x ↦ laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175)) =
        v.getD (t - 175) 0:=hout (t - 175) (by omega)
    simp only [stepMleK] at h3 h4
    simp only [mul_add,Finset.sum_add_distrib,h3,h4]
    exact CharTwo.add_self_eq_zero _
  · simp
end CallerB
def SpongeClaimsB (h _nt:ℕ) (sp:ℕ→K) (Y:ℕ→ℕ→K) (out:SpOutB):Prop :=
  MidSumB h sp Y out.1 (out.2.2.1.sl.take 3) ((out.2.2.1.sl.drop 3).take 3) (out.2.2.1.sl.drop 6) =
      out.2.2.1.cout ∧
    BitTrue6 (h + 8) sp out.2.2.2.pt out.2.2.2.om out.2.2.2.v
def SpongeShapeB (h:ℕ) (out:SpOutB):Prop :=
  out.1.length=h∧out.2.1.length=6∧out.2.2.1.sl.length=9 ∧
    ClaimShapeB h out.2.2.1.claim∧out.2.2.2.ϱ.length=8 ∧
    out.2.2.2.pt.length=h + 8∧out.2.2.2.om.length=64
variable {β:Type} {C:List Ev→Set β} [Finite β]
open Classical in
noncomputable def endSpecMulti (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (qk:β→ℕ→K) (h:ℕ) (claim:KClaim E2) (hshape:ClaimShapeB h claim) :
    Spec (spongeEnd6Multi h claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (inState h (qk q)) 3) h claim∧R q))
      (fun en hh ↦ en.ϱ.length=8∧en.pt.length=h + 8∧en.om.length=64 ∧
        Doomed C (fun q ↦ BitTrue6 (h + 8) (qk q) en.pt en.om en.v∧R q) hh) εS 0 0 :=
  ((sumcheckGSpec (T:=0) hst hcard R (FsFB_plain h qk claim) (count:=3) (by norm_num)
      (by norm_num) (g:=gC2) (by norm_num) errG_c2 8 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦
      ⟨by rw [ClaimTrueB,← FsFB_nil h (qk q) claim hshape]; exact hv,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy:lv.1.length=8 then
    (Spec.ret (⟨lv.1,claim.point.take h ++ lv.1,spOmB h claim lv.1,lv.2⟩:EndOutB)).mono
      (fun _ hd ↦ ⟨hy,by simp [hy,hshape.1],spOmB_length h claim lv.1,
        Doomed.mono hd.2 fun q ⟨hb,hR⟩ ↦ ⟨by
          rw [List.nil_append]
          exact final_spFB h (qk q) claim hshape hy _ hb,hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
abbrev CorePostB (h:ℕ) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) (r:List E2) (res:HeadOut × EndOutB)
    (hist:List Ev):Prop :=
  res.1.sl.length=9∧ClaimShapeB h res.1.claim∧res.2.ϱ.length=8 ∧
    res.2.pt.length=h + 8∧res.2.om.length=64 ∧
    Doomed C (fun q ↦ MidSumB h (sp q) (Y q) r (res.1.sl.take 3) ((res.1.sl.drop 3).take 3)
        (res.1.sl.drop 6)=res.1.cout ∧
      BitTrue6 (h + 8) (sp q) res.2.pt res.2.om res.2.v∧R q) hist
open Classical in
noncomputable def coreSpecMulti (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (ys:β→List E2) (h:ℕ) {r sl:List E2}
    (hY : ∀ q l,l < 25→(ys q).getD l 0=stepMleK h r (Y q l))
    (hr:r.length=h) (hsl:sl.length=9) :
    Spec (spongeCore6Multi h r sl)
      (Doomed C (fun q ↦ HeadStartB h (inState h (sp q)) r sl (ys q)∧R q))
      (CorePostB (C:=C) h sp Y R r) εS 0 0 :=
  (headSpecMulti hst hcard R (fun q ↦ inState h (sp q)) sp Y ys h
      (fun q m _ x l hl ↦ by
        show laneWord (inState h (sp q) (m + 1) x) l=_
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hY hr hsl).bind' fun hd ↦
  if hh:hd.sl.length=9∧ClaimShapeB h hd.claim then
    ((endSpecMulti hst hcard
        (fun q ↦ MidSumB h (sp q) (Y q) r (hd.sl.take 3) ((hd.sl.drop 3).take 3) (hd.sl.drop 6)=hd.cout∧R q)
        sp h hd.claim hh.2).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd,en)).mono
      (fun _ hp ↦ ⟨hh.1,hh.2,hp.1,hp.2.1,hp.2.2.1,
        Doomed.mono hp.2.2.2 fun q ⟨hcol,hs,hR⟩ ↦ ⟨hs,hcol,hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1,hp.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl
abbrev SpPostB (h nt:ℕ) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) (out:SpOutB)
    (hist:List Ev):Prop :=
  SpongeShapeB h out∧Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out∧R q) hist
open Classical in
noncomputable def spongeSpecMultiW (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (m nt:ℕ)
    (hnt:nt≤25) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (sp q)∧Lvm.KG.OutRel (m + 1) nt (sp q) (Y q)∧R q))
      (SpPostB (C:=C) (m + 1) nt sp Y R) εS 0 0 :=
  Spec.congr (spCaller6Multi_eq m).symm <|
  ((zeroSpecE2 (T:=0) hst hcard (g:=gC1) (by norm_num)
      (fun q ↦ callDeltaB (m + 1) nt (sp q) (Y q)) R (n:=m + 1 + 8) (m:=m) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz,hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).2,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr:r.length=m + 1 then
    let ys:β→List E2:=fun q ↦ (List.range 25).map fun l ↦ stepMleK (m + 1) r (Y q l)
    have getY (q:β) (l:ℕ) (hl:l < 25):(ys q).getD l 0=stepMleK (m + 1) r (Y q l):=by
      rw [List.getD_eq_getElem _ _ (by simp [ys,hl])]
      simp [ys]
    let δ:=fun q ↦ startDeltaB (m + 1) (inState (m + 1) (sp q)) r (ys q)
    ((gPointSpec (T:=0) hst hcard (g:=gSegB) (by norm_num) 8 (ZeroAliveF δ R 9) (errG 0 1)
        (fun acc q hq ↦ zeroAliveG_escape (g:=0) (by norm_num) δ R 9 acc q hq)
        εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_,hz,hR⟩ ↦ by
        obtain ⟨ho,hm⟩:=claims_of_zeroOnB (m + 1) (inState (m + 1) (sp q)) r (ys q) hz
        exact ⟨callDeltaB_zeroOn _ nt (sp q) (Y q) hr hnt ho hm
          (fun l hl ↦ (getY q l (lt_of_lt_of_le hl hnt)).symm),hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
    if hsl:sl.length=9 then
      ((coreSpecMulti hst hcard R sp Y ys (m + 1) getY hr hsl).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨⟨c,hc,hop⟩,hR⟩ ↦ by
          have hz:=zeroOn_of_firstB (m + 1) (inState (m + 1) (sp q)) hr
            (show (sl.take 3).length=3 by simp [hsl])
            (show ((sl.drop 3).take 3).length=3 by simp [hsl])
            (show (sl.drop 6).length=3 by simp [hsl]) c hop hc
          have hcat:sl.take 3 ++ (sl.drop 3).take 3 ++ sl.drop 6=sl:=by
            rw [List.append_assoc,show (6:ℕ)=3 + 3 from rfl,← List.drop_drop,
              List.take_append_drop,List.take_append_drop]
          rw [hcat] at hz
          exact ⟨hsl.le,hz,hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (r,sl.drop 3,res)).mono
        (fun _ hp ↦ ⟨⟨hr,by simp [hsl],hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩,
          Doomed.mono hp.2.2.2.2.2 fun q ⟨⟨hcol,hs⟩,hR⟩ ↦ ⟨hcol,hs,hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
theorem spongeSpecMulti (h nt:ℕ) (hh:5≤h) (hnt:nt≤25)
    {β:Type} [Finite β] (C:List Ev→Set β) (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1)
    (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (sp q)∧Lvm.KG.OutRel h nt (sp q) (Y q)∧R q))
      (SpPostB (C:=C) h nt sp Y R) εS 0 0):=by
  obtain ⟨m,rfl⟩ : ∃ m,h=m + 1:=⟨h - 1,by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt hnt sp Y R⟩
def layerItemsB0 (κ:ℕ):List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 4,.G 3]
def layerItemsB (κ:ℕ):List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4,.G 3]
def headCoreItemsB (κ:ℕ):List Item :=
  [.E 1] ++ layerItemsB0 κ ++ rep 2 (layerItemsB κ)
def coreItemsB (κ:ℕ):List Item :=
  headCoreItemsB κ ++ rep 8 (rnd 2 2)
def spItemsB (h:ℕ):List Item :=
  rep h [.G 1] ++ [.G 4,.D 8] ++ coreItemsB h
theorem layerItemsB0_eq (κ:ℕ):layerItemsB0 κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 2 2) ++ ([.E 4] ++ [.G 3])):=by
  simp only [layerItemsB0,List.append_assoc,List.cons_append,List.nil_append]
theorem layerItemsB_eq (κ:ℕ):layerItemsB κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 3 2) ++ ([.E 4] ++ [.G 3])):=by
  simp only [layerItemsB,List.append_assoc,List.cons_append,List.nil_append]
theorem spItemsB_eq (h:ℕ):spItemsB h =
    rep h [.G 1] ++ ([.G 4,.D 8] ++ (headCoreItemsB h ++ rep 8 (rnd 2 2))):=by
  simp only [spItemsB,coreItemsB,headCoreItemsB,List.append_assoc,List.cons_append,List.nil_append]
section FollowB
variable (L:List V.Lev)
theorem fq_layerTailB5 (h:ℕ) (wx:ℕ→E2) (pt:List E2) (hpt:pt.length=h + 3) (lv:List E2 × E2) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=h + 3) (layerTailB5 wx pt lv)
      (opsOf L [.E 4] ++ opsOf L [.G 3]):=by
  unfold layerTailB5
  exact FollowsQ.bind (fq_e2Reads L 4) fun _ _ ↦ FollowsQ.bind (o₁:=[]) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ hpt
theorem fq_layer0Multi (h:ℕ) (rx ry:List E2) (hry:ry.length=3) (cl:KClaim E2)
    (hpt:cl.point.length=h + 3) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=h + 3) (layer0Multi h rx ry cl)
      (opsOf L (layerItemsB0 h)):=by
  rw [layerItemsB0_eq]
  simp only [opsOf_append]
  unfold layer0Multi
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  have hlen:(rhoPowF (F:=E2) ++ ry).length=9:=by simp [rhoPowF_length,hry]
  refine FollowsQ.bind ((fq_pack L _ 2 (rhoPowF ++ ry) _).congr (by rw [hlen])) fun lv _ ↦ ?_
  exact fq_layerTailB5 L h (eqAtF rx) vp.2 (by simp [hvp,hpt]) (lv.2,lv.1)
theorem fq_layer6Multi (h step:ℕ) (cl:KClaim E2) (hpt:cl.point.length=h + 3) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=h + 3) (layer6Multi h step cl)
      (opsOf L (layerItemsB h)):=by
  rw [layerItemsB_eq]
  simp only [opsOf_append]
  unfold layer6Multi
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 9 _) fun lv _ ↦ ?_
  exact fq_layerTailB5 L h (fun x ↦ WtF5 cl.weights x lv.1) vp.2 (by simp [hvp,hpt]) lv
theorem fq_layers6Multi (h:ℕ) (rx ry:List E2) (hry:ry.length=3) (cl:KClaim E2)
    (hpt:cl.point.length=h + 3) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=h + 3) (layers6Multi h rx ry cl)
      (opsOf L (layerItemsB0 h ++ rep 2 (layerItemsB h))):=by
  unfold layers6Multi
  have hrep:rep 2 (layerItemsB h)=layerItemsB h ++ layerItemsB h:=by
    simp [rep,List.append_nil]
  rw [hrep,opsOf_append,opsOf_append]
  refine FollowsQ.bind (fq_layer0Multi L h rx ry hry cl hpt) fun c1 hc1 ↦ ?_
  exact FollowsQ.bind (fq_layer6Multi L h 1 c1 hc1) fun c2 hc2 ↦ fq_layer6Multi L h 2 c2 hc2
theorem fq_kHead6Multi (h:ℕ) (inst sl:List E2) (hi:inst.length=h) (hsl:sl.length=9) :
    FollowsQ (fun hd:HeadOut ↦ hd.claim.point.length=h + 3) (kHead6Multi h inst sl)
      (opsOf L (headCoreItemsB h)):=by
  unfold kHead6Multi headCoreItemsB
  rw [List.append_assoc,opsOf_append]
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun ctot _ ↦ ?_
  have hpt:(firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] ctot).point.length=h + 3:=by
    simp only [firstClaimB,List.length_append,List.length_take,hi,hsl]
    omega
  have hry:(sl.drop 6).length=3:=by simp [hsl]
  exact (fq_layers6Multi L h ((sl.drop 3).take 3) (sl.drop 6) hry _ hpt).bind_ret
    (Q:=fun hd:HeadOut ↦ hd.claim.point.length=h + 3) fun c hc ↦ hc
theorem fq_spongeEnd6Multi (h:ℕ) (claim:KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEnd6Multi h claim) (opsOf L (rep 8 (rnd 2 2))):=by
  unfold spongeEnd6Multi
  exact (fq_sumcheck L _ 2 3 (by norm_num) 8 _).bind_ret (Q:=fun _ ↦ True) fun _ _ ↦ trivial
theorem spCaller6Multi_follows (h:ℕ) (_hh:4≤h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)):=by
  refine FollowsQ.follows (Q:=fun _ ↦ True) ?_
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi spongeCore6Multi
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  refine FollowsQ.bind (fq_gPoint L _ 4 8) fun sl hsl ↦ ?_
  exact (FollowsQ.bind (Q:=fun _ ↦ True) (fq_kHead6Multi L h r sl hr hsl) fun _ _ ↦
    (fq_spongeEnd6Multi L _ _).bind_ret (Q:=fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial
theorem allS_layerB0 (κ:ℕ):AllS (layerItemsB0 κ):=by
  rw [layerItemsB0_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS,simpleB]))
theorem allS_layerB (κ:ℕ):AllS (layerItemsB κ):=by
  rw [layerItemsB_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS,simpleB]))
theorem allS_headB (κ:ℕ):AllS (headCoreItemsB κ) :=
  allS_append (allS_append (by simp [AllS,simpleB]) (allS_layerB0 κ)) (allS_rep (allS_layerB κ) _)
theorem spCaller6Multi_noCommit (h:ℕ) (hh:4≤h):Stmt.noCommit (spCaller6Multi h):=by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (allS_rep (by simp [AllS,simpleB]) _)
    (allS_append (by simp [AllS,simpleB])
      (allS_append (allS_headB h) (allS_rep (allS_rnd 2 2) _)))
end FollowB
open Lvm6.Ride
def spongeEndR (h:ℕ) (claim:KClaim E2) (K2 m:E2):VerifierProgram (EndOutB × List E2 × E2) :=
  e2Sample gC1 >>= fun ρ3 ↦
  sumcheckE2 gC2 (claim.value + ρ3 * K2) 3 (List.replicate 8 none) >>= fun lv ↦
  e2Read >>= fun wfin ↦
  pure (⟨lv.1,claim.point.take h ++ lv.1,spOmB h claim lv.1,lv.2 + ρ3 * m * wfin⟩,lv.1,wfin)
def spongeCore6MultiR (h:ℕ) (inst sl:List E2):VerifierProgram ((HeadOut × EndOutB) × RideOut) :=
  kHead6MultiR h inst sl >>= fun hr ↦
  spongeEndR h hr.1.claim hr.2.2.1 hr.2.2.2 >>= fun en ↦
  pure ((hr.1,en.1),⟨hr.2.1.1,hr.2.1.2.1,hr.2.1.2.2 ++ en.2.1,en.2.2⟩)
def spCaller6MultiR (h:ℕ):VerifierProgram (SpOutB × RideOut) :=
  e2Samples gC1 h >>= fun r ↦
  gPoint gSegB 8 >>= fun sl ↦
  spongeCore6MultiR h r sl >>= fun res ↦
  pure ((r,sl.drop 3,res.1),res.2)
section RideSpec
variable {β:Type} {C:List Ev→Set β} [Finite β]
open Classical in
noncomputable def endSpecR (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop) (Rd:Rider β)
    (qk:β→ℕ→K) (h:ℕ) (claim:KClaim E2) (hshape:ClaimShapeB h claim) (K2 m γ:E2)
    (xs y13:List E2) (hy13:y13.length=13) :
    Spec (spongeEndR h claim K2 m)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (inState h (qk q)) 3) h claim ∧
        K2=m * Rd.wPl γ xs q y13∧R q))
      (fun en hh ↦ en.1.ϱ.length=8∧en.1.pt.length=h + 8∧en.1.om.length=64∧en.2.1.length=8 ∧
        Doomed C (fun q ↦ BitTrue6 (h + 8) (qk q) en.1.pt en.1.om en.1.v ∧
          en.2.2=Rd.W q γ xs (y13 ++ en.2.1)∧R q) hh) εS 0 0:=by
  unfold spongeEndR
  refine ((joinSpec (T:=0) hst hcard (g:=gC1) (by norm_num) claim.value K2
      (fun q ↦ FsFB h (qk q) claim []) (fun q ↦ m * Rd.wPl γ xs q y13) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hR⟩ ↦
      ⟨by rw [ClaimTrueB,← FsFB_nil h (qk q) claim hshape]; exact ha,hb,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ3 ↦ ?_
  refine ((sumcheckGSpec (T:=0) hst hcard R
      ((FsFB_plain h qk claim).addMul (Rd.wPl_shift γ xs y13) le_rfl (by omega) (ρ3 * m))
      (count:=3) (by norm_num) (by norm_num) (g:=gC2) (by norm_num) errG_c2 8 []
      (claim.value + ρ3 * K2) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨by rw [hv,List.append_nil,mul_assoc],hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  by_cases hy:lv.1.length=8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  refine ((e2ReadSpec (T:=0) hst (fun q ↦ lv.2=FsFB h (qk q) claim ([] ++ lv.1) +
      ρ3 * m * Rd.wPl γ xs q (y13 ++ ([] ++ lv.1))∧R q) zero_le).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun wfin ↦ ?_
  exact (Spec.ret ((⟨lv.1,claim.point.take h ++ lv.1,spOmB h claim lv.1,lv.2 + ρ3 * m * wfin⟩:EndOutB),
      lv.1,wfin)).mono
    (fun _ hd ↦ ⟨hy,by simp [hy,hshape.1],spOmB_length h claim lv.1,hy,
      Doomed.mono hd fun q ⟨hb,hw,hR⟩ ↦ ⟨by
        have hfin:=final_spFB h (qk q) claim hshape hy _ hb
        dsimp only at hw
        rw [List.nil_append,Rd.wPl_full γ xs _ (by simp [hy13,hy]) q,← hw,← hfin,add_assoc,
          CharTwo.add_self_eq_zero,add_zero],hR⟩⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
abbrev CorePostR (h:ℕ) (Rd:Rider β) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) (r:List E2)
    (res:(HeadOut × EndOutB) × RideOut) (hist:List Ev):Prop :=
  res.1.1.sl.length=9∧ClaimShapeB h res.1.1.claim∧res.1.2.ϱ.length=8 ∧
    res.1.2.pt.length=h + 8∧res.1.2.om.length=64∧res.2.xpt.length=21∧res.2.ry.length=21 ∧
    Doomed C (fun q ↦ MidSumB h (sp q) (Y q) r (res.1.1.sl.take 3) ((res.1.1.sl.drop 3).take 3)
        (res.1.1.sl.drop 6)=res.1.1.cout ∧
      BitTrue6 (h + 8) (sp q) res.1.2.pt res.1.2.om res.1.2.v ∧
      res.2.wfin=Rd.W q res.2.γ res.2.xpt res.2.ry∧R q) hist
open Classical in
noncomputable def coreSpecR (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop) (Rd:Rider β)
    (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (ys:β→List E2) (h:ℕ) (hh16:h + 3=16) {r sl:List E2}
    (hY : ∀ q l,l < 25→(ys q).getD l 0=stepMleK h r (Y q l))
    (hr:r.length=h) (hsl:sl.length=9) :
    Spec (spongeCore6MultiR h r sl)
      (Doomed C (fun q ↦ HeadStartB h (inState h (sp q)) r sl (ys q)∧ZeroOnF (Rd.δ q) [] 21∧R q))
      (CorePostR (C:=C) h Rd sp Y R r) εS 0 0 :=
  (headSpecMultiR hst hcard R Rd (fun q ↦ inState h (sp q)) sp Y ys h hh16
      (fun q m _ x l hl ↦ by
        show laneWord (inState h (sp q) (m + 1) x) l=_
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hY hr hsl).bind' fun hd ↦
  if hh:hd.1.sl.length=9∧ClaimShapeB h hd.1.claim∧hd.2.1.1.length=21∧hd.2.1.2.2.length=13 then
    ((endSpecR hst hcard
        (fun q ↦ MidSumB h (sp q) (Y q) r (hd.1.sl.take 3) ((hd.1.sl.drop 3).take 3) (hd.1.sl.drop 6) =
          hd.1.cout∧R q)
        Rd sp h hd.1.claim hh.2.1 hd.2.2.1 hd.2.2.2 hd.2.1.2.1 hd.2.1.1 hd.2.1.2.2 hh.2.2.2).mono
      (fun _ hp ↦ Doomed.mono hp.2.2.2.2 fun q ⟨hct,hK,hmid,hR⟩ ↦ ⟨hct,hmid,hK,hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret ((hd.1,en.1),(⟨hd.2.1.1,hd.2.1.2.1,hd.2.1.2.2 ++ en.2.1,en.2.2⟩:RideOut))).mono
      (fun _ hp ↦ ⟨hh.1,hh.2.1,hp.1,hp.2.1,hp.2.2.1,hh.2.2.1,by simp [hh.2.2.2,hp.2.2.2.1],
        Doomed.mono hp.2.2.2.2 fun q ⟨hcol,hs,hw,hR⟩ ↦ ⟨hs,hw,hcol,hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl
abbrev SpPostR (h nt:ℕ) (Rd:Rider β) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop)
    (out:SpOutB × RideOut) (hist:List Ev):Prop :=
  SpongeShapeB h out.1∧out.2.xpt.length=21∧out.2.ry.length=21 ∧
    Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out.1 ∧
      out.2.wfin=Rd.W q out.2.γ out.2.xpt out.2.ry∧R q) hist
theorem spCaller6MultiR_eq (m:ℕ) :
    spCaller6MultiR (m + 1)=(e2Samples gC1 (m + 1) >>= fun r ↦ gPoint gSegB 8 >>= fun sl ↦
      spongeCore6MultiR (m + 1) r sl >>= fun res ↦
        pure ((r,sl.drop 3,res.1),res.2)):=rfl
open Classical in
noncomputable def spongeSpecMultiWR (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (Rd:Rider β)
    (m nt:ℕ) (hm16:m + 1 + 3=16) (hnt:nt≤25) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) :
    Spec (spCaller6MultiR (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (sp q)∧Lvm.KG.OutRel (m + 1) nt (sp q) (Y q) ∧
        ZeroOnF (Rd.δ q) [] 21∧R q))
      (SpPostR (C:=C) (m + 1) nt Rd sp Y R) εS 0 0 :=
  Spec.congr (spCaller6MultiR_eq m).symm <|
  ((zeroSpecE2 (T:=0) hst hcard (g:=gC1) (by norm_num)
      (fun q ↦ callDeltaB (m + 1) nt (sp q) (Y q)) (fun q ↦ ZeroOnF (Rd.δ q) [] 21∧R q)
      (n:=m + 1 + 8) (m:=m) (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz,hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).2,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr:r.length=m + 1 then
    let ys:β→List E2:=fun q ↦ (List.range 25).map fun l ↦ stepMleK (m + 1) r (Y q l)
    have getY (q:β) (l:ℕ) (hl:l < 25):(ys q).getD l 0=stepMleK (m + 1) r (Y q l):=by
      rw [List.getD_eq_getElem _ _ (by simp [ys,hl])]
      simp [ys]
    let δ:=fun q ↦ startDeltaB (m + 1) (inState (m + 1) (sp q)) r (ys q)
    ((gPointSpec (T:=0) hst hcard (g:=gSegB) (by norm_num) 8
        (ZeroAliveF δ (fun q ↦ ZeroOnF (Rd.δ q) [] 21∧R q) 9) (errG 0 1)
        (fun acc q hq ↦ zeroAliveG_escape (g:=0) (by norm_num) δ _ 9 acc q hq)
        εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_,hz,hR⟩ ↦ by
        obtain ⟨ho,hm⟩:=claims_of_zeroOnB (m + 1) (inState (m + 1) (sp q)) r (ys q) hz
        exact ⟨callDeltaB_zeroOn _ nt (sp q) (Y q) hr hnt ho hm
          (fun l hl ↦ (getY q l (lt_of_lt_of_le hl hnt)).symm),hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
    if hsl:sl.length=9 then
      ((coreSpecR hst hcard R Rd sp Y ys (m + 1) hm16 getY hr hsl).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨⟨c,hc,hop⟩,hzr,hR⟩ ↦ by
          have hz:=zeroOn_of_firstB (m + 1) (inState (m + 1) (sp q)) hr
            (show (sl.take 3).length=3 by simp [hsl])
            (show ((sl.drop 3).take 3).length=3 by simp [hsl])
            (show (sl.drop 6).length=3 by simp [hsl]) c hop hc
          have hcat:sl.take 3 ++ (sl.drop 3).take 3 ++ sl.drop 6=sl:=by
            rw [List.append_assoc,show (6:ℕ)=3 + 3 from rfl,← List.drop_drop,
              List.take_append_drop,List.take_append_drop]
          rw [hcat] at hz
          exact ⟨hsl.le,hz,hzr,hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret ((r,sl.drop 3,res.1),res.2)).mono
        (fun _ hp ↦ ⟨⟨hr,by simp [hsl],hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩,
          hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,
          Doomed.mono hp.2.2.2.2.2.2.2 fun q ⟨⟨hcol,hs⟩,hw,hR⟩ ↦ ⟨hcol,hs,hw,hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
theorem spongeSpecMultiR (nt:ℕ) (hnt:nt≤25) (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1)
    (Rd:Rider β) (sp:β→ℕ→K) (Y:β→ℕ→ℕ→K) (R:β→Prop) :
    Nonempty (Spec (spCaller6MultiR 13)
      (Doomed C (fun q ↦ RegionValidB 13 (sp q)∧Lvm.KG.OutRel 13 nt (sp q) (Y q) ∧
        ZeroOnF (Rd.δ q) [] 21∧R q))
      (SpPostR (C:=C) 13 nt Rd sp Y R) εS 0 0) :=
  ⟨spongeSpecMultiWR hst hcard Rd 12 nt rfl hnt sp Y R⟩
end RideSpec
def layerItemsR1 (κ:ℕ):List Item :=
  rep 5 [.G 1] ++ ([.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 5 (rnd 3 2) ++ ([.E 3] ++ ([.G 2] ++ ([.G 1] ++
    (rep 4 (rnd 3 2) ++ ([.E 5] ++ [.G 3]))))))))
def layerItemsR2 (κ:ℕ):List Item :=
  [.G 1] ++ (rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 3 2) ++ ([.E 5] ++ [.G 3])))
def slotItemsR:List Item:=[.G 1] ++ (rep 8 (rnd 2 2) ++ [.E 1])
def headCoreItemsR (κ:ℕ):List Item :=
  [.E 1] ++ (layerItemsB0 κ ++ (layerItemsR1 κ ++ layerItemsR2 κ))
def spItemsR (h:ℕ):List Item :=
  rep h [.G 1] ++ ([.G 4,.D 8] ++ (headCoreItemsR h ++ slotItemsR))
section FollowR
variable (L:List V.Lev)
theorem fq_layerTailR (h:ℕ) (wx:ℕ→E2) (pt:List E2) (hpt:pt.length=h + 3) (lv:List E2 × E2) :
    FollowsQ (fun r:KClaim E2 × E2 ↦ r.1.point.length=h + 3) (layerTailR wx pt lv)
      (opsOf L [.E 5] ++ opsOf L [.G 3]):=by
  unfold layerTailR
  exact FollowsQ.bind (fq_e2Reads L 5) fun _ _ ↦ (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ hpt
theorem fq_layer1R (h:ℕ) (cl:KClaim E2) (hpt:cl.point.length=h + 3) :
    FollowsQ (fun r:KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 ↦ r.1.point.length=h + 3)
      (layer1R h cl) (opsOf L (layerItemsR1 h)):=by
  unfold layerItemsR1
  simp only [opsOf_append]
  unfold layer1R
  refine FollowsQ.bind (fq_e2Samples L _ 1 5) fun τ' _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun μ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 5 _) fun l5 _ ↦ ?_
  refine FollowsQ.bind (fq_e2Reads L 3) fun abc _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 2) fun γ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρw _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 4 _) fun l4 _ ↦ ?_
  exact (fq_layerTailR L h _ vp.2 (by simp [hvp,hpt]) _).bind_ret fun t ht ↦ ht
theorem fq_layer2R (h:ℕ) (cl:KClaim E2) (hpt:cl.point.length=h + 3) (K1:E2) :
    FollowsQ (fun r:KClaim E2 × List E2 × E2 × E2 ↦ r.1.point.length=h + 3)
      (layer2R h cl K1) (opsOf L (layerItemsR2 h)):=by
  unfold layerItemsR2
  simp only [opsOf_append]
  unfold layer2R
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρ2 _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 9 _) fun lv _ ↦ ?_
  exact (fq_layerTailR L h _ vp.2 (by simp [hvp,hpt]) lv).bind_ret fun t ht ↦ ht
theorem fq_layers6MultiR (h:ℕ) (rx ry:List E2) (hry:ry.length=3) (cl:KClaim E2)
    (hpt:cl.point.length=h + 3) :
    FollowsQ (fun r:KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 ↦ r.1.point.length=h + 3)
      (layers6MultiR h rx ry cl) (opsOf L (layerItemsB0 h ++ (layerItemsR1 h ++ layerItemsR2 h))):=by
  unfold layers6MultiR
  rw [opsOf_append,opsOf_append]
  refine FollowsQ.bind (fq_layer0Multi L h rx ry hry cl hpt) fun c1 hc1 ↦ ?_
  refine FollowsQ.bind (fq_layer1R L h c1 hc1) fun r1 hr1 ↦ ?_
  exact (fq_layer2R L h r1.1 hr1 r1.2.2.1).bind_ret fun r2 hr2 ↦ hr2
theorem fq_kHead6MultiR (h:ℕ) (inst sl:List E2) (hi:inst.length=h) (hsl:sl.length=9) :
    FollowsQ (fun hd:HeadOut × (List E2 × E2 × List E2) × E2 × E2 ↦ hd.1.claim.point.length=h + 3)
      (kHead6MultiR h inst sl) (opsOf L (headCoreItemsR h)):=by
  unfold kHead6MultiR headCoreItemsR
  rw [opsOf_append]
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun ctot _ ↦ ?_
  have hpt:(firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] ctot).point.length=h + 3:=by
    simp only [firstClaimB,List.length_append,List.length_take,hi,hsl]
    omega
  have hry:(sl.drop 6).length=3:=by simp [hsl]
  exact (fq_layers6MultiR L h ((sl.drop 3).take 3) (sl.drop 6) hry _ hpt).bind_ret
    (Q:=fun hd:HeadOut × (List E2 × E2 × List E2) × E2 × E2 ↦ hd.1.claim.point.length=h + 3)
    fun c hc ↦ hc
theorem fq_spongeEndR (h:ℕ) (claim:KClaim E2) (K2 m:E2) :
    FollowsQ (fun _ ↦ True) (spongeEndR h claim K2 m) (opsOf L slotItemsR):=by
  unfold slotItemsR
  simp only [opsOf_append]
  unfold spongeEndR
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun ρ3 _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun lv _ ↦ ?_
  exact (fq_e2Read.congr (ops_E L 1).symm).bind_ret (Q:=fun _ ↦ True) fun _ _ ↦ trivial
theorem spCaller6MultiR_follows (h:ℕ) (_hh:4≤h) :
    Follows (spCaller6MultiR h) (opsOf L (spItemsR h)):=by
  refine FollowsQ.follows (Q:=fun _ ↦ True) ?_
  unfold spItemsR
  simp only [opsOf_append]
  unfold spCaller6MultiR spongeCore6MultiR
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  refine FollowsQ.bind (fq_gPoint L _ 4 8) fun sl hsl ↦ ?_
  exact (FollowsQ.bind (Q:=fun _ ↦ True) (fq_kHead6MultiR L h r sl hr hsl) fun _ _ ↦
    (fq_spongeEndR L _ _ _ _).bind_ret (Q:=fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial
theorem allS_layerR1 (κ:ℕ):AllS (layerItemsR1 κ) :=
  allS_append (allS_rep (by simp [AllS,simpleB]) _) (allS_append (by simp [AllS,simpleB])
    (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append (allS_rep (allS_rnd 3 2) _)
      (allS_append (by simp [AllS,simpleB]) (allS_append (by simp [AllS,simpleB])
        (allS_append (by simp [AllS,simpleB]) (allS_append (allS_rep (allS_rnd 3 2) _)
          (by simp [AllS,simpleB]))))))))
theorem allS_layerR2 (κ:ℕ):AllS (layerItemsR2 κ) :=
  allS_append (by simp [AllS,simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS,simpleB])))
theorem allS_slotR:AllS slotItemsR :=
  allS_append (by simp [AllS,simpleB]) (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS,simpleB]))
theorem allS_headR (κ:ℕ):AllS (headCoreItemsR κ) :=
  allS_append (by simp [AllS,simpleB]) (allS_append (allS_layerB0 κ)
    (allS_append (allS_layerR1 κ) (allS_layerR2 κ)))
theorem allS_spItemsR (h:ℕ):AllS (spItemsR h) :=
  allS_append (allS_rep (by simp [AllS,simpleB]) _)
    (allS_append (by simp [AllS,simpleB]) (allS_append (allS_headR h) allS_slotR))
theorem spCaller6MultiR_noCommit (h:ℕ) (hh:4≤h):Stmt.noCommit (spCaller6MultiR h) :=
  nc_of_follows (spCaller6MultiR_follows [] h hh) (ops_nocap [] _ (allS_spItemsR h))
end FollowR
end Lvm6.KBB
end
