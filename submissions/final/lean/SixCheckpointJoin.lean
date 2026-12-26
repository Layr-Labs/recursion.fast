import SixCheckpointExit

section
-- SixCheckpointCarry
section
-- SixCheckpointExitSpec
set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

def lastRound (weights pt pre : List E2) (value : E2) : VerifierProgram (KClaim E2) :=
  sumcheckE2 gC3 value 4 (List.replicate 1 none) >>= fun last ↦
  let full := pre ++ last.1
  layerTailB5 (fun x ↦ WtF5 weights x full) pt (full, last.2)

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

/-- One cubic Keccak round remains after removing the wire rider. -/
noncomputable def lastRoundSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (states : β → States) (h : ℕ) (weights pt pre : List E2) (value : E2)
    (hp : pt.length = h + 3) (hpre : pre.length = 8)
    (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (lastRound weights pt pre value)
      (Doomed C (fun q ↦ value = FXB5 (states q) h weights pt pre ∧ R q))
      (fun out hist ↦ ClaimShapeB h out ∧ Doomed C (fun q ↦ ClaimTrueB (states q) h out ∧ R q) hist)
      εS 0 T := by
  unfold lastRound
  refine (sumcheckGSpec (T := 0) hst hcard R (FXB5_plainFamily h weights states pt)
    (count := 4) (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3
    1 pre value (by omega)).bind' fun last ↦ ?_
  by_cases hn : last.1.length = 1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  have h9 : (pre ++ last.1).length = 9 := by simp [hpre, hn]
  exact (tailSpecMulti5 hst hcard R states h (fun x ↦ WtF5 weights x (pre ++ last.1)) pt hp
    (pre ++ last.1, last.2) hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦
      ⟨by simpa [FXB5_full _ _ _ _ _ h9, phiB5] using hv, hr⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Transmit the last wiring value immediately before the final host round. -/
def wireExit (weights pt pre : List E2) (mixed mul : E2) : VerifierProgram (KClaim E2 × E2) :=
  e2Read >>= fun wfin ↦
  lastRound weights pt pre (mixed + mul * wfin) >>= fun out ↦
  pure (out, wfin)

noncomputable def wireExitSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (states : β → States) (h : ℕ) (weights pt pre : List E2) (mixed mul : E2) (wire : β → E2)
    (hp : pt.length = h + 3) (hpre : pre.length = 8)
    (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (wireExit weights pt pre mixed mul)
      (Doomed C (fun q ↦ mixed = FXB5 (states q) h weights pt pre + mul * wire q ∧ R q))
      (fun out hist ↦ ClaimShapeB h out.1 ∧ Doomed C (fun q ↦ ClaimTrueB (states q) h out.1 ∧
        out.2 = wire q ∧ R q) hist) εS 0 T := by
  unfold wireExit
  refine (e2ReadSpec (T := 0) hst _ zero_le).bind' fun wfin ↦ ?_
  refine ((lastRoundSpec (T := T) hst hcard (fun q ↦ wfin = wire q ∧ R q) states h weights pt pre
      (mixed + mul * wfin) hp hpre hb).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hw, hr⟩ ↦
      ⟨by rw [← hw, ← hv, add_assoc, CharTwo.add_self_eq_zero, add_zero], hr⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun out ↦ ?_
  exact Spec.ret (Post := fun (pair : KClaim E2 × E2) hist ↦ ClaimShapeB h pair.1 ∧
    Doomed C (fun q ↦ ClaimTrueB (states q) h pair.1 ∧ pair.2 = wire q ∧ R q) hist) (out, wfin)

open Classical in
/-- The fourth layer completes both pending riders on a single Keccak claim. -/
noncomputable def layerThreeSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (states : β → States) (h : ℕ) (cl : KClaim E2) (hs : ClaimShapeB h cl)
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 13)
    (leaf : β → ℕ → E2) (z treePre : List E2) (ht : treePre.length = 4)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layerThree h cl carry wireMul treeMul z treePre)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 3) h cl ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.pl leaf 6 z q treePre ∧ R q))
      (fun out hist ↦ ClaimShapeB h out.claim ∧ out.wirePoint.length = 8 ∧ out.leafPoint.length = 7 ∧
        Doomed C (fun q ↦ ClaimTrueB (states q) h out.claim ∧
          out.wireValue = rd.W q γ xs (wirePre ++ out.wirePoint) ∧
          out.leafValue = Tree.mle (leaf q) 7 out.leafPoint ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.pl leaf 6 z q treePre
  unfold layerThree
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 3 cl)
      carry (fun q ↦ FPB (states q) h cl.weights cl.point []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨claimTrueB_of_iota (states q) 3 h cl hs.1 hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono (FPB_eqFamily h cl.weights states cl.point hs.1) (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 cl.point []
      (cl.value + iotaSB h 3 cl + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = h + 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hs.1)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have two := (((FXB5_plainFamily h cl.weights states vp.2).le (by norm_num : 2 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)).addMul
    ((Tree.pl_plainFamily leaf 6 z).shift treePre) (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R two (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hs.1 hp]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h6 : (treePre ++ first.1).length = 6 := by simp [ht, hf]
  let rest := fun q ↦ FXB5 (states q) h cl.weights vp.2 first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((treeLastSpec (T := 0) hst hcard (join * treeMul) z (treePre ++ first.1) first.2
    leaf 6 h6 rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun lf ↦ ?_
  by_cases hl : lf.2.1.length = 7
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have shared := ((FXB5_plainFamily h cl.weights states vp.2).le (by norm_num : 8 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  let Side := fun q ↦ lf.2.2 = Tree.mle (leaf q) 7 lf.2.1 ∧ R q
  refine ((sumcheckGSpec (T := 0) hst hcard Side shared (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 6 first.1 lf.1 (by omega)).mono
    (fun _ hd ↦ hd.2) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mid ↦ ?_
  by_cases hm : mid.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let wp := first.1 ++ mid.1
  have h8 : wp.length = 8 := by simp [wp, hf, hm]
  have h21 : (wirePre ++ wp).length = 21 := by simp [hw, h8]
  refine ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wfin ↦ ?_
  let finish := fun tail ↦ (pure (LayerExit.mk tail wp wfin lf.2.1 lf.2.2) : VerifierProgram LayerExit)
  have combined : Spec (lastRound cl.weights vp.2 wp (mid.2 + join * wireMul * wfin) >>= finish)
      (Doomed C (fun q ↦ mid.2 = FXB5 (states q) h cl.weights vp.2 wp +
        join * wireMul * rd.wPl γ xs q (wirePre ++ wp) ∧ Side q))
      (fun out hist ↦ ClaimShapeB h out.claim ∧ out.wirePoint.length = 8 ∧ out.leafPoint.length = 7 ∧
        Doomed C (fun q ↦ ClaimTrueB (states q) h out.claim ∧
          out.wireValue = rd.W q γ xs (wirePre ++ out.wirePoint) ∧
          out.leafValue = Tree.mle (leaf q) 7 out.leafPoint ∧ R q) hist) εS 0 T := by
    refine ((lastRoundSpec (T := T) hst hcard (fun q ↦ wfin = rd.W q γ xs (wirePre ++ wp) ∧ Side q)
        states h cl.weights vp.2 wp (mid.2 + join * wireMul * wfin) hp h8 hb).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hwfin, hr⟩ ↦ ⟨by
        rw [rd.wPl_full γ xs _ h21, ← hwfin, ← hv, add_assoc, CharTwo.add_self_eq_zero, add_zero], hr⟩)
      (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
    exact (Spec.ret (LayerExit.mk tail wp wfin lf.2.1 lf.2.2)).mono
      (fun _ hd ↦ ⟨hd.1, h8, hl, hd.2⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  simpa only [lastRound, finish, wp, bind_assoc] using combined

end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

open Classical in
/-- The depth-five product-tree claim starts with the wire, and its successor crosses the layer boundary. -/
noncomputable def layerTwoSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (states : β → States) (h : ℕ) (cl : KClaim E2) (hs : ClaimShapeB h cl)
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 4)
    (leaf : β → ℕ → E2) (z : List E2) (hz : z.length = 5)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layer2A h cl carry treeMul z)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 2) h cl ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z ∧ R q))
      (fun out hist ↦ ClaimShapeB h out.1 ∧ out.2.1.length = 9 ∧
        out.2.2.2.2.2.1.length = 6 ∧ out.2.2.2.2.2.2.length = 4 ∧
        Doomed C (fun q ↦ ClaimTrueB (states q) h out.1 ∧
          out.2.2.1 = out.2.2.2.1 * wireMul * rd.wPl γ xs q (wirePre ++ out.2.1) +
            out.2.2.2.2.1 * Tree.pl leaf 6 out.2.2.2.2.2.1 q out.2.2.2.2.2.2 ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z
  unfold layer2A
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 2 cl)
      carry (fun q ↦ FPB (states q) h cl.weights cl.point []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨claimTrueB_of_iota (states q) 2 h cl hs.1 hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono (FPB_eqFamily h cl.weights states cl.point hs.1) (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 cl.point []
      (cl.value + iotaSB h 2 cl + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = h + 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hs.1)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hostWire := (FXB5_plainFamily h cl.weights states vp.2).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  have five := (hostWire.le (by norm_num : 5 ≤ 9)).addMul (Tree.pl_plainFamily leaf 5 z)
    (by norm_num) (by norm_num) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R five (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hs.1 hp, Tree.pl_nil leaf (by norm_num) hz]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let rest := fun q ↦ FXB5 (states q) h cl.weights vp.2 first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((treeEndSpec (T := 0) hst hcard (join * treeMul) z first.1 first.2
    leaf 5 hf rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun split ↦ ?_
  by_cases hz6 : split.2.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz6 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have four := (hostWire.shift first.1).addMul (Tree.pl_plainFamily leaf 6 split.2.1)
    (by norm_num) (by omega) split.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R four (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 4 [] split.1 (by simp [hf])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz6] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hl : last.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all := first.1 ++ last.1
  have h9 : all.length = 9 := by simp [all, hf, hl]
  let carried := fun q ↦ join * wireMul * rd.wPl γ xs q (wirePre ++ all) +
    split.2.2 * Tree.pl leaf 6 split.2.1 q last.1
  refine ((tailSpecR (T := T) hst hcard R states carried h (fun x ↦ WtF5 cl.weights x all)
      vp.2 hp (all, last.2) hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      change last.2 = FXB5 (states q) h cl.weights vp.2 all + _ + _
      rw [hv, FXB5_full _ _ _ _ _ h9, phiB5]; exact (add_assoc _ _ _).symm, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hd.2.1, h9, hz6, hl, hd.2.2⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six

end

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

open Classical in
noncomputable def layerOneSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : AccRider β) (states : β → States) (h : ℕ) (hh : h + 3 = 16)
    (cl : KClaim E2) (hs : ClaimShapeB h cl) (oldHosts point25 : List E2)
    (hh25 : oldHosts.length = 25) (hp25 : point25.length = 25) (carry accMul : E2)
    (ht : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + T ≤ εS) :
    Spec (layer1A ar.phi h cl carry accMul ar.lam point25)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧
        ZeroOnF (rd.δ q) cl.point 21 ∧ carry = accMul * ar.P q (oldHosts.map some) point25 ∧ R q))
      (fun out hist ↦ ne01 cl.point ∧ ClaimShapeB h out.1 ∧ out.2.1.1.length = 21 ∧
        out.2.1.2.2.length = 4 ∧ out.2.2.2.2.2.1.length = 5 ∧ out.2.2.2.2.2.2.length = 43 ∧
        Doomed C (fun q ↦ ClaimTrueB (states q) h out.1 ∧ out.2.2.1 =
          out.2.2.2.1 * rd.wPl out.2.1.2.1 out.2.1.1 q out.2.1.2.2 + out.2.2.2.2.1 *
            Tree.mle (ar.leaf q ((oldHosts ++ cl.point).map some ++ [none, none])
              out.2.2.2.2.2.2) 5 out.2.2.2.2.2.1 ∧ R q) hist) εS 0 T := by
  let Old := fun q ↦ carry = accMul * ar.P q (oldHosts.map some) point25
  have hp := hs.1.trans hh
  unfold layer1A
  refine (Spec.require (T := 0) (Post := fun _ hist ↦ ne01 cl.point ∧
      Doomed C (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧
        ZeroOnF (rd.δ q) cl.point 21 ∧ Old q ∧ R q) hist) fun _ hd hn ↦ ⟨hn, hd⟩).bind' fun _ ↦ ?_
  by_cases hn : ne01 cl.point
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((zeroMoreSpec (T := 0) hst hcard (g := gC1) (by norm_num) rd.δ
      (fun q ↦ ClaimTrueB (afterRoundB (states q) 1) h cl ∧ Old q ∧ R q) cl.point (n := 21) (m := 4)
      (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hc, hk, hr⟩ ↦ ⟨hc, hz, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tau ↦ ?_
  by_cases htau : tau.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ htau hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h21 : (cl.point ++ tau).length = 21 := by simp [hp, htau]
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 1 cl) 0
      (fun q ↦ FPB (states q) h cl.weights cl.point []) (fun q ↦ rd.zEq (cl.point ++ tau) q [])
      (fun q ↦ Old q ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc, hz, hk, hr⟩ ↦
      ⟨(rd.zEq_nil_iff _ h21 q).1 hz.symm, claimTrueB_of_iota (states q) 1 h cl hs.1 hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mu ↦ ?_
  let hostZ := fun q pre ↦ FPB (states q) h cl.weights cl.point pre + mu * rd.zEq (cl.point ++ tau) q pre
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (cl.value + iotaSB h 1 cl) carry
      (fun q ↦ hostZ q []) (fun q ↦ accMul * ar.P q (oldHosts.map some) point25) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦ ⟨JoinsTo.of_zero hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  let m := join * accMul
  let ms41 := (oldHosts ++ cl.point).map some
  let ms43 := ms41 ++ [none, none]
  have hm41 : ms41.length = 41 := by simp [ms41, hp, hh25]
  have hm43 : ms43.length = 43 := by simp [ms43, hm41]
  have eqHost := ((EqFamilyF.mono (FPB_eqFamily h cl.weights states cl.point hs.1) (by norm_num : 2 ≤ 3)).addMul
      (rd.zEq_eqFamily_take cl.point tau h21) (by norm_num) mu).addMul
      (ar.toMixRider.eqFamily (oldHosts.map some) point25 cl.point (by simp [hh25, hp25])
        (by rw [hp, hp25]; norm_num) hn) (by norm_num) m
  refine ((packGNSpec (T := 0) hst hcard R eqHost (by norm_num) (g := gC3) (by norm_num)
      errG_c3 cl.point [] (cl.value + iotaSB h 1 cl + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      simpa only [m, ar.toMixRider.eq_nil, mul_assoc] using hv), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hvh := hvp.trans hh.symm
  let pt41 := point25 ++ vp.2
  have hpt41 : pt41.length = 41 := by simp [pt41, hp25, hvp]
  let host := fun q pre ↦ FXB5 (states q) h cl.weights vp.2 pre
  let hostZero := fun q pre ↦ host q pre + mu * rd.zPl tau vp.2 q pre
  have hostZeroF := ((FXB5_plainFamily h cl.weights states vp.2).le (by norm_num : 5 ≤ 9)).addMul
    (rd.zPl_plainFamily tau vp.2 htau) le_rfl le_rfl mu
  have pairF := (hostZeroF.le (by norm_num : 2 ≤ 5)).addMul
    (ar.toMixRider.plainFamily ms41 pt41 2 (hm41.trans hpt41.symm) (by rw [hpt41]))
    (by norm_num) le_rfl m
  refine ((sumcheckGSpec (T := 0) hst hcard R pairF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, FXB5_nil, List.nil_append, FPB_full _ _ _ _ _ hs.1 hvh,
        rd.zEq_bridge cl.point tau vp.2 hp htau hvp q, ar.toMixRider.pl_nil,
        ar.toMixRider.eq_full _ _ _ q (hvp.trans hp.symm)]
      simp [ms41, pt41], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun two ↦ ?_
  by_cases h2 : two.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h2 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt43 := pt41 ++ two.1
  have hpt43 : pt43.length = 43 := by simp [pt43, hpt41, h2]
  let leaf := fun q ↦ ar.leaf q ms43 pt43
  refine ((accEndSpecA (T := 0) hst hcard ar rfl rfl m ms43 pt43 hm43 hpt43 two.2
      (fun q ↦ hostZero q two.1) R εS_lt_one (grp_le (by unfold grpEps epsS; norm_num)) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.nil_append, h2, List.replicate_succ, List.replicate_zero] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun ae ↦ ?_
  by_cases hz3 : ae.2.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have threeF := (hostZeroF.shift two.1).addMul (Tree.pl_plainFamily leaf 3 ae.2.1)
    le_rfl (by omega) ae.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R threeF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 3 [] ae.1 (by simp [h2])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz3] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun three ↦ ?_
  by_cases h3 : three.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let five := two.1 ++ three.1
  let xs := vp.2 ++ five
  have h5 : five.length = 5 := by simp [five, h2, h3]
  have hxs : xs.length = 21 := by simp [xs, hvp, h5]
  let tr := fun q ↦ ae.2.2 * Tree.pl leaf 3 ae.2.1 q three.1
  refine ((e2ReadsSpec (T := 0) hst (fun q ↦ three.2 = hostZero q five + tr q ∧ R q) zero_le 2).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc : abc.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let removed := three.2 + mu * (eqEvalF tau five * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0))
  refine ((batch3Spec (T := 0) hst hcard (g := gC2) (by norm_num) abc habc
      (fun q ↦ rd.vals q xs) (fun q ↦ rd.vlen q _) (fun q ↦ removed = host q five + tr q ∧ R q)
      errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, heq, hr⟩ ↦ ⟨by
      dsimp only [hostZero]
      rw [rd.zPl_full tau vp.2 five htau hvp h5 q, ← hv]
      unfold removed at heq
      rw [split_add heq.symm]
      unfold Ty.zfinE
      ring, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun gamma ↦ ?_
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) removed
      (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
      (fun q ↦ host q five + tr q) (fun q ↦ rd.wPl gamma xs q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hwire, hr⟩ ↦ ⟨by rw [← rd.wPl_nil gamma _ hxs q]; exact hwire, hc, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wireMul ↦ ?_
  let combined := removed + wireMul * (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
  let rest := fun q ↦ host q five + wireMul * rd.wPl gamma xs q []
  refine ((treeEndSpec (T := 0) hst hcard ae.2.2 ae.2.1 three.1 combined leaf 3 h3 rest R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      change combined = _; rw [hv]; ring), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun te ↦ ?_
  by_cases hz4 : te.2.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have fourF := ((((FXB5_plainFamily h cl.weights states vp.2).shift five).le (N' := 4) (by omega)).addMul
    (rd.wPl_plainFamily gamma xs) (by norm_num) (by norm_num) wireMul).addMul
    (Tree.pl_plainFamily leaf 4 te.2.1) le_rfl le_rfl te.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R fourF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 4 [] te.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz4] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun four ↦ ?_
  by_cases h4 : four.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all := five ++ four.1
  have h9 : all.length = 9 := by simp [all, h5, h4]
  let wire := fun q ↦ wireMul * rd.wPl gamma xs q four.1
  let carried := fun q ↦ wire q + te.2.2 * Tree.pl leaf 4 te.2.1 q four.1
  refine ((tailSpecR (T := 0) hst hcard R states carried h (fun x ↦ WtF5 cl.weights x all)
      vp.2 hvh (all, four.2) errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simp only [List.nil_append]; change four.2 = FXB5 (states q) h cl.weights vp.2 all + _ + _
      rw [hv, FXB5_full _ _ _ _ _ h9, phiB5]; exact (add_assoc _ _ _).symm, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
  by_cases hshape : ClaimShapeB h tail.1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hshape hd.2.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((treeEndSpec (T := T) hst hcard te.2.2 te.2.1 four.1 tail.2 leaf 4 h4 wire
    (fun q ↦ ClaimTrueB (states q) h tail.1 ∧ R q) ht).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hk, hc, hr⟩ ↦ ⟨hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tb ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hn, by assumption, hxs, h4, hd.1, hpt43,
    Doomed.mono hd.2 fun q ⟨hk, hc, hr⟩ ↦ ⟨hc, hk, hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six
