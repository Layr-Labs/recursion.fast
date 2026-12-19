import SixCheckpointExit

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
