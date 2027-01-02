import SixCheckpointExitSpec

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
