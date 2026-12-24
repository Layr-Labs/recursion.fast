import FourCheckpointSecondRider

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

def thirdLayer (pt : List E2) (initial : E2) (K1 σC : E2) (z5 : List E2) :
    VerifierProgram (PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 pt (initial + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 5 none) >>= fun l5 ↦
  WeightedFamily.treeEndW (ρ2 * σC) z5 l5.1 l5.2 >>= fun te ↦
  sumcheckE2 gC3 te.1 3 (List.replicate 4 none) >>= fun l4 ↦
  pivot true 6 l4.2 >>= fun t ↦
  pure (⟨vp.2,l5.1 ++ l4.1,t⟩, l5.1 ++ l4.1, t.carry, ρ2, te.2.2, te.2.1, l4.1)

open Classical in
/-- The depth-five product-tree claim starts with the wire, and its successor crosses the layer boundary. -/
noncomputable def thirdLayerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (pt : List E2) (hpt : pt.length = 16) (initial : E2) (hostA : β → List E2 → E2)
    (as bs : β → List E2 → Fin 6 → ℕ → E2)
    (eqFamily : EqFamilyF hostA pt 2)
    (bridge : ∀ q p, p.length = 16 → hostA q p = positionFamily (as q p) (bs q p) [])
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 4)
    (leaf : β → ℕ → E2) (z : List E2) (hz : z.length = 5)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG 3 6 + T ≤ εS) :
    Spec (thirdLayer pt initial carry treeMul z)
      (Doomed C (fun q ↦ initial = hostA q [] ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z ∧ R q))
      (fun out hist ↦ out.1.point.length = 16 ∧ out.1.tail.sent.length = 6 ∧ out.1.positions = out.2.1 ∧ out.2.1.length = 9 ∧
        out.2.2.2.2.2.1.length = 6 ∧ out.2.2.2.2.2.2.length = 4 ∧
        Doomed C (fun q ↦ out.1.Holds (as q) (bs q) ∧
          out.2.2.1 = out.2.2.2.1 * wireMul * rd.wPl γ xs q (wirePre ++ out.2.1) +
            out.2.2.2.2.1 * WeightedFamily.treeRound leaf 6 out.2.2.2.2.2.1 q out.2.2.2.2.2.2 ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z
  unfold thirdLayer
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hostWire := (position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  have five := (hostWire.le (by norm_num : 5 ≤ 9)).addMul (treeRound_family leaf 5 z)
    (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R five (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, List.nil_append, bridge q vp.2 hp, treeRound_nil leaf (by norm_num) hz]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let rest := fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((WeightedFamily.treeEndWSpec (T := 0) hst hcard (join * treeMul) z first.1 first.2
    leaf 5 hf rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun split ↦ ?_
  by_cases hz6 : split.2.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz6 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have four := (hostWire.shift first.1).addMul (treeRound_family leaf 6 split.2.1)
    (by norm_num) (by omega) split.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R four (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 4 [] split.1 (by simp [hf])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, treeRound_nil leaf (by norm_num) hz6] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hl : last.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all := first.1 ++ last.1
  have h9 : all.length = 9 := by simp [all, hf, hl]
  let carried := fun q ↦ join * wireMul * rd.wPl γ xs q (wirePre ++ all) +
    split.2.2 * WeightedFamily.treeRound leaf 6 split.2.1 q last.1
  let aa := fun q (i : Fin 6) ↦ aMle (as q vp.2 i) 0 all
  let bb := fun q (i : Fin 6) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotSpec (T := T) hst hcard R true 5 aa bb carried last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [position_full _ _ h9, add_assoc]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp, hd.1, rfl, h9, hz6, hl,
    Doomed.mono hd.2 fun q ⟨hhost,hcarry,hr⟩ ↦ ⟨⟨hcarry,hhost⟩,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four
