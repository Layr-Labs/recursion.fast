import FourCheckpointFirstTables
import SixCheckpointPrograms

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal

structure FirstOut where
  point : List E2
  positions : List E2
  tail : PivotOut
  lam : E2
  scale : E2

def firstLayer (s : Start) (ya yb : E2) : VerifierProgram FirstOut := do
  let lam ← e2Sample gC1
  let scale ← e2Sample gC1
  let v ← packRoundsN gC3 s.point (segmentIota s.point s.weights 3 + scale * (ya + lam * yb))
  let p ← packRoundsN gC3 s.mask v.1
  let t ← pivot true 6 p.1
  pure ⟨v.2, p.2, t, lam, scale⟩

noncomputable def posA (s : Start) (q : Stack) (p z : List E2) (i : Fin 6) : E2 :=
  aMle (maskedPositions (firstAs q p) s.mask i) 0 z

noncomputable def posB (s : Start) (q : Stack) (p z : List E2) (i : Fin 6) : E2 :=
  aMle (firstBs s q p i) 0 z

noncomputable def FirstOut.holds {β : Type} (o : FirstOut) (s : Start) (stk : β → Stack)
    (ar : E2 → AccRider β) (q : β) : Prop :=
  PivotHolds o.tail (posA s (stk q) o.point o.positions) (posB s (stk q) o.point o.positions)
    (o.scale * (ar o.lam).P q (s.point.map some ++ s.mask.map some) (o.point ++ o.positions))

open Classical in
noncomputable def firstLayerSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (SA SB : β → E2)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (s : Start) (hs : s.Shape) (stk : β → Stack) (ya yb : E2) :
    Spec (firstLayer s ya yb)
      (Doomed C (fun q ↦ s.holds (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q))
      (fun o hist ↦ o.point.length = 16 ∧ o.positions.length = 9 ∧ o.tail.sent.length = 6 ∧
        Doomed C (fun q ↦ o.holds s stk ar q ∧ ZeroOnF (rd.δ q) o.point 21 ∧ R q) hist) εS 0 0 := by
  obtain ⟨_,_,_,hp,hm,hpne,hmne⟩ := (show s.Shape from hs)
  unfold firstLayer
  refine ((Six.joinSpecK (T := 0) hst hcard (g := gC1) (by decide) ya yb SA SB
    (fun q ↦ s.holds (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hc,hz,hr⟩ ↦ ⟨hc,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lam ↦ ?_
  refine ((Six.joinSpecK (T := 0) hst hcard (g := gC1) (by decide)
    (segmentIota s.point s.weights 3) (ya + lam * yb)
    (fun q ↦ firstCube s (stk q) []) (fun q ↦ (ar lam).P q [] [])
    (fun q ↦ ZeroOnF (rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr,hz,hR⟩ ↦
      ⟨Six.JoinsTo.of_eq (hr.trans (hstart lam q)), (firstCube_start s (stk q) hp).mp hv.symm, hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun scale ↦ ?_
  refine ((packGNSpecDyn (T := 0) hst hcard R (fun acc q ↦ ZeroOnF (rd.δ q) acc 21)
    ((EqFamilyF.mono (firstCube_family s hp stk) (by decide : 2 ≤ 3)).addMul
      ((ar lam).toMixRider.eqFamily [] [] s.point rfl (by rw [hp]; decide) hpne) (by decide) scale)
    (by decide) (g := gC3) (by decide)
    (fun acc q hacc hn ↦ zeroOn_dyn_escape (by decide) rd.δ 21 (by decide) acc q (by omega) hn)
    errG_c3 s.point [] _ rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hz,hr⟩ ↦
      ⟨Six.JoinsTo.of_eq (by rw [hv, MixRider.eq_nil]),hz,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦ ?_
  by_cases hvp : v.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((packGNSpec (T := 0) hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21 ∧ R q)
    ((EqFamilyF.mono (firstPositions_family s hm stk v.2) (by decide : 2 ≤ 3)).addMul
      ((ar lam).toMixRider.eqFamily (s.point.map some) v.2 s.mask
        (by rw [List.length_map,hp,hvp]) (by rw [hvp,hm]; decide) hmne) (by decide) scale)
    (by decide) (g := gC3) (by decide) errG_c3 s.mask [] v.1 rfl).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hz,hr⟩ ↦ ⟨by
      simp only [MixRider.eq_nil,List.nil_append] at hv ⊢
      rw [List.take_of_length_le (by omega : s.point.length ≤ v.2.length)]
      rw [firstPositions_input s hs (stk q) v.2 hvp] at hv
      exact hv, hz, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  by_cases hpp : p.2.length = 9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hpp (hd.1.trans hm)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((pivotSpec hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21 ∧ R q) true 5
    (fun q ↦ posA s (stk q) v.2 p.2) (fun q ↦ posB s (stk q) v.2 p.2)
    (fun q ↦ scale * (ar lam).P q (s.point.map some ++ s.mask.map some) (v.2 ++ p.2))
    p.1 (pivot_budget (by decide : 6 ≤ 6))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [firstPositions_output s hm _ _ _ hpp,
        (ar lam).toMixRider.eq_full _ _ _ q (hpp.trans hm.symm)]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hvp,hpp,hd.1,hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four
