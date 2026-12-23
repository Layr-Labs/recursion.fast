import FourCheckpointTail

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal

structure Start where
  row : List E2
  seg : List E2
  lane : List E2

def Start.point (s : Start) := s.row ++ s.seg
def Start.mask (s : Start) : List E2 := Six.rhoPowF ++ s.lane.drop 2
def Start.weights (s : Start) := firstWeightsF s.lane

def Start.Shape (s : Start) : Prop :=
  s.row.length = 13 ∧ s.seg.length = 3 ∧ s.lane.length = 5 ∧
  s.point.length = 16 ∧ s.mask.length = 9 ∧ ne01 s.point ∧ ne01 s.mask

def starter : VerifierProgram Start := do
  let (r, sl) ← head
  let s : Start := ⟨r, sl.take 3, sl.drop 3⟩
  VerifierProgram.require (ne01 s.point ∧ ne01 s.mask)
  pure s

/-- All logical reads, including yOfB, use this same restored physical table. -/
def logicalStack (physical : Stack) : Stack := (Dup.dupS physical) ∘ childAddr

noncomputable def Start.holds (s : Start) (physical : Stack) : Prop :=
  let q := logicalStack physical
  let states := fun back m x ↦ sbit (middle back 13 q (yOfB q) m x)
  Six.claimSumB (states false) 13 s.point s.weights +
    Six.claimSumB (states true) 13 s.point s.weights = 0

open Classical in
noncomputable def starterSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) :
    Spec starter (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q))
      (yOfB (logicalStack (stk q))) ∧ R q))
      (fun s hist ↦ s.Shape ∧ Doomed C (fun q ↦ s.holds (stk q) ∧ R q) hist) εS 0 0 := by
  let c := fun q ↦ logicalStack (stk q)
  unfold starter
  refine (headSpec hst hcard R c (fun q ↦ yOfB (c q))).bind' fun (r,sl) ↦ ?_
  let s : Start := ⟨r,sl.take 3,sl.drop 3⟩
  by_cases lens : r.length = 13 ∧ sl.length = 8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ lens ⟨hd.1,hd.2.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  have hs : s.seg.length = 3 := by simp [s,lens.2]
  have hl : s.lane.length = 5 := by simp [s,lens.2]
  refine (Spec.require (fun _ hd hg ↦ ⟨?_,Doomed.mono hd.2.2 fun q ⟨hv,hr⟩ ↦ ⟨?_,hr⟩⟩)).bind' fun _ ↦ Spec.ret s
  · exact ⟨lens.1,hs,hl,by simp [Start.point,s,lens.1,lens.2],
      by simp [Start.mask,Six.rhoPowF_length,hl],hg.1,hg.2⟩
  · have eq := starter_eq 13 (middle false 13 (c q) (yOfB (c q)))
        (middle true 13 (c q) (yOfB (c q))) r s.seg s.lane lens.1 hs hl
    have cat : s.seg ++ s.lane = sl := List.take_append_drop _ _
    rw [cat] at eq
    change s.holds (stk q) at hv
    change foldTF (foldTF _ r) sl 0 = 0
    rw [eq]
    dsimp only [Start.holds, Start.weights, Start.point, c, s] at hv ⊢
    exact hv

end Lvm6.KBB.Four
