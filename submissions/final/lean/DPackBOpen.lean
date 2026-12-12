import DPackBGroup

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Polynomial Finset
open scoped ENNReal

noncomputable def nextW (cl : StackClaim6) (r : Rnd E2) : Lvm6.Subfield32.Deployed.WtE.Wt (0+5) :=
  (17,packedWeight (Lvm6.Subfield32.Deployed.w₀B cl).2 r.α)

noncomputable def nextC (cl : StackClaim6) (r : Rnd E2) := cl.2 - conjE r.u₀ + r.α*r.u₀

/-- The actual shape-B verifier program, including the old two-draw frame. -/
noncomputable def program (cl : StackClaim6) : VerifierProgram Bool :=
  roundP chalE2Q 10 >>= fun r ↦ ladPB Lvm6.Subfield32.Deployed.WtE chalE2Q shortLad (nextW cl r) (nextC cl r)

theorem decode_ball {P : Tup E2 5} {cs : List (ℕ × ℕ × Word)} (hP : P ∈ cand cs) :
    unpack P ∈ tupleList dom (raw cs) (1061674-6) d := by
  obtain ⟨hdeg,hag⟩ := (mem_tupleList _ _ _ _ _).mp hP
  apply (mem_tupleList _ _ _ _ _).mpr
  refine ⟨deg_unpack hdeg, ?_⟩
  rw [agree_unpack]
  exact le_trans (by decide : 1061674-6 ≤ A-1) hag

/-- Admitted opening at the original soundness-only seam with the original
    K-stack candidate set and multiaffine claim. -/
theorem admitted (cl : StackClaim6) (hma : MA 23 (Lvm6.Subfield32.Deployed.w₀B cl).2) :
    Nonempty (Spec (program cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed Lvm6.Subfield32.Deployed.ballDB (fun q ↦ cl.Holds 23 q) h)
      (fun b _ ↦ b=false) Lvm6.Subfield32.Deployed.εW 0 0) := by
  let J (cs : List (ℕ × ℕ × Word)) := cs.length=1 ∧
    ∀ U ∈ tupleList dom (raw cs) (1061674-6) d, Lvm6.Subfield32.Deployed.denE 17 (Lvm6.Subfield32.Deployed.w₀B cl).2 U ≠ cl.2
  refine ⟨((roundSpec J (Lvm6.Subfield32.Deployed.w₀B cl).2 cl.2).bind' fun r ↦
    (ladSpecB shortLad A shortOK (nextW cl r) (nextC cl r) ⟨rfl,ma_packed hma r.α⟩).mono
      (fun h hG ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hb ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  · refine ⟨hG.1.1,?_⟩
    intro P hdeg hag _ hweight
    have hmem : P ∈ cand (commits h) := (mem_tupleList _ _ _ _ _).mpr ⟨hdeg,le_trans (by decide : A-1≤A) hag⟩
    exact hG.1.2 (unpack P) (decode_ball hmem) (hG.2 P hmem hweight)
  · refine ⟨hb.1,?_⟩
    intro U hU hweight
    obtain ⟨hdeg,hag⟩ := (mem_tupleList _ _ _ _ _).mp hU
    apply hb.2 (Lvm6.Subfield32.Deployed.decDB U)
    · rw [Lvm6.Subfield32.Deployed.ballDB_eq]
      exact ⟨U,hU,rfl⟩
    · exact Lvm6.Subfield32.Deployed.hholdDB cl (commits h) U hdeg hag hweight

end Lvm6.Subfield32.Deployed.PackB
