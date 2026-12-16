import FocusProof
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.FS.Scheme
open scoped NNReal
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
noncomputable def extract (vk c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if hb : V.guard6 = true then
    if hg : Lvm6.Leaf.Asm.guardLeaf = true then transcriptExtractor hb hg vk c π L else none
  else none

theorem knowledge_sound (vk : Digest) :
    KS (Rel (accV (Cert.VScU4 verify) vk)) (verify vk) (extract vk)
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  by_cases onB : V.guard6 = true ∧ Lvm6.Leaf.Asm.guardLeaf = true
  · have eq : extract vk = transcriptExtractor onB.1 onB.2 vk := by
      funext c π L
      unfold extract
      rw [dite_eq_left onB.1,dite_eq_left onB.2]
    rw [eq]
    exact sound_on onB.1 onB.2 vk
  have off : V.flagB ≠ true := fun h => onB ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1)
  have none (c π L) : (verify vk c π).runLog L ≠ some true := by
    simp [verify,off,OProg.runLog]
  refine ⟨fun H => queries_VSBcompact H vk,fun A Q hA hQ => ?_⟩
  let s : KState (Rel (accV (Cert.VScU4 verify) vk)) (verify vk) (extract vk) ((2 : ℝ≥0)⁻¹ ^ 128) :=
    { μ := fun _ => 0
      empty := rfl
      step := by intros; simp
      final := by intros; exact False.elim (none _ _ _ (by assumption)) }
  rw [← Nat.cast_add]
  apply PaperTheorem.prob_le_of_pot s
  · exact fun x L hw _ => False.elim (none _ _ _ hw.1)
  · intro H
    rw [OProg.queries_bind,OProg.queries_bind,List.length_append,List.length_append]
    simp only [OProg.queries,List.length_nil,add_zero]
    exact Nat.add_le_add (hA H) (queries_VSBcompact H vk _ _)
  · exact hQ
#print axioms knowledge_sound
end Lvm6.FocusWire
