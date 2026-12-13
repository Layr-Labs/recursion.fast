import Subfield32Good
import DPackBOpen
import Lvm6WOBGW

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner VerifierProgram
open scoped ENNReal

def Sem (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (l : List Ev) : Prop :=
  ∃ r l₀ l₁, l=l₀++l₁ ∧ (roundP chalE2Q 11).after l₀=some (.ret r) ∧
    Good (cs.take 1) (Lvm6.Subfield32.Deployed.w₀B cl).2 cl.2 r.u₀ r.α ∧
    OpenSem Lvm6.Subfield32.Deployed.WtE chalE2Q shortLad (nextW cl r) (nextC cl r) A cs l₁

def GWB (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N, (commits (h.take N)).length=1 ∧ (program cl).after (h.drop N)=some (.ret true) ∧
    Sem cl (commits h) (h.drop N)

theorem openGood (cl : StackClaim6) : Nonempty (Spec (program cl) (fun h ↦ (commits h).length=1)
    (fun b h ↦ b=true → GWB cl h) Lvm6.Subfield32.Deployed.εW 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hsem : Spec (program cl) (fun h ↦ (commits h).length=1 ∧ h.length=N)
      (fun b h ↦ b=true → Sem cl (commits h) (h.drop N)) Lvm6.Subfield32.Deployed.εW 0 0 := by
    unfold program
    refine ((roundSpec (fun cs ↦ cs.length=1) (Lvm6.Subfield32.Deployed.w₀B cl).2 cl.2).runRec N).bind' fun r ↦ Spec.atLen fun M ↦ ?_
    let J (h : List Ev) := 1≤(commits h).length ∧ Good ((commits h).take 1) (Lvm6.Subfield32.Deployed.w₀B cl).2 cl.2 r.u₀ r.α ∧
      RunAt (roundP chalE2Q 11) N M r h
    have hJ (h l : List Ev) (hp : J h) : J (h++l) := by
      refine ⟨le_commits_append hp.1 l,?_,hp.2.2.append l⟩
      rw [take_commits_append hp.1 l]
      exact hp.2.1
    refine ((ladSpecUB shortLad A shortOK (nextW cl r) (nextC cl r) M).frameAll J hJ).mono
      (fun h hp ↦ ?_) (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    · rcases hp with ⟨⟨⟨hc,hg⟩,hr⟩,hm⟩
      refine ⟨⟨hc,hm⟩,hc.ge,?_,?_⟩
      · rw [List.take_of_length_le hc.le]
        exact hg
      · exact hm ▸ hr
    · obtain ⟨he,hg⟩ := hp
      obtain ⟨hs,hr⟩ := split_runs hg.2.2
      exact ⟨r,_,_,hs,hr,hg.2.1,he hb⟩
  have hR : ∀ h₀ l b, ((commits h₀).length=1 ∧ h₀.length=N) →
      (program cl).Reach h₀ l → (program cl).after l=some (.ret b) →
      (program cl).after ((h₀++l).drop N)=some (.ret b) ∧ (commits ((h₀++l).take N)).length=1 := by
    rintro h₀ l b ⟨hc,rfl⟩ _ ha
    simpa using And.intro ha hc
  exact (hsem.traceAnd (fun b h ↦ (program cl).after (h.drop N)=some (.ret b) ∧ (commits (h.take N)).length=1) hR).mono (fun _ hp ↦ hp)
    (fun b h hp hb ↦ ⟨N,hp.2.2,hb ▸ hp.2.1,hp.1 hb⟩) le_rfl le_rfl le_rfl

theorem follows (cl : StackClaim6) : Follows (program cl) Lvm6.Subfield32.Deployed.opsDB :=
  Follows.bind' (o₁ := roundOps) (follows_roundP 11) fun _ ↦
    Lvm6.Subfield32.Deployed.follows_ladPB_mid mid _ _ (fun _ _ ↦ Lvm6.Subfield32.Deployed.follows_ladPB_mid Lvm6.Subfield32.Deployed.midB1 _ _ (fun _ _ ↦
      Lvm6.Subfield32.Deployed.follows_ladPB_finB _ _) _ _) _ _

end Lvm6.Subfield32.Deployed.PackB
