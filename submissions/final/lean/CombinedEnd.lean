import Lvm6VBK
import Lvm6VBFin
import CombinedFollow
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Snd
open Lvm6.VB RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped NNReal ENNReal
noncomputable def P₂ : List UInt8 → VerifierProgram Bool :=
  SpecB.progB V.iBdep (tyB V.iBdep)
noncomputable def SIB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    Spec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (Lvm6.Subfield32.Snd.specB V.iBdep x (staticB hB x)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

theorem followsP₂ (x : List UInt8) : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) :=
  Lvm6.Subfield32.Snd.progB_follows V.iBdep (Lvm6.Subfield32.Snd.tyB V.iBdep) x

theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (Lvm6.Subfield32.SpecB.progB iB tyC) := ⟨fun x => by
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hc := Lvm6.Subfield32.Snd.qlen_commitB
  have hs := Lvm6.Subfield32.Snd.qlen_spongeB
  have ht := Lvm6.Subfield32.Snd.qlen_typedB
  have hr := Lvm6.Subfield32.Snd.qlen_ringB
  have hw := Lvm6.Subfield32.Snd.qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (Lvm6.Subfield32.Snd.qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (Lvm6.Subfield32.Snd.qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _⟩

theorem qlenAll_P₂ : QLenAll P₂ := qlenAll_progB V.iBdep (Lvm6.Subfield32.Snd.tyB V.iBdep)

end Lvm6.Subfield32.Snd
