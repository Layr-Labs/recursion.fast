import Follow26
import Lvm6VBFin
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 150000
namespace Lvm6.Subfield32.Snd.B26
open Lvm6.VB
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (pick6)
open Lvm6.Ty (phiVarsE)
open scoped NNReal ENNReal

noncomputable def P₂ : List UInt8 → VerifierProgram Bool := Lvm6.Subfield32.SpecB.B26.progB V.iBdep (tyB V.iBdep)

noncomputable def SIB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    Spec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h ∧ RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (specB V.iBdep x (staticB hB x)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

theorem followsP₂ (x : List UInt8) : Follows (P₂ x) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) :=
  progB_follows V.iBdep (tyB V.iBdep) x

structure QLenAll (P : List UInt8 → VerifierProgram Bool) : Prop where
  q : ∀ x, QLen tPB (P x)

theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (Lvm6.Subfield32.SpecB.B26.progB iB tyC) := ⟨fun x => by
  unfold Lvm6.Subfield32.SpecB.B26.progB Lvm6.Subfield32.SpecB.B26.restB
  have hc := qlen_commitB
  have hs := qlen_spongeB
  have ht := qlen_typedB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _⟩

theorem qlenAll_P₂ : QLenAll P₂ := qlenAll_progB V.iBdep (tyB V.iBdep)

end Lvm6.Subfield32.Snd.B26
