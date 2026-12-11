-- New for H6 (shape B, helper L1f): L1's obligations `ObligL1 hB VSB vk` for the final shape-B decision `VSB`, and
-- with L2's `certifiedFinal` the certificate of the final submission (P17 + B) at `VSB` (`hBoff`, `hqB`).
import Lvm6VBKExt

/-!
# `ObligL1` and the final certificate

* **`obligL1 hB vk : ObligL1 hB VSB vk`** (`P₂`, `ok₂ vk`, `KB hB vk`).
* **`certifiedFinalB`**: `certifiedFinal VSB hBoff hqB obligL1`.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-- `QLen tPB` at every statement, packaged (a structure, so elaborating it never telescopes into the program). -/
structure QLenAll (P : List UInt8 → VerifierProgram Bool) : Prop where
  q : ∀ x, QLen XB.tPB (P x)

/-- `progB_qlen` packaged (L1e's proof, re-run: applying `progB_qlen` at a program makes the elaborator reduce the
program). -/
theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (ProgB.progB iB tyC) := ⟨fun x => by
  unfold ProgB.progB ProgB.restB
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

/-- **L1's obligations for any program** with shape B's specification, following B's operations with `tPB`
openings, that `VSB` refines (stated for a program variable: see `KBg`). -/
theorem obligL1G (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLenAll P)
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (hR : ∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P (ok₂ vk)).V c π).runLog L = some true) :
    ObligL1 hB VSB vk := by
  refine ⟨P, ok₂ vk, KBg P SI hF hB vk, ?_, ?_, fun _ _ _ => rfl, fun x _ => ⟨hF x, hQ.q x⟩,
    fun _ _ hok => (hdrB_of_ok hok).2.2.2.1, hR,
    fun L c π x h _ hb _ hμ hacc hE => ext_of_availG P SI hF hB vk L c π x h hb hμ hacc hE⟩
  · show (0 : ℝ≥0) ≤ _
    exact zero_le
  · have e : (KBg P SI hF hB vk).εB = εI6 + εL6 := rfl
    rw [e, K0_εB_eq]

/-- **L1's obligations for shape B** (`P₂`, `ok₂ vk`, `KB hB vk`). -/
theorem obligL1 (hB : V.staticOk6 V.base6 = true) (vk : Digest) : ObligL1 hB VSB vk :=
  obligL1G P₂ (SIB hB) followsP₂ qlenAll_P₂ hB vk (refB (ΦU hB) vk)

/-- **The final submission (P17 + B) is certified** at the shape-B decision `VSB` (`= bOneB VSBfastB`). -/
theorem certifiedFinalB :
    CertificateR XB.declared6B (XB.submissionOfB (VScU3 VSB)
      (XB.EXU3 (accV (VScU3 VSB)) DD (X.decGOf X.frontIRG XG.descG) (XB.decBOf XB.frontIRB XB.descBc))
      (XB.extXU3 DD (X.decGOf X.frontIRG XG.descG) (XB.decBOf XB.frontIRB XB.descBc))) :=
  certifiedFinal VSB hBoff hqB obligL1

end Lvm6.VB
