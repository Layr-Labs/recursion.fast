import Terminal180

/- Partial contract reduction for the addressed terminal protocol.
   The knowledge argument for the succinct branch remains a hypothesis.
   The previously verified extractor is a baseline. Its terminal decoder
   still requires a change to handle these addressed logs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace Lvm6.Terminal180
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Multiproof.TruncatedMerkle (logicalAnswer)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3 V3_off V3_on Ex3_off Ex3_on
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext g6_of_avail3 isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal

def proposal : Submission :=
  { XB.submissionOfB (VScU3 terminal)
      (EXU2C (accV (VScU3 terminal)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) with
    V := VTw.VwithS (VScU3 terminal) }

theorem proposal_eq :
    Lvm6.Terminal180.proposal = XB.submissionOfB (VScU3 terminal)
      (EXU2C (accV (VScU3 terminal)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) := by
  simp only [Lvm6.Terminal180.proposal, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

/-- The missing ROM knowledge proof, including successful extraction on
    accepted succinct traces. This proposition is unproved. -/
def OpenSoundness : Prop :=
  ∀ vk, SSound (VScU3 terminal)
    (EXU2C (accV (VScU3 terminal)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) vk

theorem conditional (hS : OpenSoundness) : CertificateR XB.declared6B proposal := by
  rw [proposal_eq]
  set EX := EXU2C (accV (VScU3 terminal)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  set extX := extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 terminal vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 terminal queries_terminal H vk c π
  have hc : Computes extX EX XB.fuel6B := Lvm6.CombinedCert.computesU2C (accV (VScU3 terminal))
  have hsz : extX.body.size ≤ progCap := Lvm6.CombinedCert.sizeU2C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU2C _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · exact ks_subWith (VScU3 terminal) EX extX hq hEW vk (hS vk)
  · rw [show (XB.submissionOfB (VScU3 terminal) EX extX).δ = 0 from
      submissionOf_δ (VScU3 terminal) EX extX]
    exact complete (VScU3 terminal) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 terminal) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU3 terminal) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 terminal) EX extX).δ = 0 from
        submissionOf_δ (VScU3 terminal) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega


#print axioms conditional
end Lvm6.Terminal180
