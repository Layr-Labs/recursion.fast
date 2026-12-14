-- CryptoOps H19 specialization of ArthurOstapenko #229 R15Pick.
-- The deployed #229 subfield descent using the H19 selector and both H19 children.
import R15Projected
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Lvm6.H19.Linked
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem wf_projectedReadMIR
  noLoop_projectedReadMIR outs_projectedReadMIR hasOut_projectedReadMIR cost_projectedReadMIR
  size_projectedReadMIR logicalAnswer ledger_slack)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 schemeU scheme3 schemeBU ΦU K0 K1 K3 V3_off V3_v2 V3_on Ex3_off Ex3_on
  K3_ext_off K1_B SIU ExtU G6_of_ExtU accA exA Ex_hdrU hdrKey6_of_ExU shOf_take
  isBH isB isBH_take Rel_mono3 DD VScU3_not_isB VScU3_isB VSc6_isF VScU_not_isF refA
  esc_of_forall commitsIn_of_follows)
open scoped NNReal ENNReal

private theorem run_levels (input : Array Word) (levels : ℕ → LevelX) (finish : XIR) (initial : St) :
    semXIR input (Lvm6.Subfield32.Desc.descX6 levels finish) initial =
      semXIR input finish (Lvm6.Subfield32.XGB.lvRun input levels initial 3) := by
  rw [Lvm6.Subfield32.Desc.descX6, semXIR_seq, semXIR_seq, semXIR_seq,
    Lvm6.Subfield32.XGB.lvRun, Lvm6.Subfield32.XGB.lvRun, Lvm6.Subfield32.XGB.lvRun, Lvm6.Subfield32.XGB.lvRun]

theorem descended (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExT (schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Lvm6.Subfield32.Deployed.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h) :
    Inv (beforeOut (extractorInput c π L)).M ∧
      (beforeOut (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (beforeOut (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨f3, fo, hRows, hSeg, hsz⟩ := represented Φ vk P₂' ok₂' hF hQ hE hπ hexp hM hDom hBad
  obtain ⟨hc, hcm, hfor⟩ := front_histBT Φ vk P₂' ok₂' hF hQ hE
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor h1
  rw [hN] at hs
  rw [before_eq]
  generalize filled c π L = st at f3 fo hRows hSeg hsz ⊢
  have hMach := Lvm6.Subfield32.XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK st f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 100 XGB.bDep _ cl hma _ _ hs hMach
  rw [Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩, Lvm6.Subfield32.Desc.descB, run_levels]
  exact Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fo)
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)

theorem joined_terminal (prog : Wide.Family24) (other : Outside)
    (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExT (schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Lvm6.Subfield32.Deployed.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h)
    (hS : isS π = true) (z : Hdr) (hT : HdrTapeC (extractorInput c π L).toArray z) :
    joined prog other c π L = some (terminalWit z (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hi,ho,hh⟩ := descended Φ vk P₂' ok₂' hF hQ hE hπ hexp hM hDom hBad hp hma ht hgw
  exact terminal_tape prog other _ z hT hS hπ hDom hi ho hh
#print axioms descended
#print axioms joined_terminal
end Lvm6.H19.Linked
