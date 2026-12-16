-- Focus fast prefix and log recovery, adapted from ArthurOstapenko bdf611d.
import FocusReplay
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6 Lvm6.V
open Lvm6.XB (bXB)
def prefixChain : XIR := .seq recoverPrefixB (.seq dynPLIR (.seq resetDenseB chainBCDyn))
theorem accept_chain (vk c : Digest) (π : Proof) (L : Log)
    (hacc : (verify vk c π).runLog L = some true)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hS : ¬ StateHit L) (sIdx : Lvm.X.St) (hM₁ : Inv sIdx.M)
    (hz₀ : sIdx.M.size = XB.mem6B + mpwX * (extractorInput c π L).length) :
    ∃ front raw : Proof, expandFront π = some front ∧ FrontMatches front raw ∧
      (VS6MBip Cert.magicB (toVB focusShape) arithmetic vk c raw).runLog L = some true ∧
      (∀ p < nChB, ∀ a, fmAns (fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (semXIR (extractorInput c π L).toArray prefixChain sIdx).M (ansB + 4*p+m) =
          (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray prefixChain sIdx).M (denseBase+j) =
        (packBytes front.data.toList).getD j 0) := by
  obtain ⟨hsize,front,raw,hexp,_,_,_,hM,hraw⟩ := focus_replays L vk c π hacc
  unfold isSizeBC at hsize
  have hSz : SizeBC π.size := by unfold SizeBC; exact of_decide_eq_true hsize
  refine ⟨front,raw,hexp,hM,hraw,?_⟩
  have hπ64 : π.size + 7 < 2^64 := by
    have := hSz.2
    unfold pzBC shortFrontBytes payloadBytes at this
    omega
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  simp only [prefixChain, semXIR_seq]
  have hMRec : Inv (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M :=
    inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M.size = sIdx.M.size :=
    size_sem ..
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₀]; unfold denseBase denseWordsB XB.mem6B; omega
  have hrecData : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hSz.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXB; omega)
      (Or.inr (by unfold denseBase denseWordsB bXB; omega))
  generalize semXIR (extractorInput c π L).toArray recoverPrefixB sIdx = sRec
    at hMRec hzRec hrecData hrecIdx ⊢
  have hpLRoom2 : pLSlot < sRec.M.size := by rw [hzRec, hz₀]; unfold pLSlot denseBase XB.mem6B; omega
  obtain ⟨hMRec', hzRec', -, hPLRec'⟩ := dynPLIR_sem (extractorInput c π L).toArray sRec hMRec hpLRoom2 hπ64 h4
  have hzRec'0 : (semXIR (extractorInput c π L).toArray dynPLIR sRec).M.size = sIdx.M.size := hzRec'.trans hzRec
  have hPLRec'v : rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M pLSlot = toWord (posL π.size) := by
    simpa using hPLRec' pLSlot (by decide)
  have hrecData' : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => by
      have hf := hPLRec' (denseBase + j) (by unfold regs denseBase; omega)
      rw [ite_eq_right (by unfold pLSlot denseBase; omega)] at hf
      exact hf.trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (bXB + a) =
      rd sIdx.M (bXB + a) :=
    fun a ha => by
      have hf := hPLRec' (bXB + a) (by unfold regs bXB; omega)
      rw [ite_eq_right (by unfold pLSlot denseBase bXB; omega)] at hf
      exact hf.trans (hrecIdx a ha)
  generalize semXIR (extractorInput c π L).toArray dynPLIR sRec = sRec'
    at hMRec' hzRec'0 hPLRec'v hrecData' hrecIdx' ⊢
  have hMRes : Inv (semXIR (extractorInput c π L).toArray resetDenseB sRec').M :=
    inv_sem (extractorInput c π L).toArray wf_resetDenseB hMRec'
  have hzRes : (semXIR (extractorInput c π L).toArray resetDenseB sRec').M.size = sIdx.M.size :=
    (size_sem ..).trans hzRec'0
  have hScr : DenseScratchZero (semXIR (extractorInput c π L).toArray resetDenseB sRec') := resetScratchB _ sRec' hMRec'
  have hPLRes : rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M pLSlot = toWord (posL π.size) :=
    (resetHeapB _ sRec' pLSlot (by decide)).trans hPLRec'v
  have hresData : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => (resetHeapB _ sRec' _ (by unfold regs denseBase; omega)).trans (hrecData' j hj)
  have hresIdx : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a ha =>
    (resetHeapB _ sRec' _ (by unfold regs bXB; omega)).trans (hrecIdx' a ha)
  generalize semXIR (extractorInput c π L).toArray resetDenseB sRec' = sRes
    at hMRes hzRes hScr hPLRes hresData hresIdx ⊢
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hSz hM hq ht hS sRes hMRes hScr
    (by rw [hzRes, hz₀]; simp only [chEnd, XB.mem6B]; omega) hPLRes hresData
  exact ⟨cA, fun j hj => (cK (denseBase+j) (by unfold regs denseBase; omega)
    (Or.inr (by unfold chEnd denseBase; omega))).trans (hresData j hj)⟩
#print axioms accept_chain
end Lvm6.FocusWire
