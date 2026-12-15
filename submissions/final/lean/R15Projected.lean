-- CryptoOps H19 specialization of ArthurOstapenko #229 R15Projected.
-- #229 CompactBCert, adapted for the two-parse R15 selector.
import R15Tape
import Subfield32GlueXBClose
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

def loadedDenseSt (inp : List Word) : St :=
  semXIR inp.toArray beforePass (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz24) (initSt (XB.mem6B + mpwX * inp.length))))
def denseSt (inp : List Word) : St :=
  semXIR inp.toArray frontAllBC (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz24) (initSt (XB.mem6B + mpwX * inp.length))))
def filled (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBC (denseSt (extractorInput c π L))

/-- **A level's column reads keep the dense front**: it lies in `[denseBase, denseBase + denseWordsB)`,
below the level's rows at `wBB i`. -/
private theorem dense_keepBC {i : Nat} {s t : St} {w : Nat → Word}
    (hf : ∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) → rd t.M y = rd s.M y)
    (hi : denseBase + denseWordsB ≤ wBB i) (hD : ∀ j < denseWordsB, rd s.M (denseBase + j) = w j) :
    ∀ j < denseWordsB, rd t.M (denseBase + j) = w j := fun j hj =>
  (hf _ (by unfold regs denseBase; omega) (Or.inl (by omega))).trans (hD j hj)

theorem front_loaded {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map Lvm.Bip.logicalAnswerBip).Nodup)
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (loadedDenseSt (extractorInput c π L)).M ∧ (loadedDenseSt (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (loadedDenseSt (extractorInput c π L)).M (wBB i + occB i * p + t) = (loadedRows i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (loadedDenseSt (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (loadedDenseSt (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (loadedDenseSt (extractorInput c π L)).o = #[] := by
    rw [loadedDenseSt, sem_o _ _ _ hasOut_beforePass, parse_o, parse_o, initSt_o]
  suffices H : Inv (loadedDenseSt (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (loadedDenseSt (extractorInput c π L)).M (wBB i + occB i * p + t) = (loadedRows i L (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (loadedDenseSt (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB,
        rd (loadedDenseSt (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) from
    ⟨H.1, hO, H.2.1, H.2.2.1, H.2.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz24) h0
  have hSz : SizeBC π.size := (sizesBC_ok _ hπ).1
  have hM₀c := inv_sem (extractorInput c π L).toArray (wf_parseIR 0) hM₀a
  have hz₀c : (semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
      (parseIR pz24)
      (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)))).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [loadedDenseSt]
  generalize semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
    (parseIR pz24)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length))) = sP at hM₀c hz₀c ⊢
  obtain ⟨s₀, hM₀, hzz, -, hEqIdx⟩ := selBC_sem (Lvm.Bip.idxIR4T bXB) (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBC
    (fun n hn => sizeBC_lt (sizesBC_ok n hn).1) hπ sP hM₀c
  have hz₀ : s₀.M.size = XB.mem6B + mpwX * (extractorInput c π L).length := hzz.trans hz₀c
  rw [beforePass, semXIR_seq, semXIR_seq, hEqIdx]
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bXB, mpwX]; omega
  let sIdx := semXIR (extractorInput c π L).toArray (Lvm.Bip.idxIR4T bXB (posL π.size)) s₀
  have hM₁ : Inv sIdx.M := inv_sem (extractorInput c π L).toArray (Lvm.Bip.wf_idxIR4T bXB (posL π.size)) hM₀
  have hz₁ : sIdx.M.size = s₀.M.size := size_sem (extractorInput c π L).toArray (Lvm.Bip.idxIR4T bXB (posL π.size)) s₀
  let sRec := semXIR (extractorInput c π L).toArray recoverPrefixB sIdx
  have hMRec : Inv sRec.M := inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : sRec.M.size = s₀.M.size := (size_sem ..).trans hz₁
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₁, hz₀]; unfold denseBase denseWordsB XB.mem6B; omega
  have hrecData : ∀ j < denseWordsB, rd sRec.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hSz.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd sRec.M (bXB + a) = rd sIdx.M (bXB + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXB; omega)
      (Or.inr (by unfold denseBase denseWordsB bXB; omega))
  obtain ⟨sRec', hMRec', hzRec', hFRec', hEqBody⟩ := selBC_sem bodyIRBC (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBC
    (fun n hn => sizeBC_lt (sizesBC_ok n hn).1) hπ sRec hMRec
  have hzRec'0 : sRec'.M.size = s₀.M.size := hzRec'.trans hzRec
  have hrecData' : ∀ j < denseWordsB, rd sRec'.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (hFRec' _ (by unfold regs denseBase; omega)).trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd sRec'.M (bXB + a) = rd sIdx.M (bXB + a) :=
    fun a ha => (hFRec' _ (by unfold regs bXB; omega)).trans (hrecIdx a ha)
  change Inv (semXIR (extractorInput c π L).toArray (selBC bodyIRBC sizesBC) sRec).M ∧ _
  rw [hEqBody, bodyIRBC, readsIRBC]
  repeat rw [semXIR_seq]
  let sRes := semXIR (extractorInput c π L).toArray resetDenseB sRec'
  have hMRes : Inv sRes.M := inv_sem (extractorInput c π L).toArray wf_resetDenseB hMRec'
  have hzRes : sRes.M.size = s₀.M.size := (size_sem ..).trans hzRec'0
  have hScr : DenseScratchZero sRes := resetScratchB _ sRec' hMRec'
  have hresData : ∀ j < denseWordsB, rd sRes.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (resetHeapB _ sRec' _ (by unfold regs denseBase; omega)).trans (hrecData' j hj)
  have hresIdx : ∀ a < L.length, rd sRes.M (bXB + a) = rd sIdx.M (bXB + a) := fun a ha =>
    (resetHeapB _ sRec' _ (by unfold regs bXB; omega)).trans (hrecIdx' a ha)
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hSz hM hq ht hS sRes hMRes hScr
    (by rw [hzRes, hz₀]; simp only [chEnd, XB.mem6B]; omega) hresData
  let s₂ := semXIR (extractorInput c π L).toArray (chainBC (posL π.size)) sRes
  have hM₂ : Inv s₂.M := inv_sem (extractorInput c π L).toArray (wf_chainBC _) hMRes
  have hz₂ : s₂.M.size = s₀.M.size := (size_sem ..).trans hzRes
  have hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) = rd sIdx.M (bXB + a) := fun a ha =>
    (cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))).trans (hresIdx a ha)
  have hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0 := fun j hj =>
    (cK _ (by unfold regs denseBase; omega) (Or.inr (by unfold chEnd denseBase; omega))).trans (hresData j hj)
  change Inv (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 2)
      (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 1)
        (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 0) s₂))).M ∧ _
  obtain ⟨a0, f0, x0, m0, z0⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂ hD₂
  have hDt0 := dense_keepBC f0 (by decide) hD₂
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 0) s₂ = t0
    at a0 f0 x0 m0 z0 hDt0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0 hDt0
  have hDt1 := dense_keepBC f1 (by decide) hDt0
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 1) t0 = t1
    at a1 f1 x1 m1 z1 hDt1 ⊢
  obtain ⟨a2, f2, -, m2, -⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1 hDt1
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 2) t1 = t2
    at a2 f2 m2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wBB 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wBB 2 → rd t2.M y = rd t1.M y := fun y hy hy' => f2 y hy (Or.inl hy')
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_, fun j hj => ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wBB i + occB i * p + t < wBB k := by
      intro k hik hk
      have hpt : occB i * p + t < occB i * 2 ^ htB i := by
        calc occB i * p + t < occB i * p + occB i := by omega
          _ = occB i * (p + 1) := by ring
          _ ≤ occB i * 2 ^ htB i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [wBB, occB, htB] at hpt ⊢ <;> omega
    have hr : regs ≤ wBB i + occB i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [wBB, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hn := chainOKB.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wBB 0 := by simp only [ansB, wBB]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm
  · have hy : denseBase + j < wBB 0 := by
      simp only [denseBase, denseWordsB, wBB] at hj ⊢; omega
    have hr : regs ≤ denseBase + j := by unfold regs denseBase; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact hD₂ j hj

private theorem denseSt_eq (inp : List Word) :
    denseSt inp = semXIR inp.toArray Lvm6.Leaf.pass (loadedDenseSt inp) := by
  unfold denseSt frontAllBC
  rw [semXIR_seq]
  apply congrArg (semXIR inp.toArray Lvm6.Leaf.pass)
  rfl

theorem front_actual {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map Lvm.Bip.logicalAnswerBip).Nodup)
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (denseSt (extractorInput c π L)).M ∧ (denseSt (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (denseSt (extractorInput c π L)).M (wBB i + occB i * p + t) = (rowsBBip i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (denseSt (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (denseSt (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  obtain ⟨v, ho, rows, ans, dense⟩ := front_loaded (c := c) hlabels hπ hexp hM hq ht hS
  have hsz : Lvm6.Leaf.base + 46 * Lvm6.Leaf.count ≤ (loadedDenseSt (extractorInput c π L)).M.size := by
    simp only [loadedDenseSt, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B,
      Lvm6.Leaf.base, Lvm6.Leaf.count]
    omega
  rw [denseSt_eq]
  generalize loadedDenseSt (extractorInput c π L) = s at v ho rows ans dense hsz ⊢
  let inp := extractorInput c π L
  let bs := fun p => (Lvm.Bip.projectedReadBip 23 L (XB.capB raw 0) p).getD []
  have hrow : ∀ p < Lvm6.Leaf.count, ∀ j < 30, rd s.M (Lvm6.Leaf.base + 46*p+j) = (packBytes (bs p)).getD j 0 := by
    intro p hp j hj
    have h := rows 0 (by decide) p hp j (by change j < 46; omega)
    simp only [loadedRows, Lvm.Bip.projectedRowBip, List.replicate_zero, List.nil_append,
      Nat.mod_eq_of_lt (show p < 2 ^ htB 0 from hp), row_packed _ _ _ (show j < occB 0 by change j < 46; omega)] at h
    apply word_inj
    simp only [rdK, htB, occB, wBB, XB.lvB, Nat.sub_zero] at h
    exact h
  obtain ⟨inv, -, -, -, rr, ff⟩ := Lvm6.Leaf.pass_sem inp.toArray s v bs hsz hrow
  have ho' : (semXIR inp.toArray Lvm6.Leaf.pass s).o = #[] := (sem_o _ _ _ Lvm6.Leaf.checked.2.2.1).trans ho
  generalize semXIR inp.toArray Lvm6.Leaf.pass s = sPass at inv rr ff ho' ⊢
  refine ⟨inv, ho', fun i hi p hp t htt => ?_,
    fun p hp a ha m hm => ?_, fun j hj => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hexp368 : ∀ (q : Nat) (b : Bytes), Lvm.Bip.leafRead 368 q b = wordsBytes (Lvm6.Leaf.recover q b) := by
        intro q b; simp only [Lvm.Bip.leafRead, Lvm6.Leaf.expand, ite_true]
      rw [rowsBBip]
      simp only [rdK, wBB, occB, htB, XB.lvB, Nat.sub_zero, show 8 * 46 = 368 from rfl]
      rw [hexp368]
      change wK (rd sPass.M (Lvm6.Leaf.base + 46 * p + t)) =
        (xRowOf decLE 46 (wordsBytes (Lvm6.Leaf.recover (p % 2 ^ 23) (bs (p % 2 ^ 23))))).getD t 0
      rw [rr p hp t htt, Nat.mod_eq_of_lt (show p < 2^23 from hp), row_packed 46 t _ htt, packBytes_wordsBytes]
    · rw [rdK, ff _ (by simp [wBB]; omega) (Or.inr (by simp only [Lvm6.Leaf.base, Lvm6.Leaf.count, wBB]; omega))]
      simpa only [inp, rdK, rowsBBip, loadedRows, Lvm.Bip.leafRead, occB, Lvm.Bip.projectedRowBip,
        List.replicate_zero, List.nil_append, show ¬ 8 * 32 = 368 by decide, ite_false] using rows 1 (by decide) p hp t htt
    · rw [rdK, ff _ (by simp [wBB]; omega) (Or.inr (by simp only [Lvm6.Leaf.base, Lvm6.Leaf.count, wBB]; omega))]
      simpa only [inp, rdK, rowsBBip, loadedRows, Lvm.Bip.leafRead, occB, Lvm.Bip.projectedRowBip,
        List.replicate_zero, List.nil_append, show ¬ 8 * 64 = 368 by decide, ite_false] using rows 2 (by decide) p hp t htt
  · have hn := chainOKB.2.1
    rw [ff _ (by unfold ansB; omega) (Or.inl (by unfold ansB Lvm6.Leaf.base; omega))]
    exact ans p hp a ha m hm
  · rw [ff _ (by unfold denseBase; omega) (Or.inl (by unfold denseBase Lvm6.Leaf.base; unfold denseWordsB at hj; omega))]
    exact dense j hj

theorem represented (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : Lvm.Bip.ExBip (schemeBU Φ vk P₂' ok₂') (fun _ => .bip224) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ Lvm.Bip.BadBip L) :
    Inv (filled c π L).M ∧ (filled c π L).o = #[] ∧
    RowsDB (filled c π L).M h ∧ Lvm6.Subfield32.XB.FrontSegB (filled c π L).M h ∧ 2^32 ≤ (filled c π L).M.size := by
  have hFull : ¬ Lvm.FS.Bad L := fun h => hBad (Or.inl h)
  have hNodup : (L.map Lvm.Bip.logicalAnswerBip).Nodup := Lvm.Bip.nodup_logicalBip_of_not_badBip hBad
  obtain ⟨hc, hcm, hfor⟩ := front_histBBip Φ vk P₂' ok₂' (Lvm.Bip.nodup_snd_of_not_badBip hBad) hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_actual (c := c) hNodup hπ hexp hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hFull)
  have hszF : 67108864 ≤ (denseSt (extractorInput c π L)).M.size := by
    rw [denseSt, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [XB.mem6B]; omega
  have hnodup : (fillTabBC.map fun e => e.2.2).Nodup := by
    rw [fillTabBC_facts.2.1]; exact fill_okB.2.1
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabBC _ m1 hszF
    fillTabBC_facts.1 hnodup
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBC.map fun e => e.2.2 := fun hy => by
    rw [fillTabBC_facts.2.1]; exact XB.notin_dstsB hy
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (filled c π L).M y = rd (denseSt (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (hnotin hy')
  have hRows : RowsDB (filled c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBBip i L (XB.capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (denseSt (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : Lvm6.Subfield32.XB.FrontSegB (filled c π L).M h :=
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)
  have hsz : 2 ^ 32 ≤ (filled c π L).M.size := by
    simp only [filled, denseSt, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  exact ⟨f3, f4.trans m2, hRows, hSeg, hsz⟩

theorem before_eq (c : Digest) (π : Proof) (L : Log) :
    beforeOut (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (Lvm6.Subfield32.Desc.descB FDep) (filled c π L) := by
  rw [beforeOut, R15.downward, Lvm6.Subfield32.Desc.descBcC, semXIR_seq]
  rfl

#print axioms front_actual
#print axioms represented
#print axioms before_eq
end Lvm6.H19.Linked
