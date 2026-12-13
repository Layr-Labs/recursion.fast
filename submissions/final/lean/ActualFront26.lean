import Read26
import Challenge26
import Safety26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Multiproof.TruncatedMerkle (hasOut_projectedReadMIR)
def memWide : ℕ := 2 ^ 35
theorem w0 : wBBwide 0 = 134217728 := rfl
theorem w1 : wBBwide 1 = 3221225472 := rfl
theorem w2 : wBBwide 2 = 3758096384 := rfl
theorem height0 : Wide.Priced.ht 0 = 26 := rfl
theorem height1 : Wide.Priced.ht 1 = 23 := rfl
theorem height2 : Wide.Priced.ht 2 = 22 := rfl
def frontStBC (inp : List Word) : St :=
  semXIR inp.toArray frontAllBCwide (semXIR inp.toArray (parseIR 0) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (memWide + mpwX * inp.length)))))

def preOutBC (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (memWide + mpwX * inp.length))))))

def fillStBC (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBCwide (frontStBC (extractorInput c π L))
theorem hasOut_idxIR4 (pL : Nat) : hasOut (idxIR4 bXBwide pL) = false := by
  simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4,
    stepIR, blockIR, cmpIR, cmpWord, aposIR, readAt, hasOut]
  rfl

theorem hasOut_bodyIRBC (pL : Nat) : hasOut (bodyIRBCwide pL) = false := by
  have h2 : hasOut (readsIRBCwide pL) = false := by
    simp only [readsIRBCwide, readPBCwide, hasOut, hasOut_projectedReadMIR]
    rfl
  simp only [bodyIRBCwide, hasOut, hasOut_resetDenseB,
    show hasOut (chainBCwide pL) = false from hasOut_denseChain .., h2]
  rfl

theorem hasOut_frontAllBC : hasOut frontAllBCwide = false := by
  simp only [frontAllBCwide, hasOut, hasOut_selBC _ hasOut_idxIR4, hasOut_recoverPrefixB,
    hasOut_selBC _ hasOut_bodyIRBC]
  rfl

private theorem dense_keepBC {i : Nat} {s t : St} {w : Nat → Word}
    (hf : ∀ y, regs ≤ y → (y < wBBwide i ∨ wBBwide i + occB i * 2 ^ Wide.Priced.ht i ≤ y) → rd t.M y = rd s.M y)
    (hi : denseBase + denseWordsB ≤ wBBwide i) (hD : ∀ j < denseWordsB, rd s.M (denseBase + j) = w j) :
    ∀ j < denseWordsB, rd t.M (denseBase + j) = w j := fun j hj =>
  (hf _ (by unfold regs denseBase; omega) (Or.inl (by omega))).trans (hD j hj)

theorem front_semBC {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup)
    (hπ : π.size ∈ sizesBCwide) (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStBC (extractorInput c π L)).M ∧ (frontStBC (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ Wide.Priced.ht i, ∀ t < occB i,
      rdK (frontStBC (extractorInput c π L)).M (wBBwide i + occB i * p + t) = (rowsBT i L (capB raw i) p).getD t 0) ∧
    (∀ p < nChBwide, ∀ a, fmAns (fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (frontStBC (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  have hreg : regs ≤ memWide := by simp only [regs, memWide]; norm_num
  have h0 : Inv (initSt (memWide + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStBC (extractorInput c π L)).o = #[] := by
    rw [frontStBC, sem_o _ _ _ hasOut_frontAllBC, parse_o, parse_o,
      parse_o, initSt_o]
  suffices H : Inv (frontStBC (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ Wide.Priced.ht i, ∀ t < occB i,
        rdK (frontStBC (extractorInput c π L)).M (wBBwide i + occB i * p + t) = (rowsBT i L (capB raw i) p).getD t 0) ∧
      (∀ p < nChBwide, ∀ a, fmAns (fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB,
        rd (frontStBC (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) from
    ⟨H.1, hO, H.2.1, H.2.2.1, H.2.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀b := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀a
  have hSz : SizeBC π.size := (sizesBCwide_ok _ hπ).1
  have hM₀c := inv_sem (extractorInput c π L).toArray (wf_parseIR 0) hM₀b
  have hz₀c : (semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
      (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
      (initSt (memWide + mpwX * (extractorInput c π L).length))))).M.size =
      memWide + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontStBC]
  generalize semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
    (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (memWide + mpwX * (extractorInput c π L).length)))) = sP at hM₀c hz₀c ⊢
  obtain ⟨s₀, hM₀, hzz, -, hEqIdx⟩ := selBC_sem (idxIR4 bXBwide) (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBCwide
    (fun n hn => sizeBC_lt (sizesBCwide_ok n hn).1) hπ sP hM₀c
  have hz₀ : s₀.M.size = memWide + mpwX * (extractorInput c π L).length := hzz.trans hz₀c
  rw [frontAllBCwide, semXIR_seq, semXIR_seq, hEqIdx]
  have hlog := log_le_input c π L
  have hsz : bXBwide + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [memWide, bXBwide, shift, mpwX]; omega
  let sIdx := semXIR (extractorInput c π L).toArray (idxIR4 bXBwide (posL π.size)) s₀
  have hM₁ : Inv sIdx.M := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bXBwide (posL π.size)) hM₀
  have hz₁ : sIdx.M.size = s₀.M.size := size_sem (extractorInput c π L).toArray (idxIR4 bXBwide (posL π.size)) s₀
  let sRec := semXIR (extractorInput c π L).toArray recoverPrefixB sIdx
  have hMRec : Inv sRec.M := inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : sRec.M.size = s₀.M.size := (size_sem ..).trans hz₁
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₁, hz₀]; unfold denseBase denseWordsB memWide; omega
  have hrecData : ∀ j < denseWordsB, rd sRec.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hSz.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd sRec.M (bXBwide + a) = rd sIdx.M (bXBwide + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXBwide shift; omega)
      (Or.inr (by unfold denseBase denseWordsB bXBwide shift; omega))
  obtain ⟨sRec', hMRec', hzRec', hFRec', hEqBody⟩ := selBC_sem bodyIRBCwide (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBCwide
    (fun n hn => sizeBC_lt (sizesBCwide_ok n hn).1) hπ sRec hMRec
  have hzRec'0 : sRec'.M.size = s₀.M.size := hzRec'.trans hzRec
  have hrecData' : ∀ j < denseWordsB, rd sRec'.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (hFRec' _ (by unfold regs denseBase; omega)).trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd sRec'.M (bXBwide + a) = rd sIdx.M (bXBwide + a) :=
    fun a ha => (hFRec' _ (by unfold regs bXBwide shift; omega)).trans (hrecIdx a ha)
  change Inv (semXIR (extractorInput c π L).toArray (selBC bodyIRBCwide sizesBCwide) sRec).M ∧ _
  rw [hEqBody, bodyIRBCwide, readsIRBCwide]
  repeat rw [semXIR_seq]
  let sRes := semXIR (extractorInput c π L).toArray resetDenseB sRec'
  have hMRes : Inv sRes.M := inv_sem (extractorInput c π L).toArray wf_resetDenseB hMRec'
  have hzRes : sRes.M.size = s₀.M.size := (size_sem ..).trans hzRec'0
  have hScr : DenseScratchZero sRes := resetScratchB _ sRec' hMRec'
  have hresData : ∀ j < denseWordsB, rd sRes.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (resetHeapB _ sRec' _ (by unfold regs denseBase; omega)).trans (hrecData' j hj)
  have hresIdx : ∀ a < L.length, rd sRes.M (bXBwide + a) = rd sIdx.M (bXBwide + a) := fun a ha =>
    (resetHeapB _ sRec' _ (by unfold regs bXBwide shift; omega)).trans (hrecIdx' a ha)
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hSz hM hq ht hS sRes hMRes hScr
    (by rw [hzRes, hz₀]; simp only [chEnd, memWide]; omega) hresData
  let s₂ := semXIR (extractorInput c π L).toArray (chainBCwide (posL π.size)) sRes
  have hM₂ : Inv s₂.M := inv_sem (extractorInput c π L).toArray (wf_chainBCwide _) hMRes
  have hz₂ : s₂.M.size = s₀.M.size := (size_sem ..).trans hzRes
  have hX₂ : ∀ a < L.length, rd s₂.M (bXBwide + a) = rd sIdx.M (bXBwide + a) := fun a ha =>
    (cK _ (by simp only [regs, bXBwide, shift]; omega) (Or.inr (by simp only [chEnd, bXBwide, shift]; omega))).trans (hresIdx a ha)
  have hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0 := fun j hj =>
    (cK _ (by unfold regs denseBase; omega) (Or.inr (by unfold chEnd denseBase; omega))).trans (hresData j hj)
  change Inv (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 2)
      (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 1)
        (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 0) s₂))).M ∧ _
  obtain ⟨a0, f0, x0, m0, z0⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂ hD₂
  have hDt0 := dense_keepBC f0 (by decide) hD₂
  generalize semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 0) s₂ = t0
    at a0 f0 x0 m0 z0 hDt0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0 hDt0
  have hDt1 := dense_keepBC f1 (by decide) hDt0
  generalize semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 1) t0 = t1
    at a1 f1 x1 m1 z1 hDt1 ⊢
  obtain ⟨a2, f2, -, m2, -⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1 hDt1
  generalize semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) 2) t1 = t2
    at a2 f2 m2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wBBwide 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [w0, w1, w2] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wBBwide 2 → rd t2.M y = rd t1.M y := fun y hy hy' => f2 y hy (Or.inl hy')
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_, fun j hj => ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wBBwide i + occB i * p + t < wBBwide k := by
      intro k hik hk
      have hpt : occB i * p + t < occB i * 2 ^ Wide.Priced.ht i := by
        calc occB i * p + t < occB i * p + occB i := by omega
          _ = occB i * (p + 1) := by ring
          _ ≤ occB i * 2 ^ Wide.Priced.ht i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [w0, w1, w2, occB, height0, height1, height2] at hpt ⊢ <;> omega
    have hr : regs ≤ wBBwide i + occB i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [w0, w1, w2, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hn := chainOKB.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wBBwide 0 := by simp only [ansB, w0, w1, w2]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [w0, w1, w2] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm
  · have hy : denseBase + j < wBBwide 0 := by
      simp only [denseBase, denseWordsB, w0, w1, w2] at hj ⊢; omega
    have hr : regs ≤ denseBase + j := by unfold regs denseBase; omega
    rw [k1 _ hr (by simp only [w0, w1, w2] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact hD₂ j hj

end Wide.Front
