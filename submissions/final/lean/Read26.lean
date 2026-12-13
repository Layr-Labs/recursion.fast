import Cap26
import Region26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
theorem read_stepBC {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup)
    (hπ : SizeBC π.size) (hM : Lvm6.CompactB.B26.FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hInv : Inv s.M) (hsz : bXBwide + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 3) (s₂ : St) (hInv₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXBwide + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXBwide (posL π.size)) s).M (bXBwide + a))
    (hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < 2 ^ Wide.Priced.ht i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) i) s₂).M
        (wBBwide i + occB i * p + t) = (rowsBT i L (capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBBwide i ∨ wBBwide i + occB i * 2 ^ Wide.Priced.ht i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) i) s₂).M
      (bXBwide + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bXBwide (posL π.size)) s).M (bXBwide + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readPBCwide (posL π.size) i) s₂).M.size = s.M.size := by
  have hnum : inRegion8 (8 * (capWB i - 5)) (32 * 2 ^ XB.lvB i) = true ∧
      mapRawOffwide (8 * (capWB i - 5)) / 8 = capFrontWord i ∧
      5 ≤ capWB i ∧
      8 * (capWB i - 5) + 32 * 2 ^ XB.lvB i ≤ Lvm6.CompactB.B26.wideRawBytes ∧
      capFrontWord i + 4 * 2 ^ XB.lvB i ≤ denseWordsB ∧
      denseBase + capFrontWord i + 4 * 2 ^ XB.lvB i ≤ wBBwide i ∧
      wBBwide i < 2 ^ 62 ∧ regs ≤ wBBwide i ∧ wBBwide i + occB i * 2 ^ Wide.Priced.ht i ≤ bXBwide := by
    interval_cases i <;> decide +kernel
  obtain ⟨hreg, hcfw, h5r, n1, hfwfit, hcwB, hw62, n3, n4⟩ := hnum
  have hlen : (capB raw i).length = 2 ^ XB.lvB i := capOf6_length _ _ _
  have hcap : ∀ e (he : e < (capB raw i).length), ∀ m < 4,
      rd s₂.M (denseBase + capFrontWord i + 4 * e + m) =
        (packBytes (capB raw i)[e].toList).getD m 0 := by
    intro e he m hm
    let k := 4 * e + m
    have hk : k < 4 * 2 ^ XB.lvB i := by omega
    have hpos : 0 < 32 * 2 ^ XB.lvB i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hj : capFrontWord i + k < denseWordsB := by omega
    have hfw := front_word_eq_raw hM hreg hpos (k := k) (by omega)
    rw [hcfw, show 8 * (capWB i - 5) / 8 = capWB i - 5 by omega] at hfw
    rw [show denseBase + capFrontWord i + 4 * e + m = denseBase + (capFrontWord i + k) by omega,
      hD₂ _ hj, hfw]
    have hr := capOf6_tape c raw L (a := capWB i - 5) (lv := XB.lvB i) (by rw [hM.2.1]; exact n1) e he m hm
    unfold capB
    rw [← hr, getD_toArray,
      show 5 + (capWB i - 5) + 4 * e + m = 5 + (capWB i - 5 + k) by omega,
      tape_getD_proof c raw L (by rw [hM.2.1]; omega), ← List.getD_eq_getElem _ 0]
  have hcl : ∀ q < 2 ^ Wide.Priced.ht i, q / 2 ^ (Wide.Priced.ht i - XB.lvB i) < (capB raw i).length := by
    rw [hlen]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      (intro q hq; norm_num [Wide.Priced.ht, XB.lvB] at hq ⊢; omega)
  have hcwB' : denseBase + capFrontWord i + 4 * (capB raw i).length ≤ wBBwide i := hlen ▸ hcwB
  have hcR : regs ≤ denseBase + capFrontWord i := by unfold regs denseBase; omega
  have hn : 2 ^ Wide.Priced.ht i < 2 ^ 62 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [Wide.Priced.ht]
  have hD64 : Wide.Priced.ht i - XB.lvB i < 64 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [Wide.Priced.ht, XB.lvB]
  have ho : occB i < 2 ^ 60 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [occB]
  have hpL60 : posL π.size ≤ 2 ^ 60 := by
    have := hπ.2
    unfold posL
    unfold pzBC shortFrontBytes payloadBytes at this
    omega
  obtain ⟨r1, r2, r3, r4⟩ := projectedReadMIR_sem (bX := bXBwide) (pL := posL π.size) (by decide +kernel)
    (by decide +kernel) hpL60 c π L hlabels rfl
    hq ht s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hX₂ (z := 0) (occ := occB i) hcl
    (hcwB'.trans_lt hw62) hn hD64 ho hcR hcap hcwB' n3 (by simpa using n4)
  exact ⟨fun p hp t htt => by simpa [readPBCwide, rowsBT] using r1 p hp t (by omega),
    fun y hy hy' => by simpa [readPBCwide] using r2 y hy (by simpa using hy'),
    fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

end Wide.Front
