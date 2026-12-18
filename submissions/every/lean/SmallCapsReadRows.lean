import SmallCapsCaps
import SmallCapsExtractChain

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

theorem layeredRead_step {c : Digest} {p raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hR : raw.size = 176496) (hp : p.size ≤ 284368) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (s0 before : St) (inv0 : Inv s0.M) (room : bX6+L.length+L.length ≤ s0.M.size)
    (inv : Inv before.M) (size : before.M.size = s0.M.size)
    {i : Nat} (hi : i < 3) (capPos : Nat) (capPosFit : capPos+4*2^lv6 i < 2^62)
    (capWords : ∀ k < 4*2^lv6 i, (extractorInput c p L).toArray.getD (capPos+k) 0 =
      (extractorInput c raw L).toArray.getD (capW6 i+k) 0)
    (idx : ∀ a < L.length, rd before.M (bX6+a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6+a)) :
    let final := semXIR (extractorInput c p L).toArray (read6IR i bX6 (posL p.size) capPos (wB6 i)) before
    (∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i+occ6 i*p+t) = (rows6 i L (cap6 raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i+occ6 i*2^ht6 i ≤ y) → rd final.M y = rd before.M y) ∧
    (∀ a < L.length, rd final.M (bX6+a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6+a)) ∧
    Inv final.M ∧ final.M.size = s0.M.size := by
  have stats : regs ≤ wB6 i ∧ wB6 i+occ6 i*2^ht6 i ≤ bX6 := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide
  obtain ⟨rlo,_,rfit,_,_⟩ := capGeometry hi
  have values : ∀ e (he : e < (cap6 raw i).length), ∀ m < 4,
      (extractorInput c p L).toArray.getD (capPos+4*e+m) 0 =
        (packBytes (cap6 raw i)[e].toList).getD m 0 := by
    intro e he m hm
    have eN : e < 2^lv6 i := by simpa only [cap6, capOf6_length] using he
    rw [Nat.add_assoc, capWords (4*e+m) (by omega), ← Nat.add_assoc]
    have tape := capOf6_tape c raw L (a := capW6 i-5) (lv := lv6 i) (by rw [hR]; exact rfit) e he m hm
    rwa [show 5+(capW6 i-5)=capW6 i by omega] at tape
  obtain ⟨a,b,c',d⟩ := read6IR_sem (i := i) (bX := bX6) (pL := posL p.size)
    (by decide) (by decide) (by unfold posL; omega) c p L hlabels rfl hq ht s0 inv0 room before inv
    (by rw [size]; omega) idx (capOf6_length _ _ _) capPosFit values stats.1 stats.2
  exact ⟨a,b,fun j hj => (c' j hj).trans (idx j hj),d,by rw [size_sem,size]⟩

theorem layeredReads_sem {c : Digest} {π raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hr : raw.size = 176496) (hs : π.size ≤ 284368)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s₀ s₂ : St) (hM₀ : Inv s₀.M) (hsz : bX6+L.length+L.length ≤ s₀.M.size)
    (hM₂ : Inv s₂.M) (hz₂ : s₂.M.size = s₀.M.size) (cap : Nat → Nat)
    (hcap : ∀ i < 3, cap i+4*2^lv6 i < 2^62)
    (hread : ∀ i < 3, ∀ k < 4*2^lv6 i, (extractorInput c π L).toArray.getD (cap i+k) 0 =
      (extractorInput c raw L).toArray.getD (capW6 i+k) 0)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6+a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 (posL π.size)) s₀).M (bX6+a))
    (cA : ∀ p, ckChain < p → p < chainCut → ∀ a, fmAns (fsQ6 P17 raw) zeroDL L p = some a → ∀ m < 4,
      rd s₂.M (ansB+4*p+m) = (packBytes a.toList).getD m 0)
    (hDense : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 →
      rd s₂.M (ShortFrontAligned.denseBase+j) =
        (packBytes raw.data.toList).getD (layoutWord j) 0) :
    let final := semXIR (extractorInput c π L).toArray (layeredReads (posL π.size) cap) s₂
    Inv final.M ∧
    (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i+occ6 i*p+t) = (rows6 i L (cap6 raw i) p).getD t 0) ∧
    (∀ p, ckChain < p → p < chainCut → ∀ a, fmAns (fsQ6 P17 raw) zeroDL L p = some a → ∀ m < 4,
      rd final.M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
    (∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 →
      rd final.M (ShortFrontAligned.denseBase+j) =
        (packBytes raw.data.toList).getD (layoutWord j) 0) := by
  simp only [layeredReads, semXIR_seq]
  obtain ⟨a0, f0, x0, m0, z0⟩ := layeredRead_step hlabels hr hs hq ht s₀ s₂ hM₀ hsz hM₂ hz₂
    (i := 0) (by decide) (cap 0) (hcap 0 (by decide)) (hread 0 (by decide)) hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IR 0 bX6 (posL π.size) (cap 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := layeredRead_step hlabels hr hs hq ht s₀ t0 hM₀ hsz m0 z0
    (i := 1) (by decide) (cap 1) (hcap 1 (by decide)) (hread 1 (by decide)) x0
  generalize semXIR (extractorInput c π L).toArray (read6IR 1 bX6 (posL π.size) (cap 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := layeredRead_step hlabels hr hs hq ht s₀ t1 hM₀ hsz m1 z1
    (i := 2) (by decide) (cap 2) (hcap 2 (by decide)) (hread 2 (by decide)) x1
  generalize semXIR (extractorInput c π L).toArray (read6IR 2 bX6 (posL π.size) (cap 2) (wB6 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  -- below `wB6 k`, the later reads keep the heap
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t2.M y = rd t1.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl hy')]
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p late hp a ha m hm => ?_, ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wB6 i + occ6 i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occ6 i * p + t < occ6 i * 2 ^ ht6 i := by
        calc occ6 i * p + t < occ6 i * p + occ6 i := by omega
          _ = occ6 i * (p + 1) := by ring
          _ ≤ occ6 i * 2 ^ ht6 i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2 ) with rfl | rfl <;>
        simp only [wB6, occ6, ht6] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occ6 i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ) with rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hn := chainOK6_P17.nCh
    norm_num at hn
    have hpN := hp.trans chainCut_lt
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p late hp a ha m hm
  · intro j kept below hj
    have high : regs ≤ ShortFrontAligned.denseBase+j := by change 256 ≤ 33488896+j; omega
    have low : ShortFrontAligned.denseBase+j < wB6 0 := by change 33488896+j < 134217728; omega
    rw [k1 _ high (by simp only [wB6] at low ⊢; omega), f0 _ high (Or.inl low)]
    exact hDense j kept below hj

end Multiproof.SmallCaps
