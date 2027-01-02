import EVCapRead
import SmallCapsHistM

set_option autoImplicit false
set_option maxRecDepth 200000

namespace EVFullFill.Recovery
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof Multiproof.SmallCaps Multiproof.SmallCaps2
open Multiproof.TruncatedMerkle
open ShortFrontAligned (recoverList denseBase denseWords)
open EvChain (layoutWord2 chainCut2)
open EVFillWire (layeredFillEV)
attribute [local irreducible] semXIR actualCopies

theorem staticSlots2_length : staticSlots2.length ≤ 6851 := by
  have := (List.filter_sublist (p := fun x : (Nat × Nat) × Nat => x.1.2 == 8)
    (l := frontSlots2.zipIdx)).length_le
  rw [List.length_zipIdx, frontSlots2_length.1] at this
  exact this

theorem cost_recoverPacked2 (t : Nat) : cost recoverPacked2 t ≤ 457000 := by
  have a : cost (recoverList staticSlots2) t ≤ 41 * staticSlots2.length + 1 :=
    ShortFrontAligned.prefix_fold_cost staticSlots2 t
  have b := NonceCode.decodeFront_cost streamBase2 t codedSlots2
  have l := staticSlots2_length
  rw [codedSlots2_length] at b
  -- M-hr: an equation instead of `change` (the `change` made the kernel evaluate `cost` on the program).
  have sq : ∀ p q : XIR, cost (.seq p q) t = cost p t + cost q t + 1 := fun _ _ => rfl
  rw [show cost recoverPacked2 t = cost (recoverList staticSlots2) t +
      cost (NonceCode.decodeFront streamBase2 codedSlots2) t + 1 by rw [recoverPacked2, sq]]
  omega

set_option maxRecDepth 200000 in
/-- **The stage-2 packed front's restoration program has the shared front facts.** -/
theorem packed_front2 : FrontRecover recoverPacked2 where
  -- M-c11: the unfoldings as equations (the anonymous constructors and the `change` cost about 1.4 s each).
  wf := by rw [recoverPacked2, WF]; exact ⟨wf_recoverList staticSlots2, NonceCode.decodeFront_wf _ _⟩
  noLoop := by rw [recoverPacked2, NoLoopT]; exact ⟨noLoop_recover staticSlots2, NonceCode.decodeFront_noLoop _ _⟩
  noOut := by
    rw [recoverPacked2, hasOut, recover_noOut, decodeFront_noOut]
    rfl
  cost := fun t => (cost_recoverPacked2 t).trans (by norm_num)
  keep := fun I s inv room j heap high => by
    rw [recoverPacked2_run, (NonceCode.decodeFront_sem I streamBase2 codedSlots2 _ (afterStatic2_inv I s inv)
      (codedSlots2_fits _ (afterStatic2_room I s room)) codedSlots2_unique).2 j heap (fun e he => by
        obtain ⟨f, slot, _⟩ := mem_codedSlots2 he
        have := (slot_kind2 slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)]
    exact ShortFrontAligned.recoverList_other I staticSlots2 s inv (staticSlots2_fits _ room) j heap
      (fun e he => by
        obtain ⟨slot, _⟩ := mem_staticSlots2 he
        have := (slot_kind2 slot).1
        change ¬ j = 33488896 + e.2
        change 33488896+9553 ≤ j at high
        omega)

def cap2 (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capW2 i - 5)) (lv6 i)

theorem layeredRead_step2 {c : Digest} {p raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hR : raw.size = 156920) (hp : p.size ≤ 284368) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c p L).length ≤ 2^64)
    (s0 before : St) (inv0 : Inv s0.M) (room : bX6+L.length+L.length ≤ s0.M.size)
    (inv : Inv before.M) (size : before.M.size = s0.M.size)
    {i : Nat} (hi : i < 3) (capPos : Nat) (capPosFit : capPos+4*2^lv6 i < 2^62)
    (capWords : ∀ k < 4*2^lv6 i, (extractorInput c p L).toArray.getD (capPos+k) 0 =
      (extractorInput c raw L).toArray.getD (capW2 i+k) 0)
    (idx : ∀ a < L.length, rd before.M (bX6+a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6+a)) :
    let final := semXIR (extractorInput c p L).toArray (read6IR i bX6 (posL p.size) capPos (wB6 i)) before
    (∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i+occ6 i*p+t) = (rows6 i L (cap2 raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i+occ6 i*2^ht6 i ≤ y) → rd final.M y = rd before.M y) ∧
    (∀ a < L.length, rd final.M (bX6+a) =
      rd (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s0).M (bX6+a)) ∧
    Inv final.M ∧ final.M.size = s0.M.size := by
  have stats : regs ≤ wB6 i ∧ wB6 i+occ6 i*2^ht6 i ≤ bX6 := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide
  obtain ⟨rlo,_,rfit,_,_⟩ := capGeometry2 hi
  have values : ∀ e (he : e < (cap2 raw i).length), ∀ m < 4,
      (extractorInput c p L).toArray.getD (capPos+4*e+m) 0 =
        (packBytes (cap2 raw i)[e].toList).getD m 0 := by
    intro e he m hm
    have eN : e < 2^lv6 i := by simpa only [cap2, capOf6_length] using he
    rw [Nat.add_assoc, capWords (4*e+m) (by omega), ← Nat.add_assoc]
    have tape := capOf6_tape c raw L (a := capW2 i-5) (lv := lv6 i) (by rw [hR]; exact rfit) e he m hm
    rwa [show 5+(capW2 i-5)=capW2 i by omega] at tape
  obtain ⟨a,b,c',d⟩ := read6IR_sem (i := i) (bX := bX6) (pL := posL p.size)
    (by decide) (by decide) (by unfold posL; omega) c p L hlabels rfl hq ht s0 inv0 room before inv
    (by rw [size]; omega) idx (capOf6_length _ _ _) capPosFit values stats.1 stats.2
  exact ⟨a,b,fun j hj => (c' j hj).trans (idx j hj),d,by rw [size_sem,size]⟩

theorem layeredReads_sem2 {c : Digest} {π raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup) (hr : raw.size = 156920) (hs : π.size ≤ 284368)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s₀ s₂ : St) (hM₀ : Inv s₀.M) (hsz : bX6+L.length+L.length ≤ s₀.M.size)
    (hM₂ : Inv s₂.M) (hz₂ : s₂.M.size = s₀.M.size) (cap : Nat → Nat)
    (hcap : ∀ i < 3, cap i+4*2^lv6 i < 2^62)
    (hread : ∀ i < 3, ∀ k < 4*2^lv6 i, (extractorInput c π L).toArray.getD (cap i+k) 0 =
      (extractorInput c raw L).toArray.getD (capW2 i+k) 0)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6+a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 (posL π.size)) s₀).M (bX6+a))
    (cA : ∀ p, ckChain2 < p → p < chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L p = some a → ∀ m < 4,
      rd s₂.M (ansB+4*p+m) = (packBytes a.toList).getD m 0)
    (hDense : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 →
      rd s₂.M (ShortFrontAligned.denseBase+j) =
        (packBytes raw.data.toList).getD (layoutWord2 j) 0) :
    let final := semXIR (extractorInput c π L).toArray (layeredReads (posL π.size) cap) s₂
    Inv final.M ∧
    (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK final.M (wB6 i+occ6 i*p+t) = (rows6 i L (cap2 raw i) p).getD t 0) ∧
    (∀ p, ckChain2 < p → p < chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L p = some a → ∀ m < 4,
      rd final.M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
    (∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 →
      rd final.M (ShortFrontAligned.denseBase+j) =
        (packBytes raw.data.toList).getD (layoutWord2 j) 0) := by
  simp only [layeredReads, semXIR_seq]
  obtain ⟨a0, f0, x0, m0, z0⟩ := layeredRead_step2 hlabels hr hs hq ht s₀ s₂ hM₀ hsz hM₂ hz₂
    (i := 0) (by decide) (cap 0) (hcap 0 (by decide)) (hread 0 (by decide)) hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IR 0 bX6 (posL π.size) (cap 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := layeredRead_step2 hlabels hr hs hq ht s₀ t0 hM₀ hsz m0 z0
    (i := 1) (by decide) (cap 1) (hcap 1 (by decide)) (hread 1 (by decide)) x0
  generalize semXIR (extractorInput c π L).toArray (read6IR 1 bX6 (posL π.size) (cap 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := layeredRead_step2 hlabels hr hs hq ht s₀ t1 hM₀ hsz m1 z1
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

  · change p < 1106 at hp
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p late hp a ha m hm
  · intro j kept below hj
    have high : regs ≤ ShortFrontAligned.denseBase+j := by change 256 ≤ 33488896+j; omega
    have low : ShortFrontAligned.denseBase+j < wB6 0 := by change 33488896+j < 134217728; omega
    rw [k1 _ high (by simp only [wB6] at low ⊢; omega), f0 _ high (Or.inl low)]
    exact hDense j kept below hj

def FrontReady2 (M : Mem) (raw : Proof) (L : Log) : Prop :=
    (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK M (wB6 i+occ6 i*p+t) = (rows6 i L (cap2 raw i) p).getD t 0) ∧
    (∀ p, ckChain2 < p → p < chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L p = some a → ∀ m < 4,
      rd M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
    (∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 →
      rd M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0)

theorem front_sem2 (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hRaw : raw.size = 156920) (hHigh : p.size ≤ 284368)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (R : XIR) (ok : FrontRecover R) (C : XIR) (wfC : WF C)
    (known : Nat → Prop) (late : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → known j)
    (read : ∀ j < 6851, known j → rd (semXIR (extractorInput c p L).toArray R
      (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s)).M (denseBase+j) =
      (packBytes raw.data.toList).getD (layoutWord2 j) 0)
    (chain : ∀ t : St, Inv t.M → ShortFrontAligned.DenseScratchZero t → chEnd ≤ t.M.size →
      (∀ j < 6851, known j →
        rd t.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0) →
      (∀ i, ckChain2 < i → i < chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L i = some a → ∀ m < 4,
        rd (semXIR (extractorInput c p L).toArray C t).M (ansB+4*i+m) =
          (packBytes a.toList).getD m 0) ∧
      (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
        rd (semXIR (extractorInput c p L).toArray C t).M y = rd t.M y))
    (cap : Nat → Nat) (hcap : ∀ i < 3, cap i+4*2^lv6 i < 2^62)
    (capWord : ∀ i < 3, ∀ j < 4*2^lv6 i, (extractorInput c p L).toArray.getD (cap i+j) 0 =
      (extractorInput c raw L).toArray.getD (capW2 i+j) 0) :
    let after := semXIR (extractorInput c p L).toArray (layeredFront (posL p.size) R C cap) s
    Inv after.M ∧ FrontReady2 after.M raw L := by
  let I := (extractorInput c p L).toArray
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I R indexed
  let reset := semXIR I resetDense recovered
  let ready := semXIR I C reset
  have idxInv : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have recInv : Inv recovered.M := inv_sem I ok.wf idxInv
  have resetInv : Inv reset.M := inv_sem I wf_reset recInv
  have readyInv : Inv ready.M := inv_sem I wfC resetInv
  have zi : indexed.M.size = s.M.size := size_sem ..
  have zr : recovered.M.size = s.M.size := (size_sem ..).trans zi
  have zz : reset.M.size = s.M.size := (size_sem ..).trans zr
  have zf : ready.M.size = s.M.size := (size_sem ..).trans zz
  have chainRoom : chEnd ≤ reset.M.size := by rw [zz]; exact (show chEnd ≤ bX6 by decide).trans (by omega)
  have data : ∀ j < 6851, known j →
      rd reset.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0 := by
    intro j hj kept
    rw [show rd reset.M (denseBase+j) = rd recovered.M (denseBase+j) from
      resetHeap I recovered _ (by change 256 ≤ 33488896+j; omega)]
    exact read j hj kept
  obtain ⟨answers,keeps⟩ := chain reset resetInv (resetScratch I recovered recInv) chainRoom data
  have idxRoom : denseBase+denseWords ≤ indexed.M.size := by
    rw [zi]
    change 33488896+9553 ≤ s.M.size
    change 2147483648+L.length+L.length ≤ s.M.size at room
    omega
  have same (j : Nat) (hj : regs ≤ j) (high : chEnd ≤ j) (outside : denseBase+denseWords ≤ j) :
      rd ready.M j = rd indexed.M j := by
    rw [keeps j hj (Or.inr high), resetHeap I recovered j hj]
    exact ok.keep I indexed idxInv idxRoom j hj outside
  have indexRead : ∀ j < L.length, rd ready.M (bX6+j) = rd indexed.M (bX6+j) := by
    intro j _
    apply same
    · change 256 ≤ 2147483648+j; omega
    · change 16801792 ≤ 2147483648+j; omega
    · change 33488896+9553 ≤ 2147483648+j
      omega
  have wordRead : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 →
      rd ready.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0 := by
    intro j lo hi hj
    rw [keeps _ (by change 256 ≤ 33488896+j; omega) (Or.inr (by change 16801792 ≤ 33488896+j; omega))]
    exact data j hj (late j lo hi)
  simp only [layeredFront, semXIR_seq]
  exact layeredReads_sem2 hlabels hRaw hHigh hq ht s ready inv room readyInv zf cap hcap capWord indexRead answers wordRead

theorem recover_and_fill (c : Digest) (p front0 front raw : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (filled : Filled2 front0 front) {op : List ByteArray} (rest : SmallCapsS2.Restored front raw op)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (C : XIR) (wfC : WF C)
    (chain : ∀ t : St, Inv t.M → ShortFrontAligned.DenseScratchZero t → chEnd ≤ t.M.size →
      FrontWordsReady t.M raw →
      (∀ i, ckChain2 < i → i < chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L i = some a → ∀ m < 4,
        rd (semXIR (extractorInput c p L).toArray C t).M (ansB+4*i+m) =
          (packBytes a.toList).getD m 0) ∧
      (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
        rd (semXIR (extractorInput c p L).toArray C t).M y = rd t.M y)) :
    let I := (extractorInput c p L).toArray
    let prep := semXIR I (layeredFront (posL p.size) recoverPacked2 C compactCapBase2) s
    let after := semXIR I layeredFillEV prep
    FrontReady2 prep.M raw L ∧
    (∀ e ∈ actualCopies, rd after.M e.2.2 = cpV (extractorInput c raw L).toArray prep.M e) ∧
    (∀ y, regs ≤ y → y ∉ actualCopies.map (fun e => e.2.2) → rd after.M y = rd prep.M y) ∧
    Inv after.M ∧ after.o = prep.o ∧ after.M.size = prep.M.size := by
  let I := (extractorInput c p L).toArray
  let idx := semXIR I (idxIR4 bX6 (posL p.size)) s
  let prep := semXIR I (layeredFront (posL p.size) recoverPacked2 C compactCapBase2) s
  have ri : Inv idx.M := inv_sem I (wf_idxIR4 ..) inv
  have sz : idx.M.size = s.M.size := size_sem ..
  have big : 2147483648 + L.length + L.length ≤ s.M.size := room
  have rm : denseBase+denseWords ≤ idx.M.size := by change 33488896+9553 ≤ _; omega
  have rs := ready c p front0 front raw L idx hs expanded ri rm filled rest
  have rawsz : raw.size = 156920 := SmallCapsS2.restored_size rest
  have bound : p.size ≤ 132940 := hs.2
  have fr := front_sem2 c p raw L s rawsz (by omega) hq ht hlabels inv room
    recoverPacked2 packed_front2 C wfC (fun j => fillHi2 ≤ 8*j ∧ 8*j+8 ≤ tailLo2)
    (fun _ x y => ⟨x,y⟩) (fun j hj a => rs j a.1 a.2 hj)
    (fun t ti z h d => chain t ti z h (fun j x y hj => d j hj ⟨x,y⟩))
    compactCapBase2 bases_fit (fun _ hi _ hk => compactCapWords2 c p front0 front raw L hs expanded filled rest hi hk)
  have psz : prep.M.size = s.M.size := size_sem ..
  exact ⟨fr.2, execute_fill I c raw L prep rawsz fr.2.2.2 fr.1 (by omega)⟩

end EVFullFill.Recovery
