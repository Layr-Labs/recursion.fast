import EVRecoverMid
import Lvm6XTop

set_option autoImplicit false
set_option maxRecDepth 200000
namespace EVFullFill.Recovery

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof Multiproof.SmallCaps Multiproof.SmallCaps2
open EvChain (layoutWord2 localOffset2)
open ShortFrontAligned (physical_word_bits restoredValue mask_word_eight)

def capW2 (i : Nat) : Nat :=
  5 + (Lvm6.V.hdrLen vS2 +
    Lvm6.V.bytesOf vS2.levs (vS2.sched.takeWhile fun it => decide (it ≠ Lvm6.V.Item.cap i))) / 8

def compactCapBase2 (i : Nat) : Nat :=
  let j := localOffset2 (8*(capW2 i-5))/8
  5+(frontSlots2.getD j (0,0)).1/8

def capsKept2 (i : Nat) : Bool :=
  let j := localOffset2 (8*(capW2 i-5))/8
  (List.range (4 * 2 ^ lv6 i)).all fun k =>
    let f := frontSlots2.getD (j+k) (0,0)
    f.2 == 8 && f.1 == 8*(compactCapBase2 i-5+k)

-- M-c8: `caps_kept2` through a drop/take run check, as stage 1's `SmallCapsExtractProgram.caps_kept` (the direct
-- `decide +kernel` over `frontSlots2.getD` peaked at 11.4 GB).
def checkRun8S2 : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | off, f :: fs => f.2 == 8 && f.1 == off && checkRun8S2 (off + 8) fs

theorem checkRun8S2_getD : ∀ (off : Nat) (xs : List (Nat × Nat)),
    checkRun8S2 off xs = true → ∀ k < xs.length,
      (xs.getD k (0, 0)).2 = 8 ∧ (xs.getD k (0, 0)).1 = off + 8 * k
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | off, f :: fs, h, 0, _ => by
    simp only [checkRun8S2, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, by simpa using h.1.2⟩
  | off, f :: fs, h, k + 1, hk => by
    simp only [checkRun8S2, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkRun8S2_getD (off + 8) fs h.2 k (by simpa using hk)
    exact ⟨ih.1, by simp only [List.getD_cons_succ]; rw [ih.2]; omega⟩

def capsKeptFast2 (i : Nat) : Bool :=
  let j := localOffset2 (8*(capW2 i-5))/8
  let n := 4 * 2 ^ lv6 i
  let sl := (frontSlots2.drop j).take n
  sl.length == n && checkRun8S2 (8*(compactCapBase2 i-5)) sl

theorem capsKept2_of_fast (i : Nat) (h : capsKeptFast2 i = true) : capsKept2 i = true := by
  simp only [capsKeptFast2, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hrun⟩ := h
  unfold capsKept2
  rw [List.all_eq_true]
  intro k hk
  have hk' : k < 4 * 2 ^ lv6 i := List.mem_range.mp hk
  have h1 := checkRun8S2_getD _ _ hrun k (by rw [hlen]; exact hk')
  have hget : ((frontSlots2.drop (localOffset2 (8*(capW2 i-5))/8)).take (4 * 2 ^ lv6 i)).getD k (0, 0) =
      frontSlots2.getD (localOffset2 (8*(capW2 i-5))/8 + k) (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left hk', List.getElem?_drop]
  rw [hget] at h1
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1.1, by rw [h1.2, Nat.mul_add]⟩


theorem capW2_eq : capW2 0 = 108 ∧ capW2 1 = 6188 ∧ capW2 2 = 13168 := by decide +kernel

theorem compactCapBase2_eq : compactCapBase2 0 = 108 ∧ compactCapBase2 1 = 5350 ∧ compactCapBase2 2 = 5424 := by
  -- M-hr: by an equation instead of `unfold` (the `unfold` step alone cost the kernel about 4 s).
  have e : ∀ i, compactCapBase2 i = 5+(frontSlots2.getD (localOffset2 (8*(capW2 i-5))/8) (0,0)).1/8 := fun _ => rfl
  rw [e 0, e 1, e 2, Multiproof.SmallCaps2.frontSlots2_eq, capW2_eq.1, capW2_eq.2.1, capW2_eq.2.2]
  decide +kernel

theorem caps_kept_fast2 : (List.range 3).all capsKeptFast2 = true := by
  -- M-c11: the three caps one by one, through the values above and the slot literal.
  rw [show (List.range 3).all capsKeptFast2 = (capsKeptFast2 0 && (capsKeptFast2 1 && (capsKeptFast2 2 && true)))
    from rfl]
  unfold capsKeptFast2
  rw [capW2_eq.1, capW2_eq.2.1, capW2_eq.2.2, compactCapBase2_eq.1, compactCapBase2_eq.2.1, compactCapBase2_eq.2.2,
    Multiproof.SmallCaps2.frontSlots2_eq]
  decide +kernel

theorem caps_kept2 : (List.range 3).all capsKept2 = true := by
  rw [List.all_eq_true]
  intro i hi
  exact capsKept2_of_fast i (List.all_eq_true.mp caps_kept_fast2 i hi)

theorem filled_read2 {p front0 front : Proof} (hs : isCompactSize2 p.size)
    (h : expandFront2 p = some front0) (filled : Filled2 front0 front) {j : Nat} (hj : j < 6851)
    (out : 8*j+8 ≤ fillLo2 ∨ (fillHi2 ≤ 8*j ∧ 8*j+8 ≤ tailLo2)) :
    ∃ f, frontSlots2[j]? = some f ∧ f.2 ≠ 9 ∧
      front.extract (8*j) (8*j+8) = frontPiece p (codedValues2 p) f := by
  obtain ⟨f, entry, word⟩ := expanded_read2 hs h hj
  refine ⟨f, entry, fun derived => ?_, ?_⟩
  · have chk := List.all_eq_true.mp derived_in_range2 (f, j) (List.mem_zipIdx_iff_getElem?.mpr entry)
    change ((f.2 != 9 || (decide (fillLo2 ≤ 8*j) && decide (8*j+8 ≤ fillHi2))) ||
        decide (tailLo2 ≤ 8*j)) = true at chk
    have order : fillLo2 ≤ fillHi2 := by decide
    have bad : ¬ (fillLo2 ≤ 8*j ∧ 8*j+8 ≤ fillHi2) := by omega
    have cap : fillLo2 ≤ tailLo2 := by decide
    have late : decide (tailLo2 ≤ 8*j) = false := decide_eq_false (by omega)
    rw [late, derived] at chk
    simp at chk
    exact bad chk
  · rw [← word]
    rcases out with lo | hi
    · exact filled.2.1 _ _ lo
    · exact filled.2.2 _ _ hi.1 hi.2

theorem capGeometry2 {i : Nat} (hi : i < 3) :
    5 ≤ capW2 i ∧ 5 ≤ compactCapBase2 i ∧
    8*(capW2 i-5)+32*2^lv6 i ≤ 156920 ∧
    8*(compactCapBase2 i-5)+32*2^lv6 i ≤ 48440 ∧
    localOffset2 (8*(capW2 i-5)) / 8 + 4*2^lv6 i ≤ 6851 := by
  -- M-c11: through `capW2_eq`, `compactCapBase2_eq` (each case evaluated the slot table).
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · rw [capW2_eq.1, compactCapBase2_eq.1]; decide +kernel
  · rw [capW2_eq.2.1, compactCapBase2_eq.2.1]; decide +kernel
  · rw [capW2_eq.2.2, compactCapBase2_eq.2.2]; decide +kernel

/-- No cap word is a derived word: cap 0 lies below `fillLo2`, caps 1 and 2 from `fillHi2` on and
below `tailLo2`. -/
theorem capOutside2 {i : Nat} (hi : i < 3) :
    8*(localOffset2 (8*(capW2 i-5)) / 8 + 4*2^lv6 i) ≤ fillLo2 ∨
      (fillHi2 ≤ 8*(localOffset2 (8*(capW2 i-5)) / 8) ∧
        8*(localOffset2 (8*(capW2 i-5)) / 8 + 4*2^lv6 i) ≤ tailLo2) := by
  -- M-hr: the cap words through `capW2_eq` (each `capW2 i` evaluated the stage-2 schedule).
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;>
    (first | rw [capW2_eq.1] | rw [capW2_eq.2.1] | rw [capW2_eq.2.2]) <;> decide +kernel

theorem capLayout2 {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    layoutWord2 (localOffset2 (8*(capW2 i-5))/8+k) = capW2 i-5+k := by
  have agree : ∀ i < 3, ∀ k < 4*2^lv6 i,
      layoutWord2 (localOffset2 (8*(capW2 i-5))/8+k) = capW2 i-5+k := by
    intro i hi k hk
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;>
      simp only [capW2_eq.1, capW2_eq.2.1, capW2_eq.2.2] at hk ⊢ <;>
      norm_num [lv6, localOffset2, layoutWord2] at hk ⊢ <;> split_ifs <;> omega
  exact agree i hi k hk

theorem capSlot2 {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    frontSlots2[localOffset2 (8*(capW2 i-5))/8+k]? = some (8*(compactCapBase2 i-5+k),8) := by
  have check := List.all_eq_true.mp caps_kept2 i (List.mem_range.mpr hi)
  unfold capsKept2 at check
  have hit := List.all_eq_true.mp check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have bound : localOffset2 (8*(capW2 i-5))/8+k < frontSlots2.length := by
    rw [frontSlots2_length.1, frontWords2_eq]
    have := (capGeometry2 hi).2.2.2.2
    omega
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← List.getD_eq_getElem _ (0,0) bound]
    exact hit.2
  · rw [← List.getD_eq_getElem _ (0,0) bound]
    exact hit.1

theorem compactCapWords2 (c : Digest) (p front0 front raw : Proof) (L : Log) (hs : isCompactSize2 p.size)
    (expanded : expandFront2 p = some front0) (filled : Filled2 front0 front)
    {op : List ByteArray} (restored : SmallCapsS2.Restored front raw op)
    {i k : Nat} (hi : i < 3) (hk : k < 4*2^lv6 i) :
    (extractorInput c p L).toArray.getD (compactCapBase2 i+k) 0 =
      (extractorInput c raw L).toArray.getD (capW2 i+k) 0 := by
  obtain ⟨r0,p0,rfit,pfit,span⟩ := capGeometry2 hi
  let j := localOffset2 (8*(capW2 i-5))/8+k
  have hj : j < 6851 := by unfold j; omega
  have outside : 8*j+8 ≤ fillLo2 ∨ (fillHi2 ≤ 8*j ∧ 8*j+8 ≤ tailLo2) := by
    rcases capOutside2 hi with lo | high
    · left; unfold j; omega
    · right; unfold j; omega
  obtain ⟨slot, hit, -, hfield⟩ := filled_read2 hs expanded filled hj outside
  have fixed : slot = (8*(compactCapBase2 i-5+k),8) :=
    Option.some.inj (hit.symm.trans (capSlot2 hi hk))
  subst slot
  have wordEq := raw_slice restored hj
  rw [show layoutWord2 j = capW2 i-5+k from capLayout2 hi hk, hfield] at wordEq
  have source : 8*(compactCapBase2 i-5+k)+8 ≤ p.size := by
    have hmin : 76424 ≤ p.size := hs.1
    omega
  have target : 8*(capW2 i-5+k)+8 ≤ raw.size := by
    rw [SmallCapsS2.restored_size restored]
    change _ ≤ 156920
    omega
  have es (q : Proof) {w : Nat} (hw : 8*w+8 ≤ q.size) :
      (extractorInput c q L).toArray.getD (5+w) 0 =
        toWord (ofLE (q.extract (8*w) (8*w+8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c q L (by omega), ← List.getD_eq_getElem _ 0, alignedWord q hw]
  rw [show compactCapBase2 i+k = 5+(compactCapBase2 i-5+k) by omega,
    show capW2 i+k = 5+(capW2 i-5+k) by omega, es _ source, es _ target, wordEq]
  simp [frontPiece, inflateWord]

theorem bases_fit (i : Nat) (hi : i < 3) : compactCapBase2 i + 4*2^lv6 i < 2^62 := by
  have h := (capGeometry2 hi).2.2.2.1
  omega

end EVFullFill.Recovery
