-- Compact Shape-B v2: the expansion of the v2 front to the v1 front (`expandF`, a fold of copies and zero runs
-- over `pieces`), its piece lemma, and the decided facts of the layout tables (independent of the verifier, so
-- this module builds beside it).
import CompactB2Data
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lvm6.CompactB2


/-- `z` zero bytes. -/
def zeroBytes (z : Nat) : ByteArray := ⟨Array.replicate z 0⟩

/-- One piece of the expansion: `c` bytes of `f` at `src`, then `z` zeros. -/
def pieceStep (f : ByteArray) (acc : ByteArray) (p : Nat × Nat × Nat × Nat) : ByteArray :=
  acc ++ f.extract p.2.1 (p.2.1 + p.2.2.1) ++ zeroBytes p.2.2.2

/-- **The v1 front of a v2 front.** -/
def expandF (f : ByteArray) : ByteArray := pieces.foldl (pieceStep f) ByteArray.empty

/-- The v1 front's bytes. -/
def front1Bytes : Nat := 38280

/-! ## The list model of the expansion -/

/-- A piece's bytes as a list. -/
def pieceL (F : List UInt8) (p : Nat × Nat × Nat × Nat) : List UInt8 :=
  (F.drop p.2.1).take p.2.2.1 ++ List.replicate p.2.2.2 0

theorem zeroBytes_toList (z : Nat) : (zeroBytes z).data.toList = List.replicate z 0 := by
  simp [zeroBytes]

theorem extract_toList (b : ByteArray) (a d : Nat) :
    (b.extract a d).data.toList = (b.data.toList.drop a).take (d - a) := by
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem foldl_pieceStep (f : ByteArray) : ∀ (l : List (Nat × Nat × Nat × Nat)) (acc : ByteArray),
    (l.foldl (pieceStep f) acc).data.toList = acc.data.toList ++ l.flatMap (pieceL f.data.toList)
  | [], acc => by simp
  | p :: l, acc => by
    rw [List.foldl_cons, foldl_pieceStep f l, List.flatMap_cons, pieceStep, pieceL]
    simp only [ByteArray.data_append, Array.toList_append, extract_toList, zeroBytes_toList,
      Nat.add_sub_cancel_left, List.append_assoc]

/-- The pieces start where the previous ones end. -/
def offsOK : Nat → List (Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | o, p :: l => p.1 == o && offsOK (o + p.2.2.1 + p.2.2.2) l

theorem offsOK_le : ∀ (l : List (Nat × Nat × Nat × Nat)) (o : Nat), offsOK o l = true →
    ∀ p ∈ l, o ≤ p.1
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | q :: l, o, h, p, hp => by
    simp only [offsOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have := offsOK_le l _ h.2 p hp; omega

theorem pieceL_length (F : List UInt8) (p : Nat × Nat × Nat × Nat) (h : p.2.1 + p.2.2.1 ≤ F.length) :
    (pieceL F p).length = p.2.2.1 + p.2.2.2 := by
  simp only [pieceL, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

theorem flatMap_piece (F : List UInt8) : ∀ (l : List (Nat × Nat × Nat × Nat)) (o : Nat), offsOK o l = true →
    (∀ q ∈ l, q.2.1 + q.2.2.1 ≤ F.length) → ∀ p ∈ l,
    ((l.flatMap (pieceL F)).drop (p.1 - o)).take (p.2.2.1 + p.2.2.2) = pieceL F p
  | [], _, _, _, _, hp => absurd hp List.not_mem_nil
  | q :: l, o, h, hs, p, hp => by
    simp only [offsOK, Bool.and_eq_true, beq_iff_eq] at h
    have hq := pieceL_length F q (hs q List.mem_cons_self)
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [h.1, Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    · have hle := offsOK_le l _ h.2 p hp'
      rw [List.drop_append, List.drop_of_length_le (by rw [hq]; omega), List.nil_append, hq,
        show p.1 - o - (q.2.2.1 + q.2.2.2) = p.1 - (o + q.2.2.1 + q.2.2.2) by omega]
      exact flatMap_piece F l _ h.2 (fun r hr => hs r (List.mem_cons_of_mem _ hr)) p hp'

/-- The pieces' offsets, pairwise: the first at `o`, each next one where the previous ends. -/
def offsPairs (o : Nat) (l : List (Nat × Nat × Nat × Nat)) : Bool :=
  (match l.head? with | none => true | some p => p.1 == o) &&
    (l.zip l.tail).all fun ab => ab.2.1 == ab.1.1 + ab.1.2.2.1 + ab.1.2.2.2

theorem offsOK_of_pairs : ∀ (l : List (Nat × Nat × Nat × Nat)) (o : Nat), offsPairs o l = true → offsOK o l = true
  | [], _, _ => rfl
  | [p], o, h => by
    simp only [offsPairs, List.head?_cons, List.tail_cons, List.zip_nil_right, List.all_nil,
      Bool.and_true] at h
    simp only [offsOK, h, Bool.true_and]
  | p :: q :: l, o, h => by
    simp only [offsPairs, List.head?_cons, List.tail_cons, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [offsOK, Bool.and_eq_true, beq_iff_eq]
    refine ⟨h1, offsOK_of_pairs (q :: l) _ ?_⟩
    simp only [offsPairs, List.head?_cons, List.tail_cons, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [h2, h1], h3⟩

theorem pieces_pairs : offsPairs 0 pieces = true := by decide +kernel

theorem pieces_offs : offsOK 0 pieces = true := offsOK_of_pairs _ _ pieces_pairs

theorem pieces_src : pieces.all (fun p => decide (p.2.1 + p.2.2.1 ≤ front2Bytes)) = true := by decide +kernel

theorem pieces_total : (pieces.map fun p => p.2.2.1 + p.2.2.2).sum = front1Bytes := by decide +kernel

theorem expandF_toList (f : ByteArray) :
    (expandF f).data.toList = pieces.flatMap (pieceL f.data.toList) := by
  rw [expandF, foldl_pieceStep]; exact List.nil_append _

theorem flatMap_length_pieces (F : List UInt8) (hF : F.length = front2Bytes) :
    (pieces.flatMap (pieceL F)).length = front1Bytes := by
  rw [List.length_flatMap, ← pieces_total]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact pieceL_length F p (by
    have := List.all_eq_true.mp pieces_src p hp
    simp only [decide_eq_true_eq] at this; omega)

theorem expandF_size (f : ByteArray) (hf : f.size = front2Bytes) : (expandF f).size = front1Bytes := by
  have h := congrArg List.length (expandF_toList f)
  rw [Array.length_toList] at h
  rw [ByteArray.size, h, flatMap_length_pieces _ (by rw [Array.length_toList]; exact hf)]

/-- **A piece of the v1 front** is its `c` bytes of the v2 front and `z` zeros. -/
theorem expandF_piece (f : ByteArray) (hf : f.size = front2Bytes) {p : Nat × Nat × Nat × Nat}
    (hp : p ∈ pieces) :
    ((expandF f).data.toList.drop p.1).take (p.2.2.1 + p.2.2.2) =
      (f.data.toList.drop p.2.1).take p.2.2.1 ++ List.replicate p.2.2.2 0 := by
  rw [expandF_toList]
  have h := flatMap_piece f.data.toList pieces 0 pieces_offs (fun q hq => by
    have := List.all_eq_true.mp pieces_src q hq
    simp only [decide_eq_true_eq] at this
    rw [Array.length_toList]; exact le_trans this (le_of_eq hf.symm)) p hp
  rw [Nat.sub_zero] at h
  exact h

/-- Every `regions2` entry is a slice of a copy piece and of a v1 region, at the same v1 offset. -/
def regions2OK : Bool :=
  regions2.all fun r =>
    pieces.any fun p => p.2.2.2 == 0 && decide (p.2.1 ≤ r.2.2) &&
      decide (r.2.2 + (r.2.1 - r.1) ≤ p.2.1 + p.2.2.1) && decide (r.1 ≤ r.2.1) &&
      regions1.any fun q => decide (q.1 ≤ r.1) && decide (r.2.1 ≤ q.2.1) &&
        q.2.2 + (r.1 - q.1) == p.1 + (r.2.2 - p.2.1)

/-- Every compacted nonce is a nonce piece and a word of a v1 region, at the same v1 offset. -/
def nonces2OK : Bool :=
  nonces2.all fun n =>
    pieces.any fun p => p.2.1 == n.2.1 && p.2.2.1 == n.2.2 && p.2.2.2 == 8 - n.2.2 && decide (n.2.2 ≤ 8) &&
      regions1.any fun q => decide (q.1 ≤ n.1) && decide (n.1 + 8 ≤ q.2.1) && q.2.2 + (n.1 - q.1) == p.1

theorem regions2_ok : regions2OK = true := by decide +kernel

theorem nonces2_ok : nonces2OK = true := by decide +kernel

theorem list_drop_take_sub (l : List UInt8) (a b c d : Nat) (h : c + d ≤ b) :
    (((l.drop a).take b).drop c).take d = (l.drop (a + c)).take d := by
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- Every `regions2` entry ends inside the raw proof (`pzB = 135,896`) and its image inside the v2 front. -/
theorem regions2_bounds' : regions2.all (fun r => decide (r.2.1 ≤ 135896 ∧ r.2.2 + (r.2.1 - r.1) ≤ front2Bytes)) = true := by
  decide +kernel

/-- Every compacted nonce's table bytes are inside one word of the v2 front, at most 2 bytes. -/
theorem nonces2_facts : nonces2.all (fun n => decide (n.2.1 % 8 + n.2.2 ≤ 8 ∧ n.2.2 ≤ 2 ∧
    n.2.1 + n.2.2 ≤ front2Bytes)) = true := by decide +kernel

end Lvm6.CompactB2
