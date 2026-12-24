-- Step-16 `1-SP` child readers (`childB0`, `childB1`, `witOfB`) directly on `M_32 = 21` stack `q32`,
-- and exact equality to `Lvm6.Inner4Ary.Node.wsOfQ4` / `sigOfQ4` on `viewB q32` (zero legacy 3L imports!).
import PackedBundle0266
import Lvm6Inner4Node

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node

/-- Copy 0 (`Pure4`) `STREAM_0` words read directly from `unpackStack32 q32` at `29 * 2^15 + [0, 19771)`. -/
def wsB0 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 19771 then BF64.toBitVec (unpackStack32 q32 (29 * 2 ^ 15 + j)) else BF64.toBitVec 0

/-- Copy 1 (`Leaf4`) `STREAM_1` words read directly from `unpackStack32 q32` at `30 * 2^15 + [0, 27072)`. -/
def wsB1 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 27072 then BF64.toBitVec (unpackStack32 q32 (30 * 2 ^ 15 + j)) else BF64.toBitVec 0

/-- Copy 0 (`Pure4`) signature read directly from `unpackStack32 q32` at `479 * 2^11`. -/
def sigB0 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (479 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg

/-- Copy 1 (`Leaf4`) signature read directly from `unpackStack32 q32` at `495 * 2^11`. -/
def sigB1 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (495 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg

/-- Copy 0 (`Pure4`) signed child extracted from Step-16 `1-SP` stack `q32`. -/
def childB0 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planPure4_t7 (wsB0 q32)
  ⟨reassemble4 planPure4_t7 tr, tr, sigB0 q32⟩

/-- Copy 1 (`Leaf4`) signed child extracted from Step-16 `1-SP` stack `q32`. -/
def childB1 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planLeaf4_t8 (wsB1 q32)
  ⟨reassemble4 planLeaf4_t8 tr, tr, sigB1 q32⟩

/-- Step-16 `1-SP` witness extracted from `(x, q32)`. -/
def witOfB (x : Lvm6.Hdr) (q32 : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB0 q32) (childB1 q32)

private theorem readEntries_congr_takeB {B₁ B₂ : List UInt8} :
    ∀ (o : ℕ) (ls : List ℕ), (∀ p < o + Lvm.QLink.slenS ls, B₁.getD p 0 = B₂.getD p 0) →
      o + Lvm.QLink.slenS ls ≤ B₁.length → o + Lvm.QLink.slenS ls ≤ B₂.length →
      Lvm.QLink.readEntries B₁ o ls = Lvm.QLink.readEntries B₂ o ls
  | _, [], _, _, _ => rfl
  | o, len :: ls, heq, h1, h2 => by
    have hslen_cons : Lvm.QLink.slenS (len :: ls) = 40 + len + Lvm.QLink.slenS ls := rfl
    rw [hslen_cons] at heq h1 h2
    simp only [Lvm.QLink.readEntries]
    refine congrArg₂ List.cons ?_ (readEntries_congr_takeB (o + 40 + len) ls
      (fun p hp => heq p (by omega)) (by omega) (by omega))
    refine Prod.ext ?_ ?_
    · apply ByteArray.ext
      apply Array.ext'
      simp only [Lvm.QLink.entryAt, List.toList_toArray]
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      have hi : i < len := by simp at hi1; omega
      have hget := heq (o + 8 + i) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + 8 + i < B₁.length by omega),
        List.getElem?_eq_getElem (show o + 8 + i < B₂.length by omega), Option.getD_some] at hget
      simpa only [List.getElem_take, List.getElem_drop] using hget
    · apply Vector.ext; intro i hi
      simp only [Lvm.QLink.entryAt, Vector.getElem_ofFn]
      exact heq (o + 8 + len + i) (by omega)

private theorem decode6_congr_prefix {P : List Lvm6.Q.PE6} {ws₁ ws₂ : List Word} {n : ℕ}
    (hSz : Lvm6.Q.hashedLen6 P ≤ 8 * n) (h1 : n ≤ ws₁.length) (h2 : n ≤ ws₂.length)
    (hpre : ws₁.take n = ws₂.take n) :
    Lvm6.Q.decode6 P ws₁ = Lvm6.Q.decode6 P ws₂ := by
  have hb1 : (wordsBytes ws₁).length = 8 * ws₁.length := wordsBytes_length ws₁
  have hb2 : (wordsBytes ws₂).length = 8 * ws₂.length := wordsBytes_length ws₂
  have htn : (wordsBytes (ws₁.take n)).length = 8 * n := by
    rw [wordsBytes_length, List.length_take, Nat.min_eq_left h1]
  have hw1 : wordsBytes ws₁ = wordsBytes (ws₁.take n) ++ wordsBytes (ws₁.drop n) := by
    conv_lhs => rw [← List.take_append_drop n ws₁]
    simp only [wordsBytes, List.flatMap_append]
  have hw2 : wordsBytes ws₂ = wordsBytes (ws₁.take n) ++ wordsBytes (ws₂.drop n) := by
    conv_lhs => rw [← List.take_append_drop n ws₂, ← hpre]
    simp only [wordsBytes, List.flatMap_append]
  have hslen : 1 + Lvm.QLink.slenS (P.map Lvm6.Q.PE6.len) = Lvm6.Q.hashedLen6 P := by
    unfold Lvm.QLink.slenS Lvm6.Q.hashedLen6
    rw [List.map_map]; rfl
  refine readEntries_congr_takeB 1 (P.map Lvm6.Q.PE6.len) (fun p hp => ?_) (by omega) (by omega)
  have hp' : p < (wordsBytes (ws₁.take n)).length := by omega
  rw [hw1, hw2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hp', List.getElem?_append_left hp']

private theorem hashedLen6_pure4_le : Lvm6.Q.hashedLen6 planPure4_t7 ≤ 8 * 19771 := by
  rw [plans4_verified.2.2.2.2.2.2.1]; decide
private theorem hashedLen6_leaf4_le : Lvm6.Q.hashedLen6 planLeaf4_t8 ≤ 8 * 27072 := by
  rw [plans4_verified.2.1]; decide

/-- `decode6 planPure4_t7 (wsB0 q32)` equals `decode6 planPure4_t7 (wsOfQ4 0 (viewB q32))`. -/
theorem decode6_wsB0_eq (q32 : Stack) :
    Lvm6.Q.decode6 planPure4_t7 (wsB0 q32) = Lvm6.Q.decode6 planPure4_t7 (wsOfQ4 0 (viewB q32)) := by
  refine decode6_congr_prefix hashedLen6_pure4_le (by simp [wsB0]) (by simp [wsOfQ4]) ?_
  apply List.ext_getElem (by simp [wsB0, wsOfQ4]) fun j hj1 hj2 => ?_
  have hj : j < 19771 := by simp [wsB0] at hj1; exact hj1
  simp only [List.getElem_take, wsB0, wsOfQ4, List.getElem_map, List.getElem_range, ite_eq_left hj]
  refine congrArg BF64.toBitVec ?_
  have h1 : 2 ^ 15 * (10 + 0) + j = 10 * 2 ^ 15 + j := by omega
  rw [h1]
  unfold viewB
  split_ifs
  · omega
  · exact congrArg (unpackStack32 q32) (by omega)
  all_goals omega

/-- `decode6 planLeaf4_t8 (wsB1 q32)` equals `decode6 planLeaf4_t8 (wsOfQ4 1 (viewB q32))`. -/
theorem decode6_wsB1_eq (q32 : Stack) :
    Lvm6.Q.decode6 planLeaf4_t8 (wsB1 q32) = Lvm6.Q.decode6 planLeaf4_t8 (wsOfQ4 1 (viewB q32)) := by
  refine decode6_congr_prefix hashedLen6_leaf4_le (by simp [wsB1]) (by simp [wsOfQ4]) ?_
  apply List.ext_getElem (by simp [wsB1, wsOfQ4]) fun j hj1 hj2 => ?_
  have hj : j < 27072 := by simp [wsB1] at hj1; exact hj1
  simp only [List.getElem_take, wsB1, wsOfQ4, List.getElem_map, List.getElem_range, ite_eq_left hj]
  refine congrArg BF64.toBitVec ?_
  have h1 : 2 ^ 15 * (10 + 1) + j = 11 * 2 ^ 15 + j := by omega
  rw [h1]
  unfold viewB
  split_ifs
  · omega
  · omega
  · omega
  · exact congrArg (unpackStack32 q32) (by omega)
  all_goals omega

private theorem sigAt'_congr {f g : ℕ → FK} {b : ℕ} (h : ∀ j < 597, f (b + j) = g (b + j)) :
    Lvm.QSig.sigAt' f b = Lvm.QSig.sigAt' g b := by
  have h0 : f b = g b := by simpa using h 0 (by decide)
  have hdig : ∀ off : ℕ, off + 4 ≤ 597 →
      Lvm.QSig.digAt f (b + off) = Lvm.QSig.digAt g (b + off) := fun off hoff ↦ by
    unfold Lvm.QSig.digAt Lvm.Wots.digOfW
    apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    have hlt : k / 8 < 4 := by omega
    have h1 := h (off + k / 8) (by omega)
    rw [Nat.add_assoc, h1]
  unfold Lvm.QSig.sigAt'
  have hc : (List.range wotsLen).map (fun i ↦ Lvm.QSig.digAt f (b + 1 + 4 * i)) =
      (List.range wotsLen).map (fun i ↦ Lvm.QSig.digAt g (b + 1 + 4 * i)) :=
    List.map_congr_left fun i hi ↦ by
      have hi' : i < wotsLen := List.mem_range.mp hi
      have hw : wotsLen = 133 := rfl
      simpa only [Nat.add_assoc] using hdig (1 + 4 * i) (by omega)
  have hp : (List.range sigHeight).map (fun t ↦ Lvm.QSig.digAt f (b + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t ↦ Lvm.QSig.digAt g (b + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ by
      have ht' : t < sigHeight := List.mem_range.mp ht
      have hh : sigHeight = 16 := rfl
      simpa only [Nat.add_assoc] using hdig (533 + 4 * t) (by omega)
  rw [h0, hc, hp]

/-- `sigB0 q32` equals `sigOfQ4 0 (viewB q32)`. -/
theorem sigB0_eq_sigOfQ4 (q32 : Stack) : sigB0 q32 = sigOfQ4 0 (viewB q32) := by
  unfold sigB0 sigOfQ4
  simp only [↓reduceIte]
  refine sigAt'_congr fun j hj ↦ ?_
  rw [Nat.add_sub_cancel_left]
  refine congrArg FK.ofBF64 ?_
  unfold viewB
  split_ifs
  · omega
  · omega
  · exact congrArg (unpackStack32 q32) (by omega)
  all_goals omega

/-- `sigB1 q32` equals `sigOfQ4 1 (viewB q32)`. -/
theorem sigB1_eq_sigOfQ4 (q32 : Stack) : sigB1 q32 = sigOfQ4 1 (viewB q32) := by
  unfold sigB1 sigOfQ4
  simp only [Nat.one_ne_zero, ↓reduceIte]
  refine sigAt'_congr fun j hj ↦ ?_
  rw [Nat.add_sub_cancel_left]
  refine congrArg FK.ofBF64 ?_
  unfold viewB
  split_ifs
  · omega
  · omega
  · omega
  · omega
  · exact congrArg (unpackStack32 q32) (by omega)
  all_goals omega

end Lvm6.NodeB
