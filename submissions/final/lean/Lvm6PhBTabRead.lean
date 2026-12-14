-- New for H6 (shape B, helper L1d): the per-copy read→seed fact on copy `t`'s P17 view (`viewB t q`), in the form
-- `readdOk_of_chk6`'s `hbus` takes. Needs the run-time Boolean `capInB` (every deployed cap read block lies inside the
-- `com` region, where `viewB t` is the relocation `vB t`), from the pointer relation `PtrB` of the B stack's pair
-- (the one-hot lookup's weak relation).
import Lvm6NodeBGood

/-!
# Copy `t`'s reads read copy `t`'s seeds, on the view

* `colInB`, **`capInB : Bool`** (cheap: the deployed tables' first two columns of every read table lie in
  `[9·2^20, 9·2^20 + 15·2^16)`, and (C36) the seed blocks below `4352`); `capIn_of`, `seedIn_of`: its meaning
  (`CapInP`).
* **`hbus_view`**: copy `t`'s read rows read copy `t`'s seeds on `toPair (viewB t q)` at the P17 placements, given
  `capInB = true` and `PtrB (toPairB q)`: exactly `readdOk_of_chk6`'s `hbus` at `mbPar6 layQ6` (`hbus_viewP`).
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm Lvm.M3 LeanVM.Protocol LeanVM.Parameters Lvm6.Node.Mb Lvm6.NodeB Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Asm (comCell_main6)

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-- A committed `C_main` column of height `2^τ` inside the `com` region. -/
def colInB (τ : ℕ) : ColSrc → Bool
  | .com false off => decide (9 * 2 ^ 20 ≤ off) && decide (off + 2 ^ τ ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16)
  | _ => true

/-- C36: the first and last word of a `com` column of height `2^τ` lie on placed pages in both copies. -/
def colLiveB (τ : ℕ) : ColSrc → Bool
  | .com false off =>
    decide (comDead 0 (off - 9 * 2 ^ 20) = false ∧ comDead 0 (off - 9 * 2 ^ 20 + (2 ^ τ - 1)) = false ∧
      comDead 1 (off - 9 * 2 ^ 20) = false ∧ comDead 1 (off - 9 * 2 ^ 20 + (2 ^ τ - 1)) = false)
  | _ => true

/-- **The run-time Boolean of the per-copy split**: every deployed read table's address and value columns lie in the
placed `com` region (the P17 cap words are `com` words; l34: below half-block 15, which has no B place), every
seed block lies in the placed stream words (C36: below word `16·4352 = 69,632`), and (C36) every read column lies
on placed pages in both copies. -/
def capInB : Bool :=
  (V.base6.Ti.mbT.all fun t ↦ !t.seeds.isEmpty || (t.cols.take 2).all (colInB t.τ)) &&
    (seedBlocks6.all fun b ↦ decide (b < 4352)) &&
    (V.base6.Ti.mbT.all fun t ↦ !t.seeds.isEmpty || (t.cols.take 2).all (colLiveB t.τ))

theorem capIn_of (h : capInB = true) {k : ℕ} (hk : k < capTaus6.length) :
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wa6 k) ∧
      alignW P6 capTaus6[k] (wa6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) ∧
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wv6 k) ∧
      alignW P6 capTaus6[k] (wv6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) := by
  replace h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
  have hg := mbTOf6_get_read P6 wa6 wv6 hk
  rw [← base6_mbT] at hg
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hg
  have hm := List.all_eq_true.mp h _ (hget ▸ List.getElem_mem hj)
  simp only [QTyped.readTab, List.isEmpty_nil, Bool.not_true, Bool.false_or, List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, colInB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1, hm.2⟩

theorem seedIn_of (h : capInB = true) {i : ℕ} (hi : i < seedBlocks6.length) : seedBlocks6[i] < 4352 := by
  have h2 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2 _ (List.getElem_mem hi)
  simpa using h2

/-- C36: the read columns lie on placed pages (`CapInP`'s third part). -/
theorem liveIn_of (h : capInB = true) {k : ℕ} (hk : k < capTaus6.length) {t : ℕ} (ht : t < 2) :
    (comDead t (alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20) = false ∧
      comDead t (alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20 + (2 ^ capTaus6[k] - 1)) = false) ∧
    (comDead t (alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20) = false ∧
      comDead t (alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20 + (2 ^ capTaus6[k] - 1)) = false) := by
  replace h := ((Bool.and_eq_true _ _).mp h).2
  have hg := mbTOf6_get_read P6 wa6 wv6 hk
  rw [← base6_mbT] at hg
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hg
  have hm := List.all_eq_true.mp h _ (hget ▸ List.getElem_mem hj)
  simp only [QTyped.readTab, List.isEmpty_nil, Bool.not_true, Bool.false_or, List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, colLiveB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨v0, v1, v2, v3⟩⟩ := hm
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact ⟨⟨a0, a1⟩, ⟨v0, v1⟩⟩
  · exact ⟨⟨a2, a3⟩, ⟨v2, v3⟩⟩

/-- **The per-copy read→seed fact on the view** (`readdOk_of_chk6`'s `hbus` at `mbPar6 layQ6`), from `capInB` and
the pointer relation `PtrB` of the B stack's pair. -/
theorem hbus_view (hG : capInB = true) {t : ℕ} (ht : t < 2) (q : Stack) (hM : PtrB (toPairB q)) :
    ∀ k (hk : k < capTaus6.length), ∀ x < 2 ^ capTaus6[k],
      ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
        comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false (alignW P6 capTaus6[k] (wa6 k) + x) =
          FK.toBF64 (FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
        comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false (alignW P6 capTaus6[k] (wv6 k) + x) =
          comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false
            (QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x') :=
  hbus_viewP ⟨fun _ ↦ capIn_of hG, fun _ ↦ seedIn_of hG, fun _ hk _ ht ↦ liveIn_of hG hk ht⟩ ht q hM

end Lvm6.PhBTab
