-- New for H6 (shape B, helper L1d): the per-copy read→seed fact on copy `t`'s P17 view (`viewB t q`), in the form
-- `readdOk_of_chk6`'s `hbus` takes. Needs the run-time Boolean `capInB` (every deployed cap read block lies inside the
-- `com` region, where `viewB t` is the relocation `vB t`), from the pointer relation `PtrB` of the B stack's pair
-- (the one-hot lookup's weak relation).
import Lvm6NodeBGood

/-!
# Copy `t`'s reads read copy `t`'s seeds, on the view

* `colInB`, **`capInB : Bool`** (cheap: the deployed tables' first two columns of every read table lie in
  `[9·2^20, 9·2^20 + 15·2^16)`, and (l34) the seed blocks below `3·2^12`); `capIn_of`, `seedIn_of`: its meaning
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

/-- A committed `C_main` column of height `2^τ` inside the `com` region's whole pieces 8–14 (w44). -/
def colInB (τ : ℕ) : ColSrc → Bool
  | .com false off => decide (9 * 2 ^ 20 + 8 * 2 ^ 16 ≤ off) && decide (off + 2 ^ τ ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16)
  | _ => true

/-- **The run-time Boolean of the per-copy split**: every deployed read table's address and value columns lie in the
placed `com` region (the P17 cap words are `com` words; w44: in the whole pieces 8–14, each a shift onto one lane),
and every seed block lies in the placed stream words (below `2^17`). -/
def capInB : Bool :=
  (V.base6.Ti.mbT.all fun t ↦ !t.seeds.isEmpty || (t.cols.take 2).all (colInB t.τ)) &&
    seedBlocks6.all fun b ↦ decide (b < 2 ^ 13)

theorem capIn_of (h : capInB = true) {k : ℕ} (hk : k < capTaus6.length) :
    (9 * 2 ^ 20 + 8 * 2 ^ 16 ≤ alignW P6 capTaus6[k] (wa6 k) ∧
      alignW P6 capTaus6[k] (wa6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) ∧
    (9 * 2 ^ 20 + 8 * 2 ^ 16 ≤ alignW P6 capTaus6[k] (wv6 k) ∧
      alignW P6 capTaus6[k] (wv6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) := by
  replace h := ((Bool.and_eq_true _ _).mp h).1
  have hg := mbTOf6_get_read P6 wa6 wv6 hk
  rw [← base6_mbT] at hg
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hg
  have hm := List.all_eq_true.mp h _ (hget ▸ List.getElem_mem hj)
  simp only [QTyped.readTab, List.isEmpty_nil, Bool.not_true, Bool.false_or, List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, colInB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1, hm.2⟩

theorem seedIn_of (h : capInB = true) {i : ℕ} (hi : i < seedBlocks6.length) : seedBlocks6[i] < 2 ^ 13 := by
  have h2 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ (List.getElem_mem hi)
  simpa using h2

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
  hbus_viewP ⟨fun _ ↦ capIn_of hG, fun _ ↦ seedIn_of hG⟩ ht q hM

end Lvm6.PhBTab
