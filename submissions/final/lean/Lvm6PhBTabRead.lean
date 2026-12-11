-- New for H6 (shape B, helper L1d): the per-copy read→seed fact of the doubled mini-bus, on copy `t`'s P17 view
-- (`viewB t q`), in the form `readdOk_of_chk6`'s `hbus` takes. Needs the run-time Boolean `capInB` (every deployed
-- cap read block lies inside the `com` region, where `viewB t` is the relocation `vB t`).
import Lvm6PhBTabStatic

/-!
# Copy `t`'s reads read copy `t`'s seeds, on the view

* `colInB`, **`capInB : Bool`** (cheap: the deployed tables' first two columns of every read table lie in
  `[9·2^20, 10·2^20)`); `capIn_of`: its meaning at each cap read `k`.
* `mbRead_tabsB` (B stack): under `LayOk`/`M3Holds` of `V.tabsB`, copy `t`'s read row `x` of cap read `k` reads a
  copy-`t` seed row (`mbRead_seededBA/BB` through `tabsB_eq`).
* **`hbus_view`**: the same on `toPair (viewB t q)` at the P17 placements, given `capInB = true` and
  `M3Holds (inst LB V.tabsB tabsB_τL) () (stackOf LB (toPairB q).1 (toPairB q).2)` — exactly `readdOk_of_chk6`'s
  `hbus` at `mbPar6 layQ6`.
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm Lvm.M3 LeanVM.Protocol LeanVM.Parameters Lvm6.Node.Mb Lvm6.MbB Lvm6.NodeB Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Asm (comCell_main6)

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-- A committed `C_main` column of height `2^τ` inside the `com` region. -/
def colInB (τ : ℕ) : ColSrc → Bool
  | .com false off => decide (9 * 2 ^ 20 ≤ off) && decide (off + 2 ^ τ ≤ 10 * 2 ^ 20)
  | _ => true

/-- **The run-time Boolean of the per-copy split**: every deployed read table's address and value columns lie in the
`com` region (the P17 cap words are `com` words). -/
def capInB : Bool :=
  V.base6.Ti.mbT.all fun t ↦ !t.seeds.isEmpty || (t.cols.take 2).all (colInB t.τ)

theorem capIn_of (h : capInB = true) {k : ℕ} (hk : k < capTaus6.length) :
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wa6 k) ∧ alignW P6 capTaus6[k] (wa6 k) + 2 ^ capTaus6[k] ≤ 10 * 2 ^ 20) ∧
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wv6 k) ∧ alignW P6 capTaus6[k] (wv6 k) + 2 ^ capTaus6[k] ≤ 10 * 2 ^ 20) := by
  have hg := mbTOf6_get_read P6 wa6 wv6 hk
  rw [← base6_mbT] at hg
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hg
  have hm := List.all_eq_true.mp h _ (hget ▸ List.getElem_mem hj)
  simp only [QTyped.readTab, List.isEmpty_nil, Bool.not_true, Bool.false_or, List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, colInB, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1, hm.2⟩

/-! ## Copy `t` on the B stack -/

theorem getD_capTaus {k : ℕ} (hk : k < capTaus6.length) : capTaus6.getD k 0 = capTaus6[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem τ_capTaus {k : ℕ} (hk : k < capTaus6.length) : capTaus6[k] ≤ 6 :=
  mbStatic6.τle _ (List.getElem_mem hk)

theorem alignW_waB {t : ℕ} (ht : t < 2) (wa : ℕ → ℕ) {k : ℕ} (hk : k < capTaus6.length) :
    alignW (parB P6 t) capTaus6[k] (waB P6 wa t k) = relW t (alignW P6 capTaus6[k] (wa k)) := by
  unfold waB; rw [getD_capTaus hk]
  exact alignW_parB P6 t (relW_align ht (τ_capTaus hk) (alignW_ok P6 ((τ_capTaus hk).trans (by decide)) _).1)

/-- **Copy `t`'s reads read copy `t`'s seeds** on the B stack (L3's tables). -/
theorem mbRead_tabsB {t : ℕ} (ht : t < 2) (qm : Column PhB.LB.nuMain) (qr : Column PhB.LB.nuRec)
    (hM : M3Holds (inst PhB.LB V.tabsB tabsB_τL) () (Lvm6.Mb.stackOf PhB.LB qm qr))
    {k : ℕ} (hk : k < capTaus6.length) {x : ℕ} (hx : x < 2 ^ capTaus6[k]) :
    ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
      Lvm6.Mb.comCellG PhB.LB qm qr false (relW t (alignW P6 capTaus6[k] (wa6 k)) + x) =
        FK.toBF64 (FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
      Lvm6.Mb.comCellG PhB.LB qm qr false (relW t (alignW P6 capTaus6[k] (wv6 k)) + x) =
        Lvm6.Mb.comCellG PhB.LB qm qr false (soB t + 2 ^ mbBlk6 * seedBlocks6[i] + x') := by
  have gen : ∀ (ts : List Tab) (_ : ts = V.tabsB) (hτ : ∀ t ∈ ts, t.τ ≤ PhB.LB.μ) (_ : LayOk PhB.LB ts)
      (_ : M3Holds (inst PhB.LB ts hτ) () (Lvm6.Mb.stackOf PhB.LB qm qr)), ∃ i, ∃ hi : i < seedBlocks6.length,
      ∃ x' < 2 ^ mbBlk6,
      Lvm6.Mb.comCellG PhB.LB qm qr false (alignW (parB P6 t) capTaus6[k] (waB P6 wa6 t k) + x) =
        FK.toBF64 (FK.x ^ ((parB P6 t).sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
      Lvm6.Mb.comCellG PhB.LB qm qr false (alignW (parB P6 t) capTaus6[k] (waB P6 wv6 t k) + x) =
        Lvm6.Mb.comCellG PhB.LB qm qr false (soB t + 2 ^ mbBlk6 * seedBlocks6[i] + x') := by
    intro ts hts hτ hlay hM'
    rw [tabsB_eq] at hts
    subst hts
    interval_cases t
    · exact mbRead_seededBA _ _ _ _ _ _ _ _ PhB.LB hτ qm qr hlay hM' hk hx
    · exact mbRead_seededBB _ _ _ _ _ _ _ _ PhB.LB hτ qm qr hlay hM' hk hx
  obtain ⟨i, hi, x', hx', h1, h2⟩ := gen V.tabsB rfl tabsB_τL tabsB_layOk hM
  rw [alignW_waB ht wa6 hk] at h1
  rw [alignW_waB ht wv6 hk] at h2
  exact ⟨i, hi, x', hx', h1, h2⟩

/-! ## On the view -/

theorem comCellG_B (q : Stack) {w : ℕ} (hw : w < 2 ^ 23) :
    Lvm6.Mb.comCellG PhB.LB (toPairB q).1 (toPairB q).2 false w = q w := by
  simp only [Lvm6.Mb.comCellG, toPairB, colOf, Bool.false_eq_true, if_false, dif_pos hw, Vector.getElem_ofFn]

/-- A `com` block of the view is the relocated block of the B stack. -/
theorem view_com {t : ℕ} (q : Stack) {a τ x : ℕ} (h1 : 9 * 2 ^ 20 ≤ a) (h2 : a + 2 ^ τ ≤ 10 * 2 ^ 20) (hx : x < 2 ^ τ) :
    viewB t q (a + x) = q (relW t a + x) := by
  have hx' : x < 2 ^ τ := hx
  generalize 2 ^ τ = d at h2 hx'
  rw [viewB_of_vB q (vB_com t (by omega) (by omega)), relW, vB_com t h1 (by omega), Option.getD_some]
  exact congrArg q (by omega)

/-- **The per-copy mini-bus fact on the view** (`readdOk_of_chk6`'s `hbus` at `mbPar6 layQ6`). -/
theorem hbus_view (hG : capInB = true) {t : ℕ} (ht : t < 2) (q : Stack)
    (hM : M3Holds (inst PhB.LB V.tabsB tabsB_τL) () (Lvm6.Mb.stackOf PhB.LB (toPairB q).1 (toPairB q).2)) :
    ∀ k (hk : k < capTaus6.length), ∀ x < 2 ^ capTaus6[k],
      ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
        comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false (alignW P6 capTaus6[k] (wa6 k) + x) =
          FK.toBF64 (FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
        comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false (alignW P6 capTaus6[k] (wv6 k) + x) =
          comCell L6 (toPair (viewB t q)).1 (toPair (viewB t q)).2 false
            (QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x') := by
  intro k hk x hx
  obtain ⟨⟨ha1, ha2⟩, ⟨hv1, hv2⟩⟩ := capIn_of hG hk
  obtain ⟨i, hi, x', hx', h1, h2⟩ := mbRead_tabsB ht _ _ hM hk hx
  have hq := mbStatic6.seedLt _ (List.getElem_mem hi)
  refine ⟨i, hi, x', hx', ?_⟩
  have ea := view_com (t := t) q ha1 ha2 hx
  have ev := view_com (t := t) q hv1 hv2 hx
  have ra : relW t (alignW P6 capTaus6[k] (wa6 k)) = alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
    rw [relW, vB_com t ha1 (by omega), Option.getD_some]
  have rv : relW t (alignW P6 capTaus6[k] (wv6 k)) = alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
    rw [relW, vB_com t hv1 (by omega), Option.getD_some]
  have hs' : 2 ^ mbBlk6 * seedBlocks6[i] + x' < 2 ^ 18 := by simp only [mbBlk6] at hx' ⊢; omega
  have est : viewB t q (QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x') =
      q (soB t + (2 ^ mbBlk6 * seedBlocks6[i] + x')) := by
    rw [show QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x' = QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i] + x') by
      simp only [QD.streamIdx]; omega]
    exact viewB_of_vB q (vB_stream t hs')
  generalize capTaus6[k] = τ at ha1 ha2 hv1 hv2 hx h1 h2 ea ev ra rv ⊢
  generalize alignW P6 τ (wa6 k) = a at ha1 ha2 h1 ea ra ⊢
  generalize alignW P6 τ (wv6 k) = v at hv1 hv2 h2 ev rv ⊢
  generalize 2 ^ mbBlk6 * seedBlocks6[i] = b at h1 h2 hs' est ⊢
  generalize 2 ^ τ = d at ha2 hv2 hx
  rw [ra] at h1 ea
  rw [rv] at h2 ev
  have hS : QD.streamIdx b + x' < 2 ^ 24 := by simp only [QD.streamIdx, QD.recSlot]; omega
  rw [comCellG_B q (by omega)] at h1
  rw [comCellG_B q (by omega), comCellG_B q (by simp only [soB, SPB.streamSlotB]; split <;> omega)] at h2
  refine ⟨?_, ?_⟩
  · rw [comCell_main6 _ (by omega), ea, h1]
  · rw [comCell_main6 _ (by omega), ev, h2, comCell_main6 _ hS, est, Nat.add_assoc]

end Lvm6.PhBTab
