-- New for H6 (shape B, helper L1d): the static facts of L3's doubled tables `V.tabsB` (each a relocated deployed P17
-- table): `AllSc`, `KeysOk`, `FixOk`, `mbLinB6`, `LayOk LB` and `μBus = 13`, for the typed phase's spec at shape B.
import Lvm6PhBTabEq

/-!
# Static facts of `V.tabsB`

* `mem_tabsB`: a doubled table is `relocTabB c t0` for a copy `c < 2` and a deployed table `t0`.
* **`tabsB_sc`, `tabsB_keys`, `tabsB_fix`, `tabsB_lin`, `tabsB_layOk : LayOk LB V.tabsB`,
  `tabsB_μBus : (inst LB V.tabsB tabsB_τL).μBus = miniDepthB`** (push leaves `2·2768 = 5536`).
No run-time guard is needed for these.
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm Lvm.M3 Lvm6.Node.Mb Lvm6.MbB Lvm6.NodeB

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

theorem mem_tabsB {t : Tab} (ht : t ∈ V.tabsB) : ∃ c < 2, ∃ t0 ∈ V.base6.Ti.mbT, t = V.relocTabB c t0 := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp h; exact ⟨0, by norm_num, t0, h0, rfl⟩
  · obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp h; exact ⟨1, by norm_num, t0, h0, rfl⟩

theorem base6_sc : AllSc V.base6.Ti.mbT := by rw [base6_mbT]; exact mbTOf6_sc _ _ _
theorem base6_keys : KeysOk V.base6.Ti.mbT := by rw [base6_mbT]; exact mbTOf6_keys _ _ _
theorem base6_fix : FixOk V.base6.Ti.mbT := by rw [base6_mbT]; exact mbTOf6_fix _ _ _
theorem base6_lin : Lvm6.Mb.mbLinB6 V.base6.Ti.mbT = true := by rw [base6_mbT]; exact mbTOf6_lin _ _ _
theorem base6_layOk : LayOk Ty.L6 V.base6.Ti.mbT := by
  rw [base6_mbT]; exact mbTOf6_layOk _ _ (Lvm6.Node.Dep.mbPar6_ok _) Ty.L6 rfl (by decide)

theorem tabsB_sc : AllSc V.tabsB := by
  intro t ht
  obtain ⟨c, -, t0, h0, rfl⟩ := mem_tabsB ht
  rcases base6_sc t0 h0 with h | h
  · exact Or.inl (by simpa [V.relocTabB] using h)
  · exact Or.inr (by simpa [V.relocTabB] using h)

theorem tabsB_keys : KeysOk V.tabsB := by
  intro t ht
  obtain ⟨c, -, t0, h0, rfl⟩ := mem_tabsB ht
  obtain ⟨hr, hs⟩ := base6_keys t0 h0
  refine ⟨fun r hr' ↦ ?_, fun r hr' ↦ ?_⟩
  · obtain ⟨r0, h0', rfl⟩ := List.mem_map.mp hr'; exact hr r0 h0'
  · obtain ⟨r0, h0', rfl⟩ := List.mem_map.mp hr'; exact hs r0 h0'

theorem relocColB_fix {c : ℕ} {c0 : ColSrc} {f : ℕ → FK} {ev : List FE → FE} (h : V.relocColB c c0 = .fix f ev) :
    c0 = .fix f ev := by
  rcases c0 with ⟨_ | _, off⟩ | ⟨f0, ev0⟩ <;> simp_all [V.relocColB]

theorem tabsB_fix : FixOk V.tabsB := by
  intro t ht f ev hfe r hr
  obtain ⟨c, -, t0, h0, rfl⟩ := mem_tabsB ht
  obtain ⟨c0, hc0, e⟩ := List.mem_map.mp hfe
  rw [relocColB_fix e] at hc0
  exact base6_fix t0 h0 f ev hc0 r hr

theorem tabsB_lin : Lvm6.Mb.mbLinB6 V.tabsB = true := by
  have hb := base6_lin
  simp only [Lvm6.Mb.mbLinB6, List.all_eq_true] at hb ⊢
  intro t ht
  obtain ⟨c, -, t0, h0, rfl⟩ := mem_tabsB ht
  have h := hb t0 h0
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨⟨h1, fun k hk ↦ ?_⟩, fun col hcol ↦ ?_⟩
  · simp only [V.relocTabB, List.map_map, List.mem_append, List.mem_map, Function.comp] at hk
    rcases hk with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact h2 r.1 (List.mem_append_left _ (List.mem_map_of_mem hr))
    · exact h2 r.1 (List.mem_append_right _ (List.mem_map_of_mem hr))
  · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hcol
    rcases c0 with ⟨_ | _, off⟩ | ⟨f0, ev0⟩ <;> rfl

theorem dvd_recOff {τ : ℕ} (hτ : τ ≤ 6) : 2 ^ τ ∣ Ty.recOff :=
  (Nat.pow_dvd_pow 2 hτ).trans ⟨33 * 2 ^ 12, by simp only [Ty.recOff]; norm_num⟩

theorem tabsB_layOk : LayOk PhB.LB V.tabsB := by
  intro t ht i hi
  obtain ⟨c, hc, t0, h0, rfl⟩ := mem_tabsB ht
  have hτ : t0.τ ≤ 6 := base6_mbT_τ t0 h0
  have hi0 : i < t0.w := by simpa [V.relocTabB, Tab.w] using hi
  have hA := base6_layOk t0 h0 i hi0
  unfold Aligned at hA ⊢
  simp only [V.relocTabB, List.getElem?_map]
  rcases hg : t0.cols[i]? with _ | c0
  · simp
  rw [hg] at hA
  rcases c0 with ⟨_ | _, off⟩ | ⟨f0, ev0⟩
  · simp only [Option.map_some, V.relocColB, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    obtain ⟨h1, h2⟩ := relW_align hc hτ hA.1
    exact ⟨h1, h2, by decide⟩
  · simp only [Option.map_some, V.relocColB, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    obtain ⟨h1, h2⟩ := relW_align hc hτ (Nat.dvd_add (dvd_recOff hτ) hA.1)
    exact ⟨h1, h2, by decide⟩
  · simp [V.relocColB]

theorem pushLeaves_tabsB :
    (V.tabsB.map fun t ↦ (t.reads.length + t.seeds.length) * 2 ^ t.τ).sum = 5536 := by
  have e : ∀ c, (V.base6.Ti.mbT.map (V.relocTabB c)).map (fun t ↦ (t.reads.length + t.seeds.length) * 2 ^ t.τ) =
      V.base6.Ti.mbT.map fun t ↦ (t.reads.length + t.seeds.length) * 2 ^ t.τ := fun c ↦ by
    simp only [List.map_map]
    exact List.map_congr_left fun t _ ↦ by simp [V.relocTabB]
  have h := pushLeaves_mbTOf6 P6 wa6 wv6
  rw [← base6_mbT] at h
  unfold V.tabsB
  rw [List.map_append, List.sum_append, e 0, e 1, h]

theorem tabsB_μBus : (inst PhB.LB V.tabsB tabsB_τL).μBus = miniDepthB := by
  rw [LeanVM.Protocol.M3Instance.μBus, pushLeaves_inst, pushLeaves_tabsB]
  decide

end Lvm6.PhBTab
