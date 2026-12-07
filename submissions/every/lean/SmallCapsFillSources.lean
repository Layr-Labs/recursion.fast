import SmallCapsFillStatic

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase)

attribute [local irreducible] fillSources reqs fillTab

theorem fillWords_checked : fillTab.all fillWordOk = true := by
  rw [fillTab_memo,List.all_eq_true]
  intro entry h
  obtain ⟨r,hr,belongs⟩ := List.mem_flatMap.mp h
  have check := List.all_eq_true.mp fill_ok.2.2.1 r hr
  have above := of_decide_eq_true (List.all_eq_true.mp reqs_ge r hr)
  unfold reqOK at check
  rw [getD_eq_getD_drop _ _ above,fillSources_eq] at check
  have kept : sourceKept (fillSources.getD (r.1-4983) default) = true := by
    by_cases h : r.1-4983 < fillSources.length
    · apply List.all_eq_true.mp fillSources_checked
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    · rw [List.getD_eq_default _ _ (by omega)]
      decide
  generalize fillSources.getD (r.1-4983) default = src at check belongs kept
  cases src with
  | cap | opn => simp [cpOf] at belongs
  | smp p =>
    simp only [cpOf,List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with rfl|rfl <;> rfl
  | rd off width =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    have widthEq := check.1.1
    subst width
    simp only [sourceKept,decide_eq_true_eq] at kept
    simp only [cpOf,List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with rfl|rfl
    · simpa [fillWordOk,kept.1]
    · simp [fillWordOk,show 5+off/8+1-5 = off/8+1 by omega,kept.2]
      omega

end Multiproof.SmallCaps
