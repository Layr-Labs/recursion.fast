import SmallCapsFillSources

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase)

attribute [local irreducible] fillSources reqs fillTab

theorem layeredFill_checked : layeredFillTab.all (cpOK 33554432 67108864) = true := by
  rw [layeredFillTab,List.all_eq_true]
  intro e he
  obtain ⟨⟨b,src,dst⟩,mem,rfl⟩ := List.mem_map.mp he
  have h := List.all_eq_true.mp fill_ok.1 _ mem
  cases b
  · have hit := List.all_eq_true.mp fillWords_checked _ mem
    simp only [fillWordOk,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨_,k⟩ := hit
    obtain ⟨_,bound,_⟩ := layoutWord_local k (by decide : (8:Nat) ≠ 0) (j := 0)
      (by norm_num)
    change localOffset (8*(src-5))/8+0 < 8697 at bound
    simp only [cpOK,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [relocatedSource,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,cpOK,
      Bool.and_eq_true,decide_eq_true_eq,Bool.not_true,Bool.false_or,denseBase,regs] at *
    obtain ⟨⟨⟨⟨⟨_,low⟩,high⟩,_⟩,_⟩,_⟩ := h
    repeat' apply And.intro
    all_goals first | omega | (simp <;> omega)
  · exact h

theorem relocated_dst (e : Bool × Nat × Nat) : (relocatedSource e).2.2 = e.2.2 := by
  unfold relocatedSource
  split <;> rfl

theorem layeredFillDests :
    (layeredFillTab.map fun e => e.2.2) = fillTab.map fun e => e.2.2 := by
  rw [layeredFillTab,List.map_map]
  exact List.map_congr_left fun e _ => relocated_dst e

theorem layeredFill_ok : layeredFillTab.all (cpOK 33554432 67108864) = true ∧
    (layeredFillTab.map fun e => e.2.2).Nodup := by
  rw [layeredFillDests]
  exact ⟨layeredFill_checked,fill_ok.2.1⟩

end Multiproof.SmallCaps
