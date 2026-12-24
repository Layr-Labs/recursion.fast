import PackedRisk

namespace Lvm6.Balanced.PackedTable
open RecursionFast Finset LatePoint Table Adaptive.DensePruning Packed674
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
attribute [local irreducible] risk

def block (l : Fin 3) (z : Completion []) : Block l [] :=
  match l with
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2

theorem block_projected (l : Fin 3) (u : Assignment keys) (g : HiddenGroup l []) :
    block l (projected [] u) g = u (groupKey g) := by
  fin_cases l <;> rfl

theorem logged_coordinate (l : Layer) (k : Fin 3) (hk : k.val = l.idx)
    (L : Log) (u : Assignment keys) (i : Position k) (v : Nat)
    (h : (l.point i.val).runLog L = some v) :
    (iid k (block k (projected [] (Table.complete L u))) i).toNat = v := by
  rw [iid_apply,block_projected]
  rw [Layer.point,Layer.request_eq,OProg.runLog] at h
  let g := (hiddenSplit k [] ((positions k).symm i)).1
  have eq : (groupKey g).val = DomainLog.request l.idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [hk]
  unfold Table.complete
  change Layer.little ⟨(((answer L (groupKey g).val).map Prod.snd).getD (u (groupKey g))).toArray⟩ _ _ = _
  rw [eq,answer]
  cases e : L.find? (fun x => decide (x.1 = DomainLog.request l.idx (i.val/4))) with
  | none => simp [e] at h
  | some x => simpa [e,OProg.runLog] using h

private theorem outside (z : Completion []) (s : ∀ l, Finset (Block l []))
    (h : z ∉ three [] (s 0) (s 1) (s 2)) (l : Fin 3) : block l z ∉ s l := by
  have hm : z.1 ∉ s 0 ∧ z.2.1 ∉ s 1 ∧ z.2.2 ∉ s 2 := by
    simpa only [three,mem_union,mem_product,mem_univ,and_true,true_and,not_or,and_assoc] using h
  fin_cases l
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

attribute [local irreducible] three projected
set_option linter.constructorNameAsVariable false in
theorem good_completion {L : Log} (h : risk L < 1) :
    ∃ z : Completion [], (∀ k, ¬ MarkedFamily (iid k (block k z)) ∧
      ¬ Repeats 16 (iid k (block k z))) ∧
      ∀ l : Layer, ∀ k : Fin 3, k.val = l.idx → ∀ i : Position k, ∀ v,
        (l.point i.val).runLog L = some v → (iid k (block k z) i).toNat = v := by
  refine Exists.elim (risk_good (L := L) h) ?_
  intro u hu
  let z := projected [] (Table.complete L u)
  refine ⟨z,?_,fun l k hk i v => logged_coordinate l k hk L u i v⟩
  intro k
  constructor
  · intro hm
    exact outside z markedSet (fun e => hu (mem_union_left _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hm⟩)
  · intro hr
    exact outside z repeatedSet (fun e => hu (mem_union_right _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hr⟩)

end
end Lvm6.Balanced.PackedTable
