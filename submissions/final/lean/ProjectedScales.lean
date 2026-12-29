import ProjectedGeometry
import ProjectedRetained
import ProjectedCurveExpansion
namespace Lvm6.ProjectedCode.Width25
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {P Q:Domain H}
    (c:Row→H) (h : ∀ j,c j≠0) (e : ∀ j x,P j x=c j * Q j x)
include h e in
theorem rescale (d:Differences H) (j:Row) (I:Support)
    (a:H) (v:Taps H) :
    (a / c j) • anchor P d j I +
      randomColumns P d j I (fun i => v i / c (Window.nextRow j i)) =
      a • anchor Q d j I + randomColumns Q d j I v:=by
  funext p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,anchor,randomColumns,LinearMap.pi_apply,
    Outer.tail,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,Window.iterate,e]
  congr 1
  · rw [←mul_assoc,div_mul_cancel₀ _ (h _)]
  · apply sum_congr rfl
    intro i _
    rw [mul_comm _ (Q _ _),mul_assoc,mul_div_cancel₀ _ (h _)]
include h e in
theorem rankUnscale (d:Differences H) (j:Row) (s:State)
    (hr:rankCondition P d j s):rankCondition Q d j s:=by
  intro hs k a v hi
  apply hr hs k (fun i => a i / c j) (fun i t => v i t / c (Window.nextRow j t))
  simp only [rescale c h e]
  exact hi
variable [Fintype H] [DecidableEq H]
include h e in
theorem estimateScale (hg:Geometry.estimate Q):Geometry.estimate P:=by
  intro k hk ht B f hv he
  have hs:Geometry.locus P B f ⊆ Geometry.locus Q B f:=by
    unfold Geometry.locus
    exact monotone_filter_right _ fun d _ hd =>
      ⟨hd.1,fun j => rankUnscale c h e _ j _ (hd.2 j)⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hg hk ht B f hv he)
end
end Lvm6.ProjectedCode.Width25
