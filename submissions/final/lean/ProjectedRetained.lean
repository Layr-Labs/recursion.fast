import ProjectedGeometry
import Mathlib.Tactic.FinCases
/- The retained-set estimate adapts OrdinaryKSSave from profile 111680622.
   Its earlier bound of 201/200 on a row sum is too large at 2^22.
   The nine transition estimates give 1 + 1/256 + 9/20000 ≤ 1607/1600. -/
section SourceRankCycle
namespace Lvm6.ProjectedCode.Width25.Short
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 7000
def marks:Support:=univ.filter (fun i => i.val≤7)
theorem marks_card:marks.card=8:=by decide +kernel
def state (i:Fin 9):State :=
  ⟨(if i.val=0 then ∅ else marks,⟨i.val-1,by omega⟩),by
    simp only
    split <;> simp only [card_empty,marks_card] <;> omega⟩
def tilt:ℝ≥0:=283 / 625
def fade:ℝ≥0:=1 / 20000
def scale:ℝ≥0:=1607 / 1600
theorem rank_eq (i:Fin 9):rank (state i)=if i.val=0 then 0 else 7:=by
  unfold rank labels state
  split <;> simp [marks_card]
theorem loss_eq (i:Fin 9):loss (state i)=i.val - 1:=rfl
def mass (i:Fin 9):=tilt ^ rank (state i) * degree (rank (state i)) (loss (state i))
def kernel (i j:Fin 9):=mass j * fade ^ Geometry.jump (state i) (state j)
def slot (i:Fin 9):Fin 9:=if i.val=1 then 0 else i
theorem mass_le (i:Fin 9):mass i≤1:=by
  rw [mass,rank_eq,loss_eq]
  fin_cases i <;> (rw [← NNReal.coe_le_coe]; norm_num [tilt,degree])
theorem row_step (i j:Fin 9) :
    kernel i j≤(if j=slot i then 1 else 0) + (if j=1 then 1/256 else 0) + fade:=by
  by_cases h:loss (state i)=loss (state j)
  · have hj:j=slot i∨j=1:=by
      rw [loss_eq,loss_eq] at h
      unfold slot
      split <;> omega
    rw [kernel,Geometry.jump,h,Nat.sub_self,Nat.zero_add,pow_zero,mul_one]
    rcases hj with e|e
    · rw [ite_eq_left e]
      exact (mass_le j).trans (le_self_add.trans le_self_add)
    · rw [e,ite_eq_left rfl]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      rw [← NNReal.coe_le_coe]; norm_num [mass,rank_eq,loss_eq,tilt,degree]
  · have hg:1≤Geometry.jump (state i) (state j):=by unfold Geometry.jump;omega
    have hh:=pow_le_pow_of_le_one (show 0≤fade from zero_le)
      (show fade≤1 by rw [← NNReal.coe_le_coe]; norm_num [fade]) hg
    rw [pow_one] at hh
    exact (mul_le_mul' (mass_le j) hh).trans (by rw [one_mul];exact le_add_self)
theorem rows (i:Fin 9) : ∑ j,kernel i j * 1≤scale * 1:=by
  simp only [mul_one]
  apply (sum_le_sum (s:=univ) (fun j _ => row_step i j)).trans
  rw [sum_add_distrib,sum_add_distrib]
  simp; rw [← NNReal.coe_le_coe]; norm_num [fade,scale]
theorem rotate (l:Row→Fin 9) :
    cycle (Geometry.weight tilt fade) (state ∘ l)=cycle kernel l:=by
  have hh:=Equiv.prod_comp (Equiv.addRight (1:Row)) (fun j => mass (l j))
  simp only [cycle,kernel,prod_mul_distrib]
  change (∏ i,mass (l (i+1))) = ∏ i,mass (l i) at hh
  rw [hh]
  simp only [mass,prod_mul_distrib,Geometry.weight,Function.comp_apply]
theorem cycles : ∑ l:Row→Fin 9,cycle kernel l≤9 * scale ^ 4194304:=by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    cycle_bound kernel (fun _ => 1) scale (fun _ => one_pos) rows 4194303
end
end Lvm6.ProjectedCode.Width25.Short
end SourceRankCycle
section SourceRankBudget
namespace Lvm6.ProjectedCode.Width25.Short
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 630000
set_option maxRecDepth 5500
theorem scale_big:1≤scale:=by
  rw [← NNReal.coe_le_coe]
  norm_num [scale]
theorem scale_small:scale ^ 158≤2:=by
  rw [← NNReal.coe_le_coe]
  norm_num [scale]
theorem rate:2^216≤(2^32 * tilt)^7 * scale:=by
  rw [← NNReal.coe_le_coe]
  norm_num [scale,tilt]
theorem budget :
    (2:ℝ≥0)^(32*(7*65536)) * (9*scale^4194304) * 2^180 ≤
      (2^32*tilt)^(7*68090):=by
  have ht:scale ^ (4194304+68090)≤2^27000:=by
    have h:=pow_le_pow_right₀ scale_big (show 4194304+68090≤158*27000 by decide)
    rw [pow_mul] at h
    exact h.trans (pow_le_pow_left' scale_small _)
  have hx:=pow_le_pow_left' rate 68090
  rw [← pow_mul,mul_pow,← pow_mul] at hx
  apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le scale_big) 68090)).mp
  refine le_trans ?_ hx
  rw [mul_right_comm _ ((2:ℝ≥0)^180) _,mul_assoc _ (9 * _) _,mul_assoc (9:ℝ≥0),← pow_add]
  refine (mul_le_mul_left (mul_le_mul_right (mul_le_mul'
    (show (9:ℝ≥0)≤2^4 by norm_num) ht) _) _).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)
end
end Lvm6.ProjectedCode.Width25.Short
end SourceRankBudget
section SourceRankCover
namespace Lvm6.ProjectedCode.Width25.Short
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 6800
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:Domain H)
def bad:Finset (Table H) :=
  univ.filter fun u => ∃ S:Fin 68090 ↪ Row,∃ d:Fin 7→Scalar H,
    LinearIndependent H d ∧ ∀ i j,Outer.rows P u (S j) (d i)=0
def chart (l:Row→Fin 9):=Geometry.pattern P (Geometry.standard H 7) (state ∘ l)
def eligible (l:Row→Fin 9):=7*68090 ≤ ∑ j,rank (state (l j))
theorem as_state (s:State) (hs:labels s = ∅ ∨ labels s=marks) :
    ∃ i,state i=s:=by
  rcases s with ⟨⟨S,i⟩,h⟩
  change S = ∅ ∨ S=marks at hs
  change S.card≠1∧i.val≤S.card - 1 at h
  rcases hs with he|he
  · subst S
    rw [card_empty] at h
    have:i=0:=by omega
    subst i
    exact ⟨0,rfl⟩
  · subst S
    rw [marks_card] at h
    refine ⟨⟨i.val+1,by omega⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simp [state]
    · apply Fin.ext; simp [state]
omit [Fintype H] [DecidableEq H] in
theorem valid (l:Row→Fin 9):Geometry.valid (Geometry.standard H 7) (state ∘ l):=by
  refine ⟨Geometry.standard_independent,?_⟩
  intro j i hi
  simp only [Function.comp_apply,labels,state] at hi
  split at hi
  · exact False.elim ((notMem_empty i) hi)
  exact (mem_filter.mp hi).2
omit [Fintype H] [DecidableEq H] in
theorem zero_at (d:Fin 7→Scalar H) (u:Table H) (j:Row)
    (hz : ∀ i,Outer.rows P u j (d i)=0) (a:Fin 25) (ha:a∈marks) :
    Outer.rows P u j (translate (Geometry.changeBasis (Geometry.standard H 7 j) d) a)=0:=by
  have hx:a.val≤7:=(mem_filter.mp ha).2
  cases a using Fin.cases with
  | zero => simp [translate]
  | succ i =>
    have hi:i.val < 7:=by rw [Fin.val_succ] at hx;omega
    simp [translate,Geometry.changeBasis,Geometry.standard,hi,ite_smul,hz]
attribute [local irreducible] Fintype.elems Finset.univ Geometry.pattern
private theorem cover_at {u:Table H} (T:Finset Row) (ht:T.card=68090)
    (d:Fin 7→Scalar H) (hd:LinearIndependent H d)
    (hzero:∀ j∈T,∀ i,Outer.rows P u j (d i)=0) :
    u∈(univ.filter eligible).biUnion (chart P):=by
  let I:Row→Support:=fun j => if j∈T then marks else ∅
  have hi (j:Row):(I j).card≠1:=by
    unfold I
    split <;> simp [marks_card]
  have hit (j:Row) (a:Fin 25) (ha:a∈I j) :
      Outer.rows P u j (translate (Geometry.changeBasis (Geometry.standard H 7 j) d) a)=0:=by
    simp only [I] at ha
    split at ha
    · rename_i hj
      exact zero_at P d u _ (hzero j hj) a ha
    · exact False.elim ((notMem_empty a) ha)
  obtain ⟨f,hf,hmem⟩:=Geometry.cover_pattern P (Geometry.standard H 7) d u I hd hi
    (fun j a ha b hb => (hit j a ha).trans (hit j b hb).symm)
  have hs (j:Row):labels (f j) = ∅ ∨ labels (f j)=marks:=by
    rw [hf]; unfold I; split <;> simp
  choose l hl using fun j => as_state _ (hs j)
  rw [mem_biUnion]
  refine ⟨l,?_,?_⟩
  · rw [mem_filter_univ]
    unfold eligible
    simp only [hl,rank,hf,I]
    simp only [apply_ite Finset.card,marks_card,card_empty]
    have h : ∀ x,((if x∈T then 8 else 0) - 1:Nat)=if x∈T then 7 else 0:=by
      intro x;split <;> rfl
    simp only [h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,ht,smul_eq_mul]
    decide
  · unfold chart
    rwa [show state ∘ l=f from funext hl]
private theorem row_count {n:Nat} (S:Fin n ↪ Row):(univ.map S).card=n:=by simp
theorem cover:bad P ⊆ (univ.filter eligible).biUnion (chart P):=by
  intro u hu
  rw [bad,mem_filter_univ] at hu
  obtain ⟨S,d,hd,hzero⟩:=hu
  refine cover_at P (univ.map S) (row_count S) d hd ?_
  intro j hj i
  obtain ⟨b,_,rfl⟩:=mem_map.mp hj
  exact hzero i b
end
end Lvm6.ProjectedCode.Width25.Short
end SourceRankCover
section SourceRankBound
namespace Lvm6.ProjectedCode.Width25.Short
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
attribute [local irreducible] Fintype.elems Finset.univ chart tilt scale bad
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:Domain H)
theorem add_bounds {A B:Type} [Fintype A] [DecidableEq B] (s:Finset A)
    (F:A→Finset B) (c:A→ℝ≥0) (y D Z:ℝ≥0)
    (h : ∀ i∈s,((F i).card:ℝ≥0) * y≤D * c i)
    (hz:(∑ i,c i)≤Z):((s.biUnion F).card:ℝ≥0) * y≤D * Z:=by
  refine (mul_le_mul_left (High.union_card s F) y).trans ?_
  rw [sum_mul]
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact mul_le_mul_right ((sum_le_sum_of_subset (subset_univ s)).trans hz) _
theorem add_filtered {A B:Type} [Fintype A] [DecidableEq B]
    (q:A→Prop) [DecidablePred q] (F:A→Finset B) (c:A→ℝ≥0) (y D Z:ℝ≥0)
    (h : ∀ i,q i→((F i).card:ℝ≥0) * y≤D * c i)
    (hz:(∑ i,c i)≤Z):(((univ.filter q).biUnion F).card:ℝ≥0) * y≤D * Z :=
  add_bounds _ F c y D Z (fun i hi => h i (mem_filter.mp hi).2) hz
theorem constants:(7 / 2^32:ℝ≥0)≤fade^2∧1≤(2:ℝ≥0)^32 * tilt:=by
  constructor <;> rw [← NNReal.coe_le_coe] <;> norm_num [tilt,fade]
theorem weighted (hq:Fintype.card H=2^32) (h:Geometry.estimate P) :
    ((bad P).card:ℝ≥0) * (2^32*tilt)^(7*68090) ≤
      Fintype.card (Table H) * 2^(32*(7*65536)) * (9*scale^4194304):=by
  refine (mul_le_mul_left (Nat.cast_le.mpr (card_le_card (cover P))) _).trans ?_
  refine add_filtered eligible (chart P) (High.cycle kernel) _ _ _ ?_ cycles
  intro l hl
  rw [← rotate]
  unfold chart
  have hr:((7:Nat) / (2:ℝ≥0)^32)≤fade^2:=by simpa only [Nat.cast_ofNat] using constants.1
  exact Geometry.weighted_pattern P hq h (k:=7) (by decide) (by decide) _ _
    (valid l) tilt fade hr constants.2 hl
theorem cancel {a b y z x:ℝ≥0} {n:Nat} (hp:0 < x)
    (hu:a * x^n≤b*y) (hl:y*z≤x^n):a*z≤b:=by
  apply (mul_le_mul_iff_left₀ (pow_pos hp n)).mp
  rw [mul_right_comm]
  exact (mul_le_mul_left hu _).trans (by rw [mul_assoc]; exact mul_le_mul_right hl _)
theorem rare (hq:Fintype.card H=2^32) (h:Geometry.estimate P) :
    (bad P).card * 2^180≤Fintype.card (Table H):=by
  have hpos:(0:ℝ≥0) < 2^32*tilt:=zero_lt_one.trans_le constants.2
  have h₁:=weighted P hq h
  rw [mul_assoc] at h₁
  have h₂:=budget
  rw [mul_assoc] at h₂
  rw [← mul_assoc] at h₂
  have hc:=cancel hpos h₁ h₂
  exact_mod_cast hc
end
end Lvm6.ProjectedCode.Width25.Short
end SourceRankBound
