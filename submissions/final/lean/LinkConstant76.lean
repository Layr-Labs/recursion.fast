import LinkPoly76
import PrivateOpening
namespace Trial.Entry.Capture.LinkFold
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
open Packed674.Shared.PrivateGrid
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
noncomputable section
theorem columns_eq (l : Link) (b : B) (d : FE2) :
    columns l b d = (List.range' b.offset b.width).foldl (coordStep l) (d,#[1]) := by
  simp only [columns,Std.Legacy.Range.size,Nat.div_one,Nat.add_sub_cancel,
    Nat.add_sub_cancel_left]
  rfl
theorem factor_eq (l : Link) (j : Nat) :
    (1+l.point.getD j 0)*(weightAt l j).getD 1 = linkFactor l j := by
  unfold weightAt linkFactor
  split_ifs <;> rfl
theorem coord_first (l : Link) (u : FE2 × Array FE2) (j : Nat) :
    (coordStep l u j).1 = u.1 * linkFactor l j := by
  unfold coordStep
  rw [← weightAt]
  exact congrArg (u.1 * ·) (factor_eq l j)
private theorem append_zero (xs ys : Array FE2) (c : FE2) (hx : 0 < xs.size) :
    0 < (xs.map (· * c) ++ ys).size ∧
      (xs.map (· * c) ++ ys)[0]! = xs[0]! * c := by
  have pos : 0 < (xs.map (· * c) ++ ys).size := by simp; omega
  have h : 0 < (xs.map (· * c)).size := by simpa using hx
  refine ⟨pos,?_⟩
  rw [getElem!_pos (xs.map (· * c) ++ ys) 0 pos,Array.getElem_append_left h,Array.getElem_map,getElem!_pos xs 0 hx]
theorem coord_zero (l : Link) (u : FE2 × Array FE2) (j : Nat) (hu : 0 < u.2.size) :
    0 < (coordStep l u j).2.size ∧
      (coordStep l u j).2[0]! = u.2[0]! * linkFactor l j := by
  rw [← factor_eq]
  exact append_zero u.2 _ _ hu
private theorem fold_prefix (l : Link) (d : FE2) (js : List Nat) :
    let v := js.foldl (coordStep l) (d,#[1])
    let c := js.foldl (fun x j => x * linkFactor l j) 1
    v.1 = d*c ∧ 0 < v.2.size ∧ v.2[0]! = c := by
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton js j ih =>
    dsimp only at ih ⊢
    rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons,List.foldl_nil]
    have h := coord_zero l _ j ih.2.1
    rw [coord_first,h.2,ih.1,ih.2.2,mul_assoc]
    exact ⟨rfl,h.1,rfl⟩
theorem columns_first (l : Link) (b : B) (d : FE2) :
    (columns l b d).1 = d * linkConstant l b := by
  rw [columns_eq]
  exact (fold_prefix l d _).1
theorem columns_zero (l : Link) (b : B) (d : FE2) :
    (columns l b d).2[0]! = linkConstant l b := by
  rw [columns_eq]
  exact (fold_prefix l d _).2.2
theorem columns_spec (l : Link) (b : B) (hb : b ∈ blocks.toList)
    (z : Nat → K) (w p : List E2) (len : b.width ≤ p.length) (ok : aligned l b.offset w p)
    (d : FE2) :
    let v := columns l b d
    v.2.size = b.addr.size ∧
    v.1.toE2 = d.toE2 * Algebra.factor (bitsF 0 b.width) w (p.take b.width) ∧
    v.2.toList.map FE2.toE2 =
      Algebra.coefficients (Algebra.coords (Algebra.pointOf z b) w (p.take b.width)) := by
  have h := Algebra.physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at h
  rw [columns_eq]
  exact table_spec l b h.1.1 z w p len ok d
end
end Trial.Entry.Capture.LinkFold
