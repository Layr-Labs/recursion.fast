import DynamicMatrix76Words
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Inner4Ary
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
inductive Coeff where
  | digest : Fin 11 → Fin 4 → Coeff
  | first : Fin 31 → Coeff
  | column : Fin 31 → Fin 15 → Coeff
  | high : Fin 31 → Fin 7 → Coeff
  | second : Fin 20 → Coeff
  | final : Fin 20 → Fin 518 → Coeff
def Coeff.index : Coeff → Nat
  | .digest i j => i.val * 4 + j.val
  | .first i => 44 + i.val * 23
  | .column i j => 44 + i.val * 23 + (j.val+1)
  | .high i j => 44 + i.val * 23 + (j.val+16)
  | .second i => 757 + i.val * 519
  | .final i j => 757 + i.val * 519 + (j.val+1)
def Coeff.read (a b : Array Nat) : Coeff → FK
  | .digest i j => kOf ((a++b)[i.val]! >>> (64*j.val))
  | .first i => kOf (positions Auth.first a)[i.val]!
  | .column i j => 1 + (nwF (kOf (positions Auth.first a)[i.val]!)).getD j.val 0
  | .high i j => (coefficients (positions Auth.first a)[i.val]! 15 7).getD j.val 0
  | .second i => kOf (positions Auth.second b)[i.val]!
  | .final i j => (coefficients (positions Auth.second b)[i.val]! 9 518).getD j.val 0
private theorem readBlock {α : Type} {v : Array α} {i n : Nat} {xs : List α}
    (h : (v.toList.drop i).take n = xs) (j : Nat) (hj : j < n) (d : α) :
    v.getD (i+j) d = xs.getD j d := by
  rw [← h]
  simp [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,hj]
theorem Coeff.bound (c : Coeff) : c.index < 11137 := by
  cases c <;> simp only [index] <;> omega
theorem Coeff.correct (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) (c : Coeff) :
    (values a b).coeff.getD c.index 0 = c.read a b := by
  cases c with
  | digest i j =>
    have fit : i.val < (a++b).size := by simp [ha,hb]
    rw [index,read,readBlock (digest_at a b i.val fit) _ j.isLt,getElem!_pos (a++b) i.val fit]
    simp [List.getD_eq_getElem?_getD,j.isLt]
  | first i =>
    rw [index,read,← Nat.add_zero (44+i.val*23),readBlock (first_at a b ha hb _ i.isLt) _ (by decide)]
    rfl
  | column i j =>
    rw [index,read,readBlock (first_at a b ha hb _ i.isLt) _ (by omega)]
    simp [firstCoeffs,List.getD_eq_getElem?_getD,List.getElem?_append_left,j.isLt]
  | high i j =>
    rw [index,read,readBlock (first_at a b ha hb _ i.isLt) _ (by omega)]
    simp [firstCoeffs,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  | second i =>
    rw [index,read,← Nat.add_zero (757+i.val*519),readBlock (second_at a b ha hb _ i.isLt) _ (by decide)]
    rfl
  | final i j =>
    rw [index,read,readBlock (second_at a b ha hb _ i.isLt) _ (by omega)]
    rfl
inductive Offset where
  | first : Fin 31 → Fin 9 → Fin 4 → Offset
  | second : Fin 20 → Fin 8 → Fin 4 → Offset
def Offset.index : Offset → Nat
  | .first i j l => i.val * 36 + (j.val * 4 + l.val)
  | .second i j l => 1116 + i.val * 32 + (j.val * 4 + l.val)
def Offset.read (a b : Array Nat) : Offset → Nat
  | .first i j _ =>
    let x := (positions Auth.first a)[i.val]!
    if j.val < 8 then 4*((x >>> (2*j.val))%4) else capChunkOffset4 (x >>> 16)
  | .second i j _ =>
    let x := (positions Auth.second b)[i.val]!
    if j.val < 7 then 4*((x >>> (2*j.val))%4) else capChunkOffset4 (x >>> 14)
private theorem readDigit (x d j : Nat) (hj : j ≤ d) (l : Fin 4) :
    (routeOffsets d x).getD (j*4+l.val) 0 =
      if j < d then 4*((x >>> (2*j))%4) else capChunkOffset4 (x >>> (2*d)) := by
  have e := congrArg (fun xs => xs.getD l.val 0) (path_digit x d j hj)
  fin_cases l <;> simpa [List.getD_eq_getElem?_getD] using e
theorem Offset.bound (o : Offset) : o.index < 1756 := by
  cases o <;> simp only [index] <;> omega
theorem Offset.correct (a b : Array Nat) (o : Offset) :
    (values a b).offsets.getD o.index 0 = o.read a b := by
  cases o with
  | first i j l =>
    rw [index,readBlock (first_routes a b _ i.isLt) _ (by omega),readDigit _ _ _ (by omega)]
    rfl
  | second i j l =>
    rw [index,readBlock (second_routes a b _ i.isLt) _ (by omega),readDigit _ _ _ (by omega)]
    rfl
end Trial.Entry.DynamicMatrix
