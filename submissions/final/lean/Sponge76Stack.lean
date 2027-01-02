import Sponge76Endpoints
open private Packed674.Unified.Terminal.Grid.row_eq Packed674.Unified.Terminal.Grid.makeRow
  from SparseBank
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
def value (ts : List Bridge.Term) :=
  (ts.map fun t => t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum
def word (n : Nat) (a b : FE2) :=
  a.toE2 * ofK2 (Bridge.unpack z (2*n)) + b.toE2 * ofK2 (Bridge.unpack z (2*n+1))
theorem value_append (xs ys : List Bridge.Term) :
    value z (xs ++ ys) = value z xs + value z ys := by
  rw [value,List.map_append,List.sum_append]
  rfl
theorem value_many (n : Nat) (f : Nat → List Bridge.Term) :
    value z (many n f) = ∑ i ∈ range n, value z (f i) := by
  induction n with
  | zero => simp [value,many]
  | succ n ih =>
    rw [many,List.range_succ,List.flatMap_append,value_append,sum_range_succ,← ih]
    simp [many]
theorem value_times (s : FE2) (ts : List Bridge.Term) :
    value z (times s ts) = s.toE2 * value z ts := by
  induction ts with
  | nil => simp [value,times]
  | cons x xs ih =>
    simp only [times,value,List.map_cons,List.sum_cons,FE2.fe2_mul_eq] at ih ⊢
    rw [ih,mul_add,mul_assoc]
theorem value_emit (n : Nat) (a b : FE2) : value z (emit n a b) = word z n a b := by
  simp [value,emit,word]
def laneWord (r : Row) (m l n : Nat) :=
  word z n (r.col.seg.getD m 0 * r.col.left.getD l 0)
    (r.col.seg.getD m 0 * r.col.right.getD l 0)
theorem laneWord_eq (r : Row) (m l n : Nat) :
    laneWord z r m l n = (r.col.seg.getD m 0).toE2 *
      word z n (r.col.left.getD l 0) (r.col.right.getD l 0) := by
  simp only [laneWord,word,FE2.fe2_mul_eq,mul_add,mul_assoc]
theorem laneWord_dec (r : Result) (top : Bool) (k : Fin 32)
    (m l n : Nat) (hm : m < 6) (hl : l < 25) :
    let c := (choose r top).dec
    let pt := (c.point.map (invFrobE2 k.val)).drop 12
    let w := c.weights.map (invFrobE2 k.val)
    laneWord z (side ((endpoints r).read k.val) top) m l n =
      eqAtF pt m * (SPB.encK w l 0 * ofK2 (Bridge.unpack z (2*n)) +
        SPB.encK w l 1 * ofK2 (Bridge.unpack z (2*n+1))) := by
  have a := columns_dec r top k m l 0 hm hl (by decide)
  have b := columns_dec r top k m l 1 hm hl (by decide)
  simp only [Nat.one_ne_zero,↓reduceIte] at a b
  simp only [laneWord,word,a,b,mul_add,mul_assoc]
def laneValue (r : Row) (top : Bool) (l : Nat) :=
  let start := if top then 0 else 1
  let states := ∑ m ∈ range (6-start), ∑ i ∈ range 3712,
    (src r i).toE2 * laneWord z r (m+start) l (2560*(25*m+l)+min i 2559)
  let bottom := laneWord z r 0 l
  let carry :=
    (∑ i ∈ range 2037, (src r (1+i)).toE2 * bottom (2560*(125+l)+i)) +
    (∑ i ∈ range 31, (src r (2438+i)).toE2 * bottom (2560*(125+l)+2437+i))
  let input :=
    (∑ i ∈ range (if l < 14 then 2038 else 2037), (src r i).toE2 * bottom (950272+17*i+l)) +
    (∑ i ∈ range 449, (src r (2038+i)).toE2 * bottom (1015868+512*l+i))
  states + if top then 0 else carry + if l < 17 then input else 0
theorem value_layer (r : Row) (top : Bool) :
    value z (layerTerms r top) = ∑ l ∈ range 25, laneValue z r top l := by
  rw [layerTerms]
  dsimp only
  rw [value_many]
  refine sum_congr rfl fun l _ => ?_
  have empty : value z [] = 0 := rfl
  cases top <;> by_cases hl : l < 17 <;>
    simp only [laneValue,stateTerms,prevTerms,msgTerms,xTerms,hl,Bool.false_eq_true,
      ↓reduceIte,value_append,value_many,value_times,value_emit,empty,laneWord_eq,mul_add,
      mul_sum,add_zero,mul_left_comm]
def parentValue (e : EndpointPair) :=
  (e.bottom.col.seg.getD 0 0).toE2 * (src e.bottom 2487).toE2 *
    ∑ j ∈ range 8,
      let a := e.parentWeights.getD j (0,0)
      word z (2560*(125+j%4)+(2485+j/4)) a.1 a.2
theorem parent_factor (r : Result) (k : Fin 32) (len : r.core.sp.1.point.length = 15) :
    let e := (endpoints r).read k.val
    e.bottom.col.seg.getD 0 0 * src e.bottom 2487 =
      eqAtFB (r.core.sp.1.point.map (invFrobFE2 k.val)) 2487 := by
  have hr : src ((endpoints r).read k.val).bottom 2487 =
      eqAtFB (coeffRow r.core.sp.1 k) 2487 := point_eq r false k len _
  have hs : ((endpoints r).read k.val).bottom.col.seg.getD 0 0 =
      eqAtFB ((r.core.sp.1.point.drop 12).map (invFrobFE2 k.val)) 0 := by
    simp only [endpoints,endpointsWith,Array.getElem_ofFn,Nat.mod_eq_of_lt k.isLt,row,
      fastRows_eq,lookupBank,materializeBank,Packed674.Unified.Terminal.Grid.row_eq,
      Packed674.Unified.Terminal.Grid.makeRow]
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (by decide),Option.getD_some]
  let w := r.core.sp.1.point.map (invFrobFE2 k.val)
  have hw : (w.take 12).length = 12 := by simp [w,len]
  have split := eqAtF_append (w.take 12) (w.drop 12) 2487
  rw [List.take_append_drop,hw,show 2487/2^12=(0:Nat) by decide] at split
  dsimp only
  rw [hr,hs,mul_comm,coeffRow,List.map_drop,eqAtFB_eq,eqAtFB_eq,eqAtFB_eq]
  exact split.symm
theorem parentWord_dec (r : Result) (k : Fin 32) (j n : Nat) (hj : j < 8) :
    let a := ((endpoints r).read k.val).parentWeights.getD j (0,0)
    word z n a.1 a.2 =
      ∑ b ∈ range 2, Packed674.Shared.PrivateGrid.limbCoeff r.core.sp.1.dec j b k *
        ofK2 (Bridge.unpack z (2*n+b)) := by
  have a := parent_dec r k j 0 hj (by decide)
  have b := parent_dec r k j 1 hj (by decide)
  simp only [Nat.one_ne_zero,↓reduceIte] at a b
  simp only [word,a,b,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
def partValue (e : EndpointPair) :=
  e.scale.toE2 *
    ((∑ l ∈ range 25, laneValue z e.bottom false l) + parentValue z e +
      e.mu.toE2 * (∑ l ∈ range 25, laneValue z e.top true l))
theorem value_part (e : EndpointPair) :
    value z (partTerms e) = partValue z e := by
  simp only [partTerms,partValue,parentValue,parentTerms76,value_append,value_times,
    value_layer,value_many,value_emit,FE2.fe2_mul_eq]
theorem stack_sponge (r : Result) :
    stackValue z (Bridge.placed (spongeTerms r)) =
      ∑ k ∈ range 32, partValue z ((endpoints r).read k) := by
  rw [Bridge.stack_eq]
  change value z (spongeTerms r) = _
  rw [spongeTerms,value_many]
  exact sum_congr rfl fun _ _ => value_part z _
end
end Trial.Entry.Capture.Sponge
