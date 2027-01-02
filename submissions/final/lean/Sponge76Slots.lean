import Child76Suffix
import DynamicMatrix76Symbolic
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open DynamicMatrix.Child
namespace PublicSlot
abbrev Key := Bool × Nat × Nat
def dest (x : Key) := pbC + (if x.1 then 400 else 200) + 2*x.2.1 + x.2.2
def start (q : Bool) := if q then address 47 else address 21
def degree (q : Bool) := if q then 9 else 15
def count (q : Bool) := if q then 518 else 7
def queries (q : Bool) := if q then 20 else 31
def keys (q : Bool) (n : Nat) : List Key :=
  (List.range n).flatMap fun i => (List.range 2).map fun l => (q,i,l)
def allKeys := keys false 31 ++ keys true 20
def data (pa pb : Array Nat) (x : Key) : Nat × Array FK :=
  (start x.1 + x.2.2,
    (coefficients (if x.1 then pb else pa)[x.2.1]! (degree x.1) (count x.1)).toArray)
def put (ly : Lay) (pa pb : Array Nat) (t : Slots) (x : Key) :=
  t.insert (ly.wordK (dest x)) (data pa pb x)
theorem slots_eq (ly : Lay) (pa pb : Array Nat) :
    slots ly pa pb = (keys false pa.size ++ keys true pb.size).foldl (put ly pa pb) {} := by
  simp only [slots,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.div_one,
    Nat.add_sub_cancel,Nat.sub_zero,keys,List.foldl_append,
    List.foldl_flatMap,List.foldl_map,List.range_eq_range']
  rfl
theorem mem_keys (q : Bool) (i l : Nat) (hi : i < queries q) (hl : l < 2) :
    (q,i,l) ∈ allKeys := by
  have h : (q,i,l) ∈ keys q (queries q) :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩⟩
  apply List.mem_append.mpr
  cases q
  · exact Or.inl h
  · exact Or.inr h
end PublicSlot
open PublicSlot
structure SlotsOk (ly : Lay) : Prop where
  free : ∀ x ∈ allKeys, ly.cst? (dest x) = none
  unique : ∀ x ∈ allKeys, ∀ y ∈ allKeys, ly.wordK (dest x) = ly.wordK (dest y) → x = y
  source : ∀ q : Bool, ∀ j < 2 * PublicSlot.count q, ly.cst? (start q+j) = none
  separate : ∀ q : Bool, ∀ j < 2 * PublicSlot.count q, ∀ x ∈ allKeys,
    ly.wordK (dest x) ≠ ly.wordK (start q+j)
namespace PublicSlot
private theorem update (ly : Lay) (pa pb : Array Nat) (xs : List Key) (t : Slots)
    (k : Nat) (v : Option (Nat × Array FK))
    (h : ∀ x ∈ xs, ly.wordK (dest x) = k → some (data pa pb x) = v)
    (init : t[k]? = v ∨ ∃ x ∈ xs, ly.wordK (dest x) = k) :
    (xs.foldl (put ly pa pb) t)[k]? = v := by
  induction xs generalizing t with
  | nil => simpa using init
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
    by_cases hx : ly.wordK (dest x) = k
    · left
      rw [put,Std.HashMap.getElem?_insert,ite_eq_left (beq_iff_eq.mpr hx)]
      exact h x List.mem_cons_self hx
    · rw [put,Std.HashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp hx)]
      simpa only [List.exists_mem_cons_iff,hx,false_or] using init
variable {ly : Lay} (ok : SlotsOk ly) {pa pb : Array Nat} (ha : pa.size = 31) (hb : pb.size = 20)
include ok ha hb
theorem target_slot (x : Key) (hx : x ∈ allKeys) :
    (slots ly pa pb)[ly.wordK (dest x)]? = some (data pa pb x) := by
  rw [slots_eq,ha,hb]
  refine update _ _ _ allKeys _ _ _ (fun y hy he => ?_) (Or.inr ⟨x,hx,rfl⟩)
  rw [ok.unique y hy x hx he]
theorem source_slot (q : Bool) (j : Nat) (hj : j < 2 * count q) :
    (slots ly pa pb)[ly.wordK (start q+j)]? = none := by
  rw [slots_eq,ha,hb]
  refine update _ _ _ allKeys _ _ _ (fun x hx he => ?_) (Or.inl (by simp))
  exact False.elim (ok.separate q j hj x hx he)
end PublicSlot
def slotCheck (ly : Lay) : Bool :=
  (allKeys.all fun x => (ly.cst? (dest x)).isNone &&
    allKeys.all fun y => decide (ly.wordK (dest x) = ly.wordK (dest y) → x = y)) &&
  [false,true].all fun q => (List.range (2 * PublicSlot.count q)).all fun j =>
    (ly.cst? (start q+j)).isNone && allKeys.all fun x =>
      decide (ly.wordK (dest x) ≠ ly.wordK (start q+j))
theorem slotCheck_ok (ly : Lay) (h : slotCheck ly = true) : SlotsOk ly := by
  simp only [slotCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none] at h
  have both (q : Bool) : q ∈ [false,true] := by cases q <;> simp
  exact ⟨fun x hx => (h.1 x hx).1,fun x hx => (h.1 x hx).2,
    fun q j hj => (h.2 q (both q) j hj).1,fun q j hj => (h.2 q (both q) j hj).2⟩
end Trial.Entry.Child76.Refine
