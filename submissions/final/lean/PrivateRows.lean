import HiddenWire
import SharedGate
import CompactRows
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared
open Lvm (FE2)
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
def redirect (i : Nat) :=
  if 1116163 ≤ i ∧ i < 1116171 then 247837+(i-1116163)
  else if 1116175 ≤ i ∧ i < 1116265 then accStart+(i-1116175)
  else i
def move (es : List EntT) := es.map (fun e => { e with y := redirect e.y })
theorem move_fits {es : List EntT} (h : Fits es) : Fits (move es) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨o,x,y⟩ := h a ha
  refine ⟨o,x,?_⟩
  change redirect a.y < 2^yVars
  unfold redirect accStart
  change a.y < 2097152 at y
  change _ < 2097152
  split_ifs <;> omega
theorem move_table (es : List EntT) (z : Nat → K) (k x : Nat) :
    table (move es) z k x = table es (z ∘ redirect) k x := by
  simp only [table,move,List.map_map,Function.comp_def,cE,embed]
def pairAt (z : Nat → K) (a : Nat) : E2 :=
  embed z a + yUnit.toE2 * embed z (a+1)
def pairEntries (k x a : Nat) : List EntT := [⟨k,x,a,1⟩,⟨k,x,a+1,yUnit⟩]
structure ProductRow where
  left : Nat
  right : Nat
  out : Nat
def entries (x : Nat) (r : ProductRow) :=
  pairEntries 0 x r.left ++ pairEntries 1 x r.right ++ pairEntries 2 x r.out
def satisfied (z : Nat → K) (r : ProductRow) :=
  pairAt z r.out = pairAt z r.left * pairAt z r.right
theorem product_ok (x : Nat) (r : ProductRow) (z : Nat → K) :
    rawDelta (table (entries x r) z) x = 0 ↔ satisfied z r := by
  simp [rawDelta,table,entries,pairEntries,inOE,cE,pairAt,satisfied]
  constructor
  · intro h
    exact ((cancelTail _ _ _ h).trans (zero_add _)).symm
  · intro h
    rw [h,CharTwo.add_self_eq_zero]
theorem off_row (x : Nat) (r : ProductRow) (z : Nat → K) (k i : Nat) (ne : x ≠ i) :
    table (entries x r) z k i = 0 := by
  simp [entries,table,pairEntries,ne]
def rows : Nat → List ProductRow → List EntT
  | _, [] => []
  | x, r::rs => entries x r ++ rows (x+1) rs
theorem rows_before (x : Nat) (rs : List ProductRow) (z : Nat → K) (k i : Nat) (lt : i < x) :
    table (rows x rs) z k i = 0 := by
  induction rs generalizing x with
  | nil => simp [rows,table]
  | cons r rs ih =>
    rw [rows,table_append,off_row _ _ _ _ _ (by omega),ih (x+1) (by omega),zero_add]
theorem rows_at (x : Nat) (rs : List ProductRow) (z : Nat → K) (k j : Nat) (h : j < rs.length) :
    table (rows x rs) z k (x+j) = table (entries (x+j) rs[j]) z k (x+j) := by
  induction rs generalizing x j with
  | nil => simp at h
  | cons r rs ih =>
    rw [rows,table_append]
    cases j with
    | zero => rw [rows_before _ _ _ _ _ (by omega),add_zero,List.getElem_cons_zero,Nat.add_zero]
    | succ j =>
      rw [off_row _ _ _ _ _ (by omega),zero_add,show x+j.succ = x+1+j by omega,
        ih (x+1) j (by simpa using h),List.getElem_cons_succ]
def augment (base : List EntT) (rs : List ProductRow) := move base ++ rows 524288 rs
theorem moved_below (base : List EntT) (rs : List ProductRow) (z : Nat → K) (k i : Nat)
    (hi : i < 524288) :
    table (augment base rs) z k i = table base (z ∘ redirect) k i := by
  rw [augment,table_append,move_table,rows_before _ _ _ _ _ hi,add_zero]
theorem moved_above (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (k i : Nat) (hi : 524288 ≤ i) :
    table (move base) z k i = 0 := by
  rw [move_table,table]
  induction base with
  | nil => simp
  | cons e es ih =>
    have ne : e.x ≠ i := (lt_of_lt_of_le (low e List.mem_cons_self) hi).ne
    simp only [List.map_cons,List.sum_cons,ne,and_false,ite_false,zero_add]
    exact ih fun t ht => low t (List.mem_cons_of_mem _ ht)
theorem product_rows (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (rs : List ProductRow) (len : rs.length ≤ 524288) (z : Nat → K)
    (ok : ZeroOnF (rawDelta (table (augment base rs) z)) [] xVars) :
    ∀ r ∈ rs, satisfied z r := by
  rw [zeroOnF_nil] at ok
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have p := ok (524288+i) (by change _ < 1048576; omega)
  apply (product_ok (524288+i) _ z).mp
  have equal (k : Nat) : table (augment base rs) z k (524288+i) =
      table (entries (524288+i) rs[i]) z k (524288+i) := by
    rw [augment,table_append,moved_above base low _ _ _ (by omega),zero_add,rows_at _ _ _ _ i hi]
  simpa only [rawDelta,equal] using p
theorem original_rows (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (rs : List ProductRow) (z : Nat → K)
    (ok : ZeroOnF (rawDelta (table (augment base rs) z)) [] xVars) :
    ZeroOnF (rawDelta (table base (z ∘ redirect))) [] xVars := by
  rw [zeroOnF_nil] at ok ⊢
  intro i hi
  by_cases lt : i < 524288
  · simpa only [rawDelta,moved_below base rs z _ i lt] using ok i hi
  · have zero (k : Nat) : table base (z ∘ redirect) k i = 0 := by
      rw [← move_table,moved_above base low z k i (by omega)]
    simp [rawDelta,zero]
end
end Packed674.Columns14.Internal
end
section
namespace Packed674.Compact
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm6 Lvm6.V LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {M : Type} [AddCommMonoid M]
theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
theorem any_row_sum (Q : Program) (lay : Lay) (f : EntT → M) :
    ((Ty.entsE Q lay).map f).sum = (((rowIs Q lay).flatMap (rowE Q lay)).map f).sum := by
  rw [Ty.entsE,entsT,List.filter_flatMap,sum_flat]
  rw [Lvm.Typed.KT.w_ents_rows Q lay (fun e => (((splitEnt e).filter fun e => decide (e.o < 4)).map f).sum)]
  rw [sum_flat,rowIs,sum_flat]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun jf _ => ?_)
  simp only [Function.comp_apply,rowE,List.filter_flatMap,sum_flat]
theorem rows_sum (Q : Program) (lay : Lay) (ok : lay.Ok Q) (f : Entry → M) :
    ((rows Q lay).toList.map f).sum =
      (((Matrix.substitute columns (Ty.entsE Q lay)).map keyE).map f).sum := by
  simp only [rows,Array.toList_flatMap,rowsKG_eq,rowsK_toList Q lay ok,
    List.flatMap_map,Matrix.substitute,List.map_map,sum_flat]
  rw [← sum_flat,← any_row_sum]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨ho,hx,_⟩ := Ty.entsE_fit Q lay ok e he
  have div : Ty.EntT.idxE e / 4194304 = e.y := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))/4194304 = e.y; omega
  have rem : Ty.EntT.idxE e % 4194304 = e.o + 4*e.x := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))%4194304 = _; omega
  simp only [replaceColumn,keyE,div,rem,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply]
  congr 2
  change _ = e.o + 4*(e.x+1048576*j)
  omega
theorem singleton_sum {α : Type} (l : List α) :
    (l.map (fun x => ({x} : Multiset α))).sum = (l : Multiset α) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
theorem rows_perm (Q : Program) (lay : Lay) (ok : lay.Ok Q) :
    (rows Q lay).toList.Perm ((Matrix.substitute columns (Ty.entsE Q lay)).map keyE) := by
  have e := rows_sum Q lay ok (fun x => ({x} : Multiset Entry))
  rw [singleton_sum,singleton_sum] at e
  exact Quotient.exact e
end Packed674.Compact
end
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.V
open Packed674.Compact Packed674.Shared
set_option autoImplicit false
def unpackEntry (e : Entry) : EntT :=
  ⟨e.2 % 4,e.2 / 4 % 1048576,e.2 / 4194304,e.1⟩
theorem unpack_key (e : EntT) (ho : e.o < 4) (hx : e.x < 2^xVars) :
    unpackEntry (keyE e) = e := by
  change e.x < 1048576 at hx
  simp only [unpackEntry,keyE,Ty.EntT.idxE]
  change EntT.mk ((e.o+4*(e.x+1048576*e.y))%4)
    ((e.o+4*(e.x+1048576*e.y))/4%1048576) ((e.o+4*(e.x+1048576*e.y))/4194304) e.c = e
  cases e
  congr <;> simp only at * <;> omega
def rowGuard (a : Array Entry) := a.all (fun e => decide (e.2 / 4 % 1048576 < 524288))
def affected (e : EntT) := decide (redirect e.y ≠ e.y)
def corrections (a : Array Entry) : List EntT :=
  ((a.filter (fun e => affected (unpackEntry e))).map unpackEntry).toList
variable (Q : Program) (ly : Lay) (ok : ly.Ok Q)
include ok
theorem unpack_all :
    ((Compact.rows Q ly).toList.map unpackEntry).Perm (Matrix.substitute columns (entsE Q ly)) := by
  have p := (rows_perm Q ly ok).map unpackEntry
  rw [List.map_map] at p
  refine p.trans (List.Perm.of_eq ?_)
  conv_rhs => rw [← List.map_id (l := Matrix.substitute columns (entsE Q ly))]
  apply List.map_congr_left
  intro e he
  have h := Matrix.substitute_fit columns columns_fit Q ly ok e he
  exact unpack_key e h.1 h.2.1
theorem low_checked (h : rowGuard (Compact.rows Q ly) = true) :
    ∀ e ∈ Matrix.substitute columns (entsE Q ly), e.x < 524288 := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((unpack_all Q ly ok).mem_iff.mpr he)
  simp only [rowGuard,Array.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i (by simpa using hi)
theorem corrections_perm :
    (corrections (Compact.rows Q ly)).Perm ((Matrix.substitute columns (entsE Q ly)).filter affected) := by
  have p := (unpack_all Q ly ok).filter affected
  simpa only [corrections,Array.toList_map,Array.toList_filter,List.filter_map,Function.comp_def] using p
end Packed674.Columns14.Internal
end
