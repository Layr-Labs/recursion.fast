import HiddenWire
import BlockRead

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
