import Adaptive
import Swift
import Focus
import Dense
import Middle

/-!
A node-addressed transcript model for the truncation argument. The list is
newest first. Each entry includes the submitted child labels, if internal,
and the answer. Only entries at the same node or its direct parent expose
a target. At depth 0 the digest is untrimmed. As in A3b, the no-hit
condition for the 224-bit top band is handled separately.
-/
namespace Weighted.Tree
noncomputable section
open HashBits Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

structure Address where
  tree : ℕ
  depth : ℕ
  index : ℕ
  deriving DecidableEq

structure Entry where
  address : Address
  left : Word
  right : Word
  body : List UInt8 := []
  answer : Word

def parent (v : Address) : Address := ⟨v.tree,v.depth-1,v.index/2⟩
def childLabel (v : Address) (z : Entry) : Word :=
  if v.index%2 = 0 then z.left else z.right

def expose (v : Address) (b : ℕ) (z : Entry) : Option ℕ :=
  if z.address = v then some (keep b z.answer)
  else if z.address = parent v then some (keep b (childLabel v z)) else none

def targets (v : Address) (b : ℕ) (l : List Entry) : Finset ℕ :=
  (l.filterMap (expose v b)).toFinset

theorem membership {v : Address} (hd : 1 ≤ v.depth) (b : ℕ) (l : List Entry) (t : ℕ) :
    t ∈ targets v b l ↔ ∃ z ∈ l,
      (z.address = v ∧ keep b z.answer = t) ∨
      (z.address = parent v ∧ keep b (childLabel v z) = t) := by
  have hn : v ≠ parent v := fun e => by
    have hh := congrArg Address.depth e
    simp only [parent] at hh
    omega
  simp only [targets,List.mem_toFinset,List.mem_filterMap]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  unfold expose
  by_cases h : z.address = v
  · simp [h,hn]
  · by_cases hp : z.address = parent v <;> simp [h,hp,hn.symm]

def descendants (v : Address) (h : ℕ) : Finset ℕ :=
  (range (2^(h-v.depth))).image fun j => v.index * 2^(h-v.depth) + j

lemma descendants_card (v : Address) (h : ℕ) :
    (descendants v h).card ≤ 2^(h-v.depth) :=
  card_image_le.trans (card_range _).le

abbrev Table := List (List ℕ)
def width (ws : Table) (v : Address) := (ws.getD v.tree []).getD (v.depth-1) 0
def height (ws : Table) (i : ℕ) := (ws.getD i []).length

-- Ill-formed addresses and the top band do not change this account.
def action (ws : Table) (v : Address) (l : List Entry) : Option (Action l.length) :=
  if h : 1 ≤ v.depth ∧ v.depth ≤ height ws v.tree ∧
        v.index < 2^v.depth ∧ 1 ≤ width ws v ∧ width ws v < 224 then
    some ⟨⟨v.tree,⟨width ws v,descendants v (height ws v.tree)⟩,by change width ws v ≤ 256; omega⟩,
      targets v (width ws v) l,target_count _ _⟩
  else none

def charged (ws : Table) : List Entry → List Move
  | [] => []
  | e::l => match action ws e.address l with
    | some a => update a (charged ws l) e.answer
    | none => charged ws l

def risk (ws : Table) (l : List Entry) :=
  potential l.length (logCredit (charged ws l))

-- The per-query budget is needed only on the truncated node queries.
theorem step {ws : Table} (l : List Entry) (e : Entry) (hs : l.length < 2^96) :
    (∑ a : Word, risk ws ({e with answer := a} :: l)) ≤
      2^256 * (risk ws l + if (action ws e.address l).isSome then 257/2^139 else 0) := by
  simp only [risk,List.length_cons,charged]
  cases h : action ws e.address l with
  | some u =>
    simpa only [Option.isSome_some,↓reduceIte] using update_step u (charged ws l) hs
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,add_zero,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    convert mul_le_mul_of_nonneg_left (Weighted.skip hs (creditOne ((charged ws l).map Move.record))) (by positivity : (0:ℝ) ≤ 2^256) using 1 <;> norm_num [logCredit]

theorem shape (ws : Table) (i : ℕ) (l : List Entry) :
    ∀ r ∈ localRecords i (charged ws l), ∃ j < height ws i,
      r.bits = (ws.getD i []).getD j 0 ∧ r.bits ≠ 224 ∧
      r.below.card ≤ 2^(height ws i-(j+1)) := by
  induction l with
  | nil => simp [charged,localRecords]
  | cons e l ih =>
    intro r hr
    by_cases hv : 1 ≤ e.address.depth ∧ e.address.depth ≤ height ws e.address.tree ∧
        e.address.index < 2^e.address.depth ∧ 1 ≤ width ws e.address ∧ width ws e.address < 224
    · rw [charged, action, dite_eq_left hv] at hr
      dsimp only [update] at hr
      split at hr
      · by_cases ht : e.address.tree = i
        · subst i
          simp only [localRecords,List.filter_cons,beq_self_eq_true,
            ↓reduceIte,List.map_cons,List.mem_cons] at hr
          rcases hr with he|ho
          · subst r
            have heq : e.address.depth-1+1 = e.address.depth := by omega
            refine ⟨e.address.depth-1, by omega, rfl, ne_of_lt hv.2.2.2.2, ?_⟩
            rw [heq]
            exact descendants_card _ _
          · exact ih r ho
        · simp only [localRecords,List.filter_cons,beq_iff_eq,ht,↓reduceIte] at hr
          exact ih r hr
      · exact ih r hr
    · rw [charged, action, dite_eq_right hv] at hr
      exact ih r hr

def affected (ws : Table) (i : ℕ) (l : List Entry) :=
  leaves (localRecords i (charged ws l))


open Lvm6.Swift in
theorem swift_bound (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1) :
    (affected mchgBitsList i l).card ≤ deltaA i := by
  have hh : height mchgBitsList i = Lvm6.Swift.height i := by
    interval_cases i <;> decide +kernel
  have sh := shape mchgBitsList i l
  rw [hh] at sh
  exact volume_bound hi size _ sh (local_safe i safe)
#print axioms swift_bound

open Lvm6.Dense in
theorem dense_bound (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1) :
    (affected mchgBitsList i l).card ≤ deltaA i := by
  have hh : height mchgBitsList i = Lvm6.Dense.height i := by
    interval_cases i <;> decide +kernel
  have sh := shape mchgBitsList i l
  rw [hh] at sh
  exact volume_bound hi size _ sh (local_safe i safe)
#print axioms dense_bound

open Lvm6.Middle in
theorem middle_bound (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1) :
    (affected mchgBitsList i l).card ≤ deltaA i := by
  have hh : height mchgBitsList i = Lvm6.Middle.height i := by
    interval_cases i <;> decide +kernel
  have sh := shape mchgBitsList i l
  rw [hh] at sh
  exact volume_bound hi size _ sh (local_safe i safe)
#print axioms middle_bound
open Lvm6.Focus in
theorem focus_bound (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1) :
    (affected mchgBitsList i l).card ≤ deltaA i := by
  have hh : height mchgBitsList i = Lvm6.Focus.height i := by
    interval_cases i <;> decide +kernel
  have sh := shape mchgBitsList i l
  rw [hh] at sh
  exact volume_bound hi size _ sh (local_safe i safe)
#print axioms focus_bound
#print axioms step
#print axioms membership
end
end Weighted.Tree
