import DynamicMatrix76Packed
import SparseLift76
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm6 Lvm6.Ty Lvm6.PhB
open Packed674 Packed674.Columns14.Internal Packed674.Shared
open LeanVM.Parameters Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def original (i : Nat) :=
  if 154593 ≤ i ∧ i < 154601 then 1116163 + (i-154593)
  else if 152555 ≤ i ∧ i < 152645 then 1116175 + (i-152555)
  else i
def visible (e : EntT) := {e with y := original e.y}
def reversible (t : Template) :=
  (constantRows t).all fun e => relocate (original e.y) == e.y
def clearGroup (t : Template) (h : Group) : Bool :=
  if h.y = 17440 ∨ h.y = 17441 ∨ (2383 ≤ h.y ∧ h.y ≤ 2385) ∨ h.y = 2415 then
    (t.patterns.getD h.pat #[]).toList.all fun u =>
      let y := (combine h u).y
      relocate (original y) == y
  else true
def checked (t : Template) := valid t && t.groups.toList.all (clearGroup t)
theorem checked_ok (t : Template) (h : checked t = true) :
    valid t = true ∧ reversible t = true := by
  simp only [checked,Bool.and_eq_true] at h
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp h.2 g hg
  unfold clearGroup at ok
  split at ok
  · exact List.all_eq_true.mp ok u hu
  · rw [beq_iff_eq]
    let y := (combine g u).y
    have low : 64*g.y ≤ y := by simp only [y,combine]; omega
    have high : y < 64*g.y + 64 := by simp only [y,combine]; omega
    have n0 : ¬ (154593 ≤ y ∧ y < 154601) := by omega
    have n1 : ¬ (152555 ≤ y ∧ y < 152645) := by omega
    have n2 : ¬ (1116163 ≤ y ∧ y < 1116171) := by omega
    have n3 : ¬ (1116175 ≤ y ∧ y < 1116265) := by omega
    change relocate (original y) = y
    simp only [original,relocate,ite_eq_right n0,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3]
def sourceRows (t : Template) (a b : Array Nat) :=
  (constantRows t).map visible ++
    t.patches.toList.map (fun p => unpackEntry (patchWord (values a b) p))
theorem install (t : Template) (ok : valid t = true) (rev : reversible t = true)
    (a b : Array Nat) :
    entries76 t a b = (sourceRows t a b).map hide ++ extra := by
  simp only [valid,Bool.and_eq_true] at ok
  have fixed : ((constantRows t).map visible).map hide = constantRows t := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id ..)
    intro e he
    have h := beq_iff_eq.mp (List.all_eq_true.mp rev e he)
    simp [hide,visible,h]
  rw [sourceRows,List.map_append,fixed,List.map_map,List.append_assoc]
  have patch : ∀ p ∈ t.patches.toList,
      hide (unpackEntry (patchWord (values a b) p)) = materialize (values a b) p :=
    fun p hp => patch_eq _ _ (List.all_eq_true.mp ok.2 p hp)
  simp only [entries76,variableRows,Function.comp_def]
  rw [List.map_congr_left patch]
theorem below (t : Template) (ok : valid t = true) (a b : Array Nat) :
    ∀ e ∈ sourceRows t a b, e.x < 524288 := by
  simp only [valid,Bool.and_eq_true] at ok
  intro e he
  rcases List.mem_append.mp he with c|v
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp c
    obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    have hg := List.all_eq_true.mp ok.1 h hh
    simp [validGroup] at hg
    simp only [visible,combine]
    omega
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp v
    have q := List.all_eq_true.mp ok.2 p hp
    have h := (materialize_fits a b p q).2.1
    rw [← patch_eq _ _ q] at h
    exact h
noncomputable section
def formRows (es : List EntT) : Sparse.Rows := fun i k =>
  (es.filter fun e => decide (inOE k.val e.o ∧ e.x = i)).map fun e => (e.y,cE e)
theorem form_eval (es : List EntT) (z : Sparse.Memory) (i : Nat) (k : Fin 4) :
    Sparse.eval (formRows es i k) z = Shared.table es z k.val i := by
  induction es with
  | nil => simp [formRows,Sparse.eval,Shared.table]
  | cons e es ih =>
    by_cases h : inOE k.val e.o ∧ e.x = i <;>
      simp [formRows,Sparse.eval,Shared.table,embed,h] at ih ⊢ <;> exact ih
theorem form_delta (es : List EntT) (z : Sparse.Memory) (i : Nat) :
    Sparse.row (formRows es) i z = rawDelta (Shared.table es z) i := by
  have zero : Shared.table es z 3 i = 0 := by
    induction es with
    | nil => simp [Shared.table]
    | cons e es ih => simp [Shared.table,inOE]
  simp [Sparse.row,rawDelta,form_eval,zero]
private theorem table_hide (es : List EntT) (z : Sparse.Memory) (k i : Nat) :
    Shared.table (es.map hide) z k i = Shared.table es (z ∘ relocate) k i := by
  simp [Shared.table,hide,List.map_map,Function.comp_def,cE,embed]
  rfl
private theorem table_high (es : List EntT) (z : Sparse.Memory) (k i : Nat)
    (lt : ∀ e ∈ es, e.x < 524288) (hi : 524288 ≤ i) :
    Shared.table es z k i = 0 := by
  induction es with
  | nil => simp [Shared.table]
  | cons e es ih =>
    have ne := (lt_of_lt_of_le (lt e List.mem_cons_self) hi).ne
    simp only [Shared.table,List.map_cons,List.sum_cons,ne,and_false,ite_false,zero_add]
    exact ih fun t ht => lt t (List.mem_cons_of_mem _ ht)
theorem recover_rows (t : Template) (ok : valid t = true) (rev : reversible t = true)
    (a b : Array Nat) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    (∀ i, Sparse.row (formRows (sourceRows t a b)) i (z ∘ relocate) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  rw [zeroOnF_nil,install t ok rev] at sat
  have low := below t ok a b
  constructor
  · intro i
    rw [form_delta]
    by_cases h : i < 524288
    · have eq (k : Nat) :
          Shared.table ((sourceRows t a b).map hide ++ extra) z k i =
            Shared.table (sourceRows t a b) (z ∘ relocate) k i := by
        rw [table_append,table_hide,extra,rows_before _ _ _ _ _ h,add_zero]
      simpa only [rawDelta,eq] using sat i (by change _ < 1048576; omega)
    · simp [rawDelta,table_high _ _ _ _ low (Nat.le_of_not_gt h)]
  · intro r hr
    let rs := physical.map translate
    have mem : translate r ∈ rs := List.mem_map_of_mem hr
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
    rw [← he]
    have hn : rs.length = 974 := by rw [show rs = _ from rfl,List.length_map,physical_check.1]
    have h := sat (524288+i) (by change _ < 1048576; omega)
    apply (product_ok (524288+i) _ z).mp
    have eq (k : Nat) :
        Shared.table ((sourceRows t a b).map hide ++ extra) z k (524288+i) =
          Shared.table (entries (524288+i) rs[i]) z k (524288+i) := by
      rw [table_append,table_hide,table_high _ _ _ _ low (by omega),zero_add]
      exact rows_at 524288 rs z k i hi
    simpa only [rawDelta,eq] using h
theorem lift_rows (t : Template) (ok : valid t = true) (rev : reversible t = true)
    (a b : Array Nat) (z : Sparse.Memory) (release first second : Sparse.Inverse)
    (raw : Sparse.Rows)
    (correct : Sparse.Matches (formRows (sourceRows t a b))
      (Sparse.pass second (Sparse.pass first (Sparse.pass release raw))))
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    (∀ i, Sparse.row raw i
      (Sparse.lift release (Sparse.lift first (Sparse.lift second (z ∘ relocate)))) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  obtain ⟨base,prod⟩ := recover_rows t ok rev a b z sat
  exact ⟨(Sparse.three_pass _ _ _ _ _ correct _).mp base,prod⟩
end
end Trial.Entry.DynamicMatrix
