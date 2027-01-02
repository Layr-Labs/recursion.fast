import Checks
namespace Trial.Sparse
open LeanVM.Parameters LeanVM.Protocol.Whir
set_option autoImplicit false
abbrev Form := List (Nat × E2)
abbrev Inverse := Nat → List (Nat × K)
abbrev Memory := Nat → K
abbrev Rows := Nat → Fin 4 → Form
noncomputable def eval (f : Form) (z : Memory) : E2 :=
  (f.map fun t => t.2 * algebraMap K E2 (z t.1)).sum
noncomputable def lift (s : Inverse) (w : Memory) : Memory := fun i =>
  ((s i).map fun t => t.2 * w t.1).sum
noncomputable def expand (s : Inverse) (f : Form) : Form :=
  f.flatMap fun t => (s t.1).map fun u => (u.1,t.2 * algebraMap K E2 u.2)
theorem eval_append (f g : Form) (z : Memory) :
    eval (f ++ g) z = eval f z + eval g z := by simp [eval]
theorem term (c : E2) (l : List (Nat × K)) (w : Memory) :
    eval (l.map fun u => (u.1,c * algebraMap K E2 u.2)) w =
      c * algebraMap K E2 ((l.map fun t => t.2 * w t.1).sum) := by
  induction l with
  | nil => simp [eval]
  | cons h t ih =>
    simp only [eval,List.map_cons,List.sum_cons,map_add,map_mul,mul_add,mul_assoc] at ih ⊢
    rw [ih]
theorem eval_expand (s : Inverse) (f : Form) (w : Memory) :
    eval (expand s f) w = eval f (lift s w) := by
  induction f with
  | nil => simp [expand,eval]
  | cons h t ih =>
    rw [expand,List.flatMap_cons,eval_append,term,← expand,ih]
    simp [eval,lift]
noncomputable def row (m : Rows) (i : Nat) (z : Memory) : E2 :=
  eval (m i 0) z * eval (m i 1) z + eval (m i 2) z + eval (m i 3) z
noncomputable def pass (s : Inverse) (m : Rows) : Rows :=
  fun i k => expand s (m i k)
theorem row_pass (s : Inverse) (m : Rows) (i : Nat) (w : Memory) :
    row (pass s m) i w = row m i (lift s w) := by
  simp only [row,pass,eval_expand]
def Matches (p m : Rows) : Prop :=
  ∀ i w, eval (p i 0) w = eval (m i 0) w ∧ eval (p i 1) w = eval (m i 1) w ∧
    eval (p i 2 ++ p i 3) w = eval (m i 2 ++ m i 3) w
theorem three_pass (release extra₀ extra₁ : Inverse) (raw packed : Rows)
    (h : Matches packed (pass extra₁ (pass extra₀ (pass release raw)))) (w : Memory) :
    (∀ i, row packed i w = 0) ↔
      ∀ i, row raw i (lift release (lift extra₀ (lift extra₁ w))) = 0 := by
  apply forall_congr'
  intro i
  obtain ⟨a,b,d⟩ := h i w
  rw [← row_pass,← row_pass,← row_pass]
  simp only [row,a,b,add_assoc,← eval_append,d]
end Trial.Sparse
