-- Entries and their weights for the checked row sum.
import PackedBundle0235

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- An entry as `(c, o, x, y)`. -/
def toQ (e : EntT) : Q4 := (e.c, e.o, e.x, e.y)

/-- An entry's value at the weights `g` (`c · g o x y`). -/
def qval (g : ℕ → ℕ → ℕ → FE2) (q : Q4) : FE2 := q.1 * g q.2.1 q.2.2.1 q.2.2.2

/-- `Φ_Q`'s weight at a point: `eq(pt, idx)`. -/
def phW (pt : List FE2) (o x y : ℕ) : FE2 := eqAtF pt (idxOf o x y)

theorem sum_getD {α : Type} [Inhabited α] (l : List α) (h : α → FE2) :
    ((List.range l.length).map fun i ↦ h (l.getD i default)).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih]
    rfl

end Lvm6.V
