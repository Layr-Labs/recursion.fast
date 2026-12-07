-- New for H6 (shape B, helper L3): shape B's doubled mini-bus tables `tabsB` (the prover's `r3mb::tables_b`: the
-- deployed P17 tables, every committed column relocated by the view map `vB t`, C_rec columns at `recOff + off`
-- first; copy B's separators `g^3 → g^5`, `g^4 → g^6`). Split out of `Lvm6VTwBInst` (minimal imports, no cycle with
-- L1d's `Lvm6PhBTab*`).
import Lvm6NodeBReloc
import Lvm6VGuard6

/-!
# Shape B's doubled mini-bus tables

* `sepMapB`, `relocColB`, **`relocTabB t tb`**, **`tabsB`** (copy A's relocated tables, then copy B's).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.M3

/-- Copy `t`'s separator: copy B maps `g^3 → g^5` (K cells) and `g^4 → g^6` (E cells). -/
def sepMapB (t : ℕ) (s : FK) : FK :=
  if t = 1 then (if s = FK.x ^ 3 then FK.x ^ 5 else if s = FK.x ^ 4 then FK.x ^ 6 else s) else s

/-- A committed column of the P17 stack moved to copy `t`'s place on the B stack (C_rec columns from `recOff`). -/
def relocColB (t : ℕ) : ColSrc → ColSrc
  | .com false off => .com false ((NodeB.vB t off).getD 0)
  | .com true off => .com false ((NodeB.vB t (Ty.recOff + off)).getD 0)
  | c => c

/-- **A P17 table relocated to copy `t`** (`r3mb::relocate_b`). -/
def relocTabB (t : ℕ) (tb : Tab) : Tab where
  τ := tb.τ
  cols := tb.cols.map (relocColB t)
  cons := tb.cons
  reads := tb.reads.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  seeds := tb.seeds.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  deg := ⟨tb.deg.1, fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.1 r0 h0,
    fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.2 r0 h0⟩

/-- **Shape B's doubled mini-bus tables** (`r3mb::tables_b`): copy A's, then copy B's. -/
def tabsB : List Tab := base6.Ti.mbT.map (relocTabB 0) ++ base6.Ti.mbT.map (relocTabB 1)

end Lvm6.V
