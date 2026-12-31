import RowGuard
import PhysicalRows
import CompactEval

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 850000

def changes (a : Array Packed674.Compact.Entry) :=
  let c := corrections a
  c ++ move c ++ rows 524288 physical

noncomputable section

theorem wire_add (l r : List EntT) (g : E2) (x y : List E2) :
    wireMES (l++r) xVars g x y = wireMES l xVars g x y + wireMES r xVars g x y := by
  simp [wireMES]

theorem wire_perm {l r : List EntT} (h : l.Perm r) (g : E2) (x y : List E2) :
    wireMES l xVars g x y = wireMES r xVars g x y :=
  (h.map _).sum_eq

theorem wire_move (l : List EntT) (g : E2) (x y : List E2) :
    wireMES l xVars g x y +
        (wireMES (l.filter affected) xVars g x y + wireMES (move (l.filter affected)) xVars g x y)
      = wireMES (move l) xVars g x y := by
  induction l with
  | nil => simp [wireMES,move]
  | cons e l ih =>
    by_cases h : redirect e.y = e.y
    · simp only [List.filter_cons,affected,decide_eq_true_eq,ne_eq,h,ite_false,
        not_true_eq_false,move,List.map_cons,wireMES,List.sum_cons,cE] at *
      rw [add_assoc,ih]
    · have a : affected e = true := decide_eq_true h
      rw [List.filter_cons_of_pos a]
      simp only [move,List.map_cons,wireMES,List.sum_cons,cE] at *
      generalize g ^ kE e.o * (e.c.toE2 * eqAtF (x++y) (e.x+2^xVars*e.y)) = u
      rw [add_add_add_comm u,← add_assoc u u,CharTwo.add_self_eq_zero,zero_add]
      linear_combination ih

theorem changes_eq (Q : Program) (ly : Lay) (ok : ly.Ok Q) (g : E2) (x y : List E2) :
    let base := substitute Packed674.Compact.columns (entsE Q ly)
    wireMES base xVars g x y + wireMES (changes (Packed674.Compact.rows Q ly)) xVars g x y =
      wireMES (augment base physical) xVars g x y := by
  have p := corrections_perm Q ly ok
  have pm := p.map (fun e => {e with y := redirect e.y})
  dsimp only [changes,augment]
  rw [wire_add,wire_add,wire_add,wire_perm p,wire_perm (show (move _).Perm (move _) from pm),
    ← add_assoc,wire_move]

end
end Packed674.Columns14.Internal
