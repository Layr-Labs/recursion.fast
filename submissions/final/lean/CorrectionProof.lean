import PrivateRows
import PhysicalRows
import CompactEval
section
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
end
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local irreducible] liveCache liveLay program liveOk
structure Chunk where
  weights : Array FE2
  radix : Nat
def chunk (p : List FE2) : Chunk := ⟨eqKernelAFB p,2^p.length⟩
def prepare : Nat → List FE2 → List Chunk
  | 0, p => [chunk p]
  | n+1, p => chunk (p.take 10) :: prepare n (p.drop 10)
def applyChunks : List Chunk → Nat → FE2
  | [], _ => 1
  | c::cs, i => c.weights.getD (i%c.radix) 0 * applyChunks cs (i/c.radix)
theorem chunk_ok (p : List FE2) (i : Nat) :
    (chunk p).weights.getD (i%(chunk p).radix) 0 = eqAtF p i := by
  dsimp only [chunk]
  rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
    ← eqAtF_mod]
theorem prepare_ok (n : Nat) (p : List FE2) (i : Nat) :
    applyChunks (prepare n p) i = eqAtF p i := by
  induction n generalizing p i with
  | zero => rw [prepare,applyChunks,applyChunks,mul_one,chunk_ok]
  | succ n ih =>
    rw [prepare,applyChunks,chunk_ok,ih]
    change eqAtF (p.take 10) i * eqAtF (p.drop 10) (i / 2^(p.take 10).length) = _
    rw [← eqAtF_append,List.take_append_drop]
def changeEval (es : List EntT) (g : FE2) (p : List FE2) :=
  let tables := if p.length ≤ 41 then prepare 3 p else []
  let v := fun i => if p.length ≤ 41 then applyChunks tables i else eqAtFB p i
  es.foldr (fun e acc =>
    let w := if e.o = 0 then 1 else if e.o = 1 then g else g*g
    w * (e.c * v (e.x+2^xVars*e.y)) + acc) 0
theorem changeEval_eq (es : List EntT) (g : FE2) (p : List FE2) :
    changeEval es g p = Grid.Compact.coefficient es g p := by
  by_cases h : p.length ≤ 41 <;> simp only [changeEval,Grid.Compact.coefficient,h,ite_true,ite_false,prepare_ok,eqAtFB_eq]
def checkedData : Bool × List EntT :=
  let a := liveRows
  (rowGuard a,changes a)
def checkedMatrix (g : FE2) (p : List FE2) :=
  Packed674.Compact.eval g p + changeEval checkedData.2 g p
def baseEntries := substitute Packed674.Compact.columns (entsE program liveLay)
theorem checkedMatrix_ok (h : liveOk = true) :
    Grid.Compact.CoefficientOk (augment baseEntries physical) checkedMatrix := by
  intro g x y
  rw [checkedMatrix,toE2_add',Packed674.Compact.eval_ok h,changeEval_eq,Grid.Compact.coefficient_ok]
  exact changes_eq program liveLay (live_sound h).1 _ _ _
theorem base_low (h : liveOk = true) (check : checkedData.1 = true) :
    ∀ e ∈ baseEntries, e.x < 524288 :=
  low_checked program liveLay (live_sound h).1 check
end Packed674.Columns14.Internal
end
