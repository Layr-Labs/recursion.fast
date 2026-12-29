import Lvm6PhBTyCheck

namespace Packed674.Compact.Matrix
open Lvm Lvm.Typed Lvm.Loop Lvm.E2T Lvm.E2V LeanVM.Parameters Lvm6.PhB Lvm6.Ty
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Each reference names final columns directly, so decoding never follows
    pointers recursively. An empty right side denotes zero. -/
abbrev Columns := Nat → List Nat

def substitute (cols : Columns) (es : List EntT) :=
  es.flatMap fun e => (cols e.y).map fun y => {e with y := y}

def restore (cols : Columns) (z : Nat → K) (y : Nat) : FK :=
  FK.ofBF64 ((cols y).map z).sum

def embed (z : Nat → K) (y : Nat) : E2 := algebraMap K E2 (z y)

theorem substitute_fit (cols : Columns)
    (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (ok : ly.Ok Q) :
    ∀ e ∈ substitute cols (entsE Q ly), e.o < 4 ∧ e.x < 2^xVars ∧ e.y < 2^yVars := by
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ho,hx,hb⟩ := entsE_fit Q ly ok a ha
  exact ⟨ho,hx,bound _ hb _ hy⟩

theorem substitute_value (cols : Columns) (es : List EntT)
    (z : Nat → K) (rx : List E2) (k : Nat) :
    valsES (substitute cols es) (embed z) rx k =
      valsES es (Lvm6.Ty.zwE (restore cols z)) rx k := by
  induction es with
  | nil => simp only [valsES,substitute,List.flatMap_nil,List.map_nil]
  | cons e es ih =>
    unfold valsES substitute at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    simp only [List.map_map,Function.comp_def,cE,Lvm6.Ty.zwE,restore,kG_ofBF64,embed]
    induction cols e.y with
    | nil => simp
    | cons j js ih' => simp only [List.map_cons,List.sum_cons,ih',map_add,mul_add]; split <;> simp

/-- The wiring sumcheck reads the compact stack. Its initial value is
    exactly the original program's zerocheck batch on the restored stack. -/
theorem wire_start (cols : Columns)
    (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (ok : ly.Ok Q) (z : Nat → K)
    (γ : E2) (rx : List E2) (hrx : rx.length = xVars) :
    tCubeSumF yVars (wireGES (substitute cols (entsE Q ly)) xVars (embed z) γ rx) [] =
      wBatchE γ (vals3 Q ly (restore cols z) rx) := by
  rw [wire_nil_ES _ _ _ _ _ (substitute_fit cols bound Q ly ok) hrx]
  simp only [vals3ES,substitute_value,vals3,
    mleXE_colE Q ly ok _ (by decide : 0 < 3) hrx,
    mleXE_colE Q ly ok _ (by decide : 1 < 3) hrx,
    mleXE_colE Q ly ok _ (by decide : 2 < 3) hrx]
  rfl

end
end Packed674.Compact.Matrix
