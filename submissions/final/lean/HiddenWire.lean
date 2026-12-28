import HiddenRows

namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def table (es : List EntT) (z : Nat → K) : RawColumns :=
  fun k x => (es.map fun e => if inOE k e.o ∧ e.x = x
    then cE e * embed z e.y else 0).sum

def Fits (es : List EntT) :=
  ∀ e ∈ es, e.o < 4 ∧ e.x < 2^xVars ∧ e.y < 2^yVars

theorem table_mle {es : List EntT} (fit : Fits es) (z : Nat → K) (rx : List E2)
    (hr : rx.length = xVars) (k : Nat) :
    mleXE rx (table es z k) = valsES es (embed z) rx k := by
  have hb : ∀ e ∈ es, e.x < 2^rx.length := fun e he => hr ▸ (fit e he).2.1
  exact sum_slot_collapseE es _ hb (fun e => inOE k e.o) (eqAtF rx) (fun e => cE e * embed z e.y)

theorem table_wire {es : List EntT} (fit : Fits es) (z : Nat → K) (g : E2)
    (rx a : List E2) (hr : rx.length = xVars) :
    eqCubeSumF a yVars (wireTerm es g rx a z) [] =
      wireScale a * wBatchE g (rawValues (table es z) rx) := by
  have start : tCubeSumF yVars (wireGES es xVars (embed z) g rx) [] =
      wBatchE g (rawValues (table es z) rx) := by
    rw [wire_nil_ES _ _ _ _ _ fit hr]
    simp only [rawValues,table_mle fit z rx hr,vals3ES]
  rw [← start,tCubeSumF_nil,eqCubeSumF_nil,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wireTerm,wireGES,weighted_cube es g rx a fit hr (Finset.mem_range.mp hu),
    ← mul_assoc,← mul_assoc,flip_cancel,mul_assoc]

theorem table_append (es fs : List EntT) (z : Nat → K) (k x : Nat) :
    table (es++fs) z k x = table es z k x + table fs z k x := by
  simp [table]

theorem base_table (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (ok : ly.Ok Q) (z : Nat → K)
    (k x : Nat) (hk : k < 3) (hx : x < 2^xVars) :
    table (substitute cols (entsE Q ly)) z k x =
      colE Q ly (Packed674.Compact.Matrix.restore cols z) k x := by
  have n : (bitsF x xVars : List E2).length = xVars := bitsF_length _ _
  rw [← mleXE_bits hx (table _ _ _),table_mle (substitute_fit cols bound Q ly ok) z _ n,
    substitute_value,← mleXE_bits hx (colE _ _ _ _),mleXE_colE Q ly ok _ hk n]
  rfl

end
end Packed674.Shared
