-- New for H6 (shape B, helper L3): the computable twins of shape B's typed stack claims (`Lvm6PhBClaims`, SPEC-B §4
-- rows 32–39): the relayout point claims on STREAM A/B, the region claims split by `t_y` through the view index map
-- `vB`, the mini-bus claims.
import Lvm6VTwBTy
import Lvm6VTwT
import Lvm6PhBClaims

/-!
# Fast twins: shape B's typed claims on the stack

* `recClaimBF`/`recClaimBF_dec`, `regClaimBF`/`regClaimBF_dec`, **`claimsBF Ti o`**, **`claimsBF_dec :
  (claimsBF Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o)`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT relayRounds)
open Finset

/-- **Copy `t`'s relayout point claim** (`PhB.recClaimB`) in the word field. -/
def recClaimBF (t : ℕ) (rr : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => eqAboveF ⟨18, SPB.streamSlotB t * 2 ^ 18⟩ X * (pointRecF rr v).f (X.take 18), v⟩

theorem recClaimBF_dec (t : ℕ) (rr : List FE2) (v : FE2) :
    (recClaimBF t rr v).dec = PhB.recClaimB t (rr.map FE2.toE2) (FE2.toE2 v) := by
  rw [PhB.recClaimB, ← pointRecF_dec]
  simp only [FClaim.dec, recClaimBF, Lvm6.Ty.recClaimG, Prod.mk.injEq]
  refine ⟨funext fun X => ?_, rfl⟩
  rw [toE2_mul', toE2_eqAboveF, map_toE2_ofE2, List.map_take]

/-- **A region claim of shape B** (`PhB.regClaimB`) in the word field. -/
def regClaimBF (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => ∑ t ∈ range 2, eqAtF [ry2.getD yVars 0] t * regSumW Ti (· == s)
      (fun y => eqAtF (ry2.take yVars) y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i), v⟩

theorem regClaimBF_dec (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) :
    (regClaimBF Ti s ry2 v).dec = PhB.regClaimB Ti s (ry2.map FE2.toE2) (FE2.toE2 v) := by
  simp only [FClaim.dec, regClaimBF, PhB.regClaimB, PhB.cB, regSumT, Prod.mk.injEq, and_true]
  funext X
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, coe_tE, toE2_regSumW, toE2_eqAtF]
  simp only [List.map_cons, List.map_nil, toE2_getD]
  congr 1
  unfold regSumW
  refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
  split
  · refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    dsimp only
    rw [toE2_mul', toE2_eqAtF, List.map_take, PhB.wtB]
    cases NodeB.vB t (PhB.pW Ti s _) with
    | none => simp [Option.elim, toE2_zero']
    | some i => simp only [Option.elim, toE2_eqAtF, map_toE2_ofE2]
  · rfl

/-- **Shape B's typed claims on the stack** (`PhB.claimsOnStackB`) in the word field. -/
def claimsBF (Ti : TInst6) (o : OutBF) : List FClaim :=
  [recClaimBF 0 o.r.1 (o.r.2.getD 0 0), recClaimBF 1 o.r.1 (o.r.2.getD 1 0),
    regClaimBF Ti .sigma o.ry2 (o.rv.getD 2 0), regClaimBF Ti .com o.ry2 (o.rv.getD 0 0),
    regClaimBF Ti .ks o.ry2 (o.rv.getD 3 0)] ++ o.cl

theorem claimsBF_dec (Ti : TInst6) (o : OutBF) :
    (claimsBF Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o) := by
  simp only [claimsBF, PhB.claimsOnStackB, outBD, l2D, List.map_append, List.map_cons, List.map_nil,
    recClaimBF_dec, regClaimBF_dec, toE2_getD]

end Lvm6.V
