-- Computable twins of Shape B's typed stack claims (`Lvm6PhBClaims`, `M = 22`, zero Hotwire):
-- the combined region claim (`S_flat`, `σ′`, `com`, `KS`) split by `t_y` through `vB`.
import Lvm6VTwBTy
import Lvm6VTwT
import Lvm6VTwR
import Lvm6PhBClaims

/-!
# Fast twins: shape B's typed claims on the stack

* `regClaimBF`/`regClaimBF_dec`, **`claimsBF Ti o`**, **`claimsBF_dec :
  (claimsBF Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o)`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT)
open Finset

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

/-- Combine the four source weights without changing their copy factors. -/
def regionTotalF (reg : YSrc → List FE2 → FE2 → FClaim) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => (reg .com ry2 0).f X + (reg .sflat ry2 0).f X +
    (reg .sigma ry2 0).f X + (reg .ks ry2 0).f X, v⟩

def claimsBF (Ti : TInst6) (o : OutBF) : List FClaim :=
  [regionTotalF (regClaimBF Ti) o.ry2 (sumF o.rv)]

theorem claimsBF_dec (Ti : TInst6) (o : OutBF) :
    (claimsBF Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o) := by
  simp only [claimsBF, PhB.claimsOnStackB, outBD, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine Prod.ext (funext fun X => ?_) (toE2_sumF _)
  have part (s : YSrc) := congrArg (fun c : StackClaim6 => c.1 X) (regClaimBF_dec Ti s o.ry2 0)
  simp only [FClaim.dec, toE2_zero'] at part
  simp only [FClaim.dec, regionTotalF, PhB.regionTotalB, toE2_add', part]

/-- Fast lift of 16 `Subfield32` bit-plane claims of `W = h42` into 64 standard-basis bit-slice claims. -/
def liftWSlicesF (ws : List FE2) (k : ℕ) : FE2 :=
  ∑ i ∈ range 16, if (Lvm6.Subfield32.coordinates[i]!).testBit k then ws.getD i 0 else 0

theorem toE2_liftWSlicesF (ws : List FE2) (k : Fin 64) :
    FE2.toE2 (liftWSlicesF ws k.1) = PhB.liftWSlices (ws.map FE2.toE2) k := by
  unfold liftWSlicesF PhB.liftWSlices
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [coe_tE, toE2_getD]
  · simp

/-- Fast `PhB.sWOf` in the word field (`pt` length 22 unconditionally, 64 lifted slice values). -/
def sWOfF (o : OutBF) : SliceF :=
  ⟨List.ofFn (fun i : Fin 16 => o.ry2.getD i.1 0) ++ bitsF 42 6,
    List.ofFn (fun k : Fin 64 => liftWSlicesF o.wSlices k.1)⟩

theorem sWOfF_dec (o : OutBF) : (sWOfF o).dec = PhB.sWOf (outBD o) := by
  unfold sWOfF PhB.sWOf SliceF.dec outBD
  congr 1
  · rw [List.map_append, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) (by simpa only [← coe_tE] using map_bitsF tE 42 6)
    dsimp only [Function.comp_apply]
    exact toE2_getD o.ry2 i.1
  · funext z
    rw [List.map_ofFn, List.getD_eq_getElem _ _ (by simp [z.isLt]), List.getElem_ofFn]
    exact toE2_liftWSlicesF o.wSlices z

end Lvm6.V
