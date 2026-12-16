-- Computable twins of Shape B's typed stack claims (`A3b`: `M_32 = 22`, `Phi_two` (`Ti0`/`Ti1`),
-- `liftTowerF` on `regionTotalF`, and direct 32-slice `sWOfF : SliceF32` on `lo32(W = h31)`).
import Lvm6VTwBTy
import Lvm6VTwT
import Lvm6VTwR
import Lvm6PhBClaims

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT)
open Lvm6.Tower32 (liftTowerF liftTowerF_dec SliceF32)
open Finset

/-- **A region claim of shape B (`21` `K`-vars, `Ti0` + `Ti1`)** in the word field. -/
def regClaimBF (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List FE2) (c0 c1 v : FE2) : FClaim :=
  ⟨fun X =>
    c0 * regSumW Ti0 (· == s)
      (fun y => eqAtF ry y * (NodeB.vB 0 (PhB.pW Ti0 s y)).elim 0 fun i => eqAtF X i) +
    c1 * regSumW Ti1 (· == s)
      (fun y => eqAtF ry y * (NodeB.vB 1 (PhB.pW Ti1 s y)).elim 0 fun i => eqAtF X i), v⟩

private theorem regSumW_vB_dec (Ti : TInst6) (s : YSrc) (t : ℕ) (ry : List FE2) (X : List E2) :
    FE2.toE2 (regSumW Ti (· == s)
      (fun y => eqAtF ry y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF (X.map FE2.ofE2) i)) =
    regSumT Ti (· == s) (fun y => PhB.wtB t (PhB.pW Ti s y) X) (ry.map FE2.toE2) := by
  rw [toE2_regSumW]
  unfold regSumT regSumW
  refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
  split
  · refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    dsimp only
    rw [toE2_mul', toE2_eqAtF, PhB.wtB]
    cases NodeB.vB t (PhB.pW Ti s _) with
    | none => simp [Option.elim, toE2_zero']
    | some i => simp only [Option.elim, toE2_eqAtF, map_toE2_ofE2]
  · rfl

theorem regClaimBF_dec (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List FE2) (c0 c1 v : FE2) :
    (regClaimBF Ti0 Ti1 s ry c0 c1 v).dec =
      PhB.regClaimB Ti0 Ti1 s (ry.map FE2.toE2) (FE2.toE2 c0) (FE2.toE2 c1) (FE2.toE2 v) := by
  simp only [FClaim.dec, regClaimBF, PhB.regClaimB, Prod.mk.injEq, and_true]
  funext X
  rw [toE2_add', toE2_mul', toE2_mul', regSumW_vB_dec Ti0 s 0, regSumW_vB_dec Ti1 s 1]

/-- Combine the four source weights on `21` `K`-vars without changing their copy factors. -/
def regionTotalF (reg : YSrc → List FE2 → FE2 → FE2 → FE2 → FClaim) (ry : List FE2) (c0 c1 v : FE2) : FClaim :=
  ⟨fun X => (reg .com ry c0 c1 0).f X + (reg .sflat ry c0 c1 0).f X +
    (reg .sigma ry c0 c1 0).f X + (reg .ks ry c0 c1 0).f X, v⟩

/-- **The shape-B typed stack claim on `M_32 = 22` `GF(2^32)`-vars**: `liftTowerF` of `regionTotalF`. -/
def claimsBF (Ti0 Ti1 : TInst6) (o : OutBF) : List FClaim :=
  [liftTowerF (regionTotalF (regClaimBF Ti0 Ti1) o.ry o.c0 o.c1 (sumF o.rv))]

theorem claimsBF_dec (Ti0 Ti1 : TInst6) (o : OutBF) :
    (claimsBF Ti0 Ti1 o).map FClaim.dec = PhB.claimsOnStackB Ti0 Ti1 (outBD o) := by
  simp only [claimsBF, PhB.claimsOnStackB, outBD, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    liftTowerF_dec]
  congr 1
  refine Prod.ext (funext fun X => ?_) (toE2_sumF _)
  have part (s : YSrc) := congrArg (fun c : StackClaim6 => c.1 X) (regClaimBF_dec Ti0 Ti1 s o.ry o.c0 o.c1 0)
  simp only [FClaim.dec, toE2_zero'] at part
  simp only [FClaim.dec, regionTotalF, PhB.regionTotalB, toE2_add', part]

/-- Computable `FE2` Direct-Frobenius weight of merged `W = h31` at conjugate `k : Fin 32` (`22` vars). -/
def wFrobWtBF (o : OutBF) (k : Fin 32) (X : List FE2) : FE2 :=
  (∑ b : Fin 32, Lvm6.Tower32.tau32FE2 b * Lvm6.Tower32.invFrobFE2 k.1 (PhB.wPlaneWt o.ry o.c0 o.c1 b.1)) *
    eqPtF ((0 : FE2) :: (List.ofFn (fun i : Fin 16 => Lvm6.Tower32.invFrobFE2 k.1 (o.ry.getD i.1 0)) ++ bitsF 31 5)) X

theorem toE2_wPlaneWt (ry : List FE2) (c0 c1 : FE2) (b : ℕ) :
    FE2.toE2 (PhB.wPlaneWt ry c0 c1 b) = PhB.wPlaneWt (ry.map FE2.toE2) (FE2.toE2 c0) (FE2.toE2 c1) b := by
  unfold PhB.wPlaneWt
  split_ifs
  · rw [toE2_mul', toE2_eqAtF, List.map_drop]
  · rw [toE2_mul', toE2_eqAtF, List.map_drop]
  · exact toE2_zero'

theorem toE2_wFrobWtBF (o : OutBF) (k : Fin 32) (X : List E2) :
    FE2.toE2 (wFrobWtBF o k (X.map FE2.ofE2)) = PhB.wFrobWtB (outBD o) k X := by
  unfold wFrobWtBF PhB.wFrobWtB outBD
  rw [toE2_mul', toE2_eqPtF, map_toE2_ofE2]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← coe_tE, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, coe_tE, Lvm6.Tower32.toE2_tau32FE2, Lvm6.Tower32.toE2_invFrobFE2, toE2_wPlaneWt]
  · congr 1
    rw [List.map_cons, toE2_zero', List.map_append, List.map_ofFn]
    refine congrArg ((0 : E2) :: ·) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
      (by simpa only [← coe_tE] using map_bitsF tE 31 5))
    dsimp only [Function.comp_apply]
    rw [Lvm6.Tower32.toE2_invFrobFE2, toE2_getD]

end Lvm6.V
