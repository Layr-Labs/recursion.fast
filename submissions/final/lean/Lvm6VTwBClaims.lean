-- Computable twins of Shape B's typed stack claims (`Lvm6PhBClaims`, `M = 22`, zero Hotwire):
-- the combined region claim (`S_flat`, `σ′`, `com`, `KS`) split by `t_y` through `vB`.
import Lvm6VTwBTy
import Lvm6VTwT
import Lvm6VTwR
import Lvm6PhBClaims
import Lvm6VTwBFrob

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

/-! ## The `W = h32` planes' bit-linear claim (`rf6`) -/

/-- `PhB.wKap` in the word field. -/
def wKapF (ry2 : List FE2) (j : ℕ) : FE2 :=
  eqAtF [ry2.getD yVars 0] (j / 8) * eqAtF ((ry2.take yVars).drop 16) (NodeB.wHalfs.getD (j % 8) 0)

theorem toE2_wKapF (ry2 : List FE2) (j : ℕ) : FE2.toE2 (wKapF ry2 j) = PhB.wKap (ry2.map FE2.toE2) j := by
  simp only [wKapF, PhB.wKap, PhB.cB, toE2_mul', toE2_eqAtF, List.map_cons, List.map_nil, toE2_getD,
    List.map_take, List.map_drop]

/-- `PhB.wXi` in the word field: the standard-bit weights `ξ_z = Σ_j [bit j of decode(2^z)]·κ_j`. -/
def wXiF (ry2 : List FE2) : List FE2 :=
  (List.range 64).map fun z => ∑ j ∈ range 16,
    if (Lvm6.Subfield32.decode (2 ^ z)).testBit j then wKapF ry2 j else 0

theorem map_wXiF (ry2 : List FE2) : (wXiF ry2).map FE2.toE2 = PhB.wXi (ry2.map FE2.toE2) := by
  simp only [wXiF, PhB.wXi, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, ← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [coe_tE, toE2_wKapF]
  · exact map_zero tE

/-- **Fast `PhB.wBitOf`**: the planes' bit-linear claim at `r_y[0..16] ‖ bits(32, 6)` with the value `v_W`. -/
def wBitOfF (o : OutBF) : BitClaimF :=
  ⟨List.ofFn (fun i : Fin 16 => o.ry2.getD i.1 0) ++ bitsF 32 6, wXiF o.ry2, o.vW⟩

theorem wBitOfF_dec (o : OutBF) : (wBitOfF o).dec = PhB.wBitOf (outBD o) := by
  have hpt : (List.ofFn (fun i : Fin 16 => o.ry2.getD i.1 0) ++ bitsF 32 6).map FE2.toE2 =
      List.ofFn (fun i : Fin 16 ↦ (o.ry2.map FE2.toE2).getD i.1 0) ++ bitsF 32 6 := by
    rw [List.map_append, List.map_ofFn, decBits]
    refine congrArg (· ++ _) (congrArg List.ofFn (funext fun i => ?_))
    exact toE2_getD o.ry2 i.1
  simp only [wBitOfF, PhB.wBitOf, BitClaimF.dec, outBD]
  rw [hpt, map_wXiF]

/-! ### The same weights from tables built once -/

/-- `decode (2^z)` for `z < 64`: the standard-bit masks of the sixteen planes (a constant of the verifier). -/
def wDecTab : Array ℕ := (Array.range 64).map fun z => Lvm6.Subfield32.decode (2 ^ z)

theorem getD_range_mapN (n : ℕ) (f : ℕ → ℕ) {z : ℕ} (hz : z < n) : ((Array.range n).map f).getD z 0 = f z := by
  simp [Array.getD_eq_getD_getElem?, hz]

theorem getD_lrange_mapF (n : ℕ) (f : ℕ → FE2) {z : ℕ} (hz : z < n) :
    ((List.range n).toArray.map f).getD z 0 = f z := by
  simp [Array.getD_eq_getD_getElem?, hz]

theorem wDecTab_getD {z : ℕ} (hz : z < 64) : wDecTab.getD z 0 = Lvm6.Subfield32.decode (2 ^ z) :=
  getD_range_mapN 64 _ hz

/-- `wXiF` with the sixteen `κ_j` and the masks in tables. -/
def wXiFB (ry2 : List FE2) : List FE2 :=
  let hiT := (List.range 8).toArray.map fun i => eqAtF ((ry2.take yVars).drop 16) (NodeB.wHalfs.getD i 0)
  let c0 := eqAtF [ry2.getD yVars 0] 0
  let c1 := eqAtF [ry2.getD yVars 0] 1
  let kap : Array FE2 := (List.range 16).toArray.map fun j => m2B (if j < 8 then c0 else c1) (hiT.getD (j % 8) 0)
  (List.range 64).map fun z =>
    let m := wDecTab.getD z 0
    VBMulti.sumRangeB 16 fun j => if m.testBit j then kap.getD j 0 else 0

theorem wXiFB_eq : wXiFB = wXiF := by
  funext ry2
  simp only [wXiFB, wXiF]
  refine List.map_congr_left fun z hz => ?_
  rw [wDecTab_getD (List.mem_range.1 hz), VBMulti.sumRangeB_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  split_ifs
  · have h8 : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [getD_lrange_mapF 16 _ hj', getD_lrange_mapF 8 _ h8, m2B_mul, wKapF]
    have hd : j / 8 = if j < 8 then 0 else 1 := by split_ifs <;> omega
    rw [hd]
    split_ifs <;> rfl
  · rfl

/-- `wBitOfF` on the tables. -/
def wBitOfFB (o : OutBF) : BitClaimF :=
  ⟨List.ofFn (fun i : Fin 16 => o.ry2.getD i.1 0) ++ bitsF 32 6, wXiFB o.ry2, o.vW⟩

theorem wBitOfFB_eq : wBitOfFB = wBitOfF := by
  funext o
  simp only [wBitOfFB, wBitOfF, wXiFB_eq]

end Lvm6.V
