-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller (`spCaller6Multi`) with Layer-0 9-round `(z, y)` Gruen and Layers 1–2 `080` 9-round `(z, y)`.
import Lvm6KMultiSpongeB
import Lvm6VTwS
import Lvm6VM2K
import Lvm6VPhiU

set_option autoImplicit false

namespace Lvm6.VBMulti

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB
open Finset

/-! ## Fast `iotaGB`, `cPowInv`/`rhoPow`, and 5-column `080` 9-round helpers -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- `C_pow⁻¹` in `FE2`. -/
def cPowInvFE2 : FE2 := FE2.ofK cPowInvFK

/-- `ρ` (length 6) in `FE2`. -/
def rhoPowFE2 : List FE2 := rhoPowFK.map FE2.ofK

theorem toE2_cPowInvFE2 : FE2.toE2 cPowInvFE2 = cPowInvF := by
  show FE2.toE2 (FE2.ofK cPowInvFK) = kF (FK.toBF64 cPowInvFK)
  rw [FE2.toE2_ofK]
  rfl

theorem map_rhoPowFE2 : rhoPowFE2.map FE2.toE2 = rhoPowF := by
  simp only [rhoPowFE2, rhoPowF, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show FE2.toE2 (FE2.ofK x) = kF (FK.toBF64 x)
  rw [FE2.toE2_ofK]
  rfl

/-- Extract the 25-lane selector for column `x < 5` from `eY` (`l = x + 5*y`). -/
def laneYArr {F : Type} [Zero F] (eY : Array F) (x : ℕ) : Array F :=
  (Array.range 25).map fun l => if l % 5 = x then eY.getD (l / 5) 0 else 0

theorem map_laneYArr {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eY : Array F) (x : ℕ) :
    (laneYArr eY x).map φ = laneYArr (eY.map φ) x := by
  simp only [laneYArr, Array.map_map, Function.comp_def]
  refine Array.map_congr_left fun l _ => ?_
  split_ifs
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases eY[l / 5]? with
    | none => simp [map_zero]
    | some v => rfl
  · exact map_zero φ

/-- `WtF5 w x p` equals `weightedRefF (eqKernelAF (p.take 6)) (laneYArr (eqKernelAF (p.drop 6)) x) w`. -/
theorem WtF5_eq_weightedRefF (w p : List E2) (hp : p.length = 9) {x : ℕ} (hx : x < 5) :
    WtF5 w x p = weightedRefF (eqKernelAF (p.take 6)) (laneYArr (eqKernelAF (p.drop 6)) x) w := by
  symm
  unfold WtF5 weightedRefF
  rw [sumF_map_range, show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := Finset.mem_range.1 hy
  rw [Finset.sum_eq_single x]
  · have hl : 5 * y + x < 25 := by omega
    have hgetL : (laneYArr (eqKernelAF (p.drop 6)) x).getD (5 * y + x) 0 = eqAtF (p.drop 6) y := by
      rw [laneYArr, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_range, ite_eq_left hl, Option.map_some, Option.getD_some,
        show (5 * y + x) % 5 = x by omega, ite_eq_left rfl, show (5 * y + x) / 5 = y by omega,
        arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, List.length_drop, hp,
        ite_eq_left (by omega)]
    rw [hgetL, sumF_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := Finset.mem_range.1 hz
    have hgetZ : (eqKernelAF (p.take 6)).getD z 0 = eqAtF (p.take 6) z := by
      rw [arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, List.length_take, hp,
        show min 6 9 = 6 from rfl, show (2 : ℕ) ^ 6 = 64 from rfl, ite_eq_left (by omega)]
    have hpt : eqAtF p (64 * y + z) = eqAtF (p.take 6) z * eqAtF (p.drop 6) y := by
      conv_lhs => rw [← List.take_append_drop 6 p]
      rw [eqAtF_append, List.length_take, hp, show min 6 9 = 6 from rfl,
        show (2 : ℕ) ^ 6 = 64 from rfl, show (64 * y + z) / 64 = y by omega,
        eqAtF_mod (p.take 6), List.length_take, hp, show min 6 9 = 6 from rfl,
        show (2 : ℕ) ^ 6 = 64 from rfl, show (64 * y + z) % 64 = z by omega]
    rw [hgetZ, hpt, arr_getD_toList, List.toList_toArray, add_comm (5 * y) x]
    ring
  · intro x' hx' hne
    have hx'' := Finset.mem_range.1 hx'
    have hl : 5 * y + x' < 25 := by omega
    rw [laneYArr, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_range, ite_eq_left hl, Option.map_some, Option.getD_some,
      show (5 * y + x') % 5 = x' by omega, ite_eq_right hne, zero_mul]
  · intro hn; exact absurd (Finset.mem_range.2 hx) hn

/-- 25-lane weight array for 5-column degree-4 batching: `l ↦ eY[l / 5] * β^{l % 5}`. -/
def laneWA5 {F : Type} [Field F] (eY : Array F) (beta : F) : Array F :=
  let b2 := beta * beta
  let b3 := beta * b2
  let b4 := beta * b3
  let bp : Array F := #[1, beta, b2, b3, b4]
  (Array.range 25).map fun l => eY.getD (l / 5) 0 * bp.getD (l % 5) 0

theorem map_laneWA5 (eY : Array FE2) (beta : FE2) :
    (laneWA5 eY beta).map FE2.toE2 = laneWA5 (eY.map FE2.toE2) (FE2.toE2 beta) := by
  simp only [laneWA5, Array.map_map, Function.comp_def, ← coe_tE, map_mul, arr_getD_map]
  refine Array.map_congr_left fun l _ => ?_
  have hlt : l % 5 < 5 := Nat.mod_lt l (by decide)
  interval_cases (l % 5) <;> simp [Array.getD, map_mul, map_one]

/-- `batchWF5 p beta` equals `outerUGF (eqKernelAF (p.take 6)) (laneWA5 (eqKernelAF (p.drop 6)) beta)`. -/
theorem batchWF5_outer (p : List E2) (hp : p.length = 9) (beta : E2) :
    batchWF5 p beta = outerUGF (eqKernelAF (p.take 6)) (laneWA5 (eqKernelAF (p.drop 6)) beta) := by
  unfold batchWF5 outerUGF
  change (List.range 1600).map _ = (List.range 1600).map _
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  have hl : j / 64 < 25 := by omega
  have hz : j % 64 < 64 := Nat.mod_lt _ (by decide)
  have hy : (j / 64) / 5 < 5 := by omega
  have hgetZ : (eqKernelAF (p.take 6)).getD (j % 64) 0 = eqAtF (p.take 6) (j % 64) := by
    rw [arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, List.length_take, hp,
      show min 6 9 = 6 from rfl, show (2 : ℕ) ^ 6 = 64 from rfl, ite_eq_left (by omega)]
  have hgetY : (eqKernelAF (p.drop 6)).getD ((j / 64) / 5) 0 = eqAtF (p.drop 6) ((j / 64) / 5) := by
    rw [arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, List.length_drop, hp,
      ite_eq_left (by omega)]
  have hgetL : (laneWA5 (eqKernelAF (p.drop 6)) beta).getD (j / 64) 0 =
      eqAtF (p.drop 6) ((j / 64) / 5) * beta ^ ((j / 64) % 5) := by
    rw [laneWA5, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left hl,
      Option.map_some, Option.getD_some, hgetY]
    congr 1
    have hx : (j / 64) % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases ((j / 64) % 5) <;> simp [Array.getD] <;> ring
  have hpt : eqAtF p (64 * ((j / 64) / 5) + j % 64) =
      eqAtF (p.take 6) (j % 64) * eqAtF (p.drop 6) ((j / 64) / 5) := by
    conv_lhs => rw [← List.take_append_drop 6 p]
    rw [eqAtF_append, List.length_take, hp, show min 6 9 = 6 from rfl,
      show (2 : ℕ) ^ 6 = 64 from rfl,
      show (64 * ((j / 64) / 5) + j % 64) / 64 = (j / 64) / 5 by omega,
      eqAtF_mod (p.take 6), List.length_take, hp, show min 6 9 = 6 from rfl,
      show (2 : ℕ) ^ 6 = 64 from rfl,
      show (64 * ((j / 64) / 5) + j % 64) % 64 = j % 64 by omega]
  rw [hgetZ, hgetL, hpt]
  ring

theorem map_b5Of (wx : ℕ → FE2) (fin : FE2) (b4 : List FE2) :
    (b5Of wx fin b4).map FE2.toE2 =
      b5Of (fun x => FE2.toE2 (wx x)) (FE2.toE2 fin) (b4.map FE2.toE2) := by
  simp only [b5Of, chi5Const0, chi5Coeff0, List.map_cons, List.map_nil,
    toE2_add', toE2_mul', FE2.toE2_inv, toE2_getD, toE2_one']

theorem toE2_chiSum5 (wx : ℕ → FE2) (b : List FE2) :
    FE2.toE2 (chiSum5 wx b) = chiSum5 (fun x => FE2.toE2 (wx x)) (b.map FE2.toE2) := by
  simp only [chiSum5, chi5, ← coe_tE, map_sum, map_mul, map_add, map_one, map_getD]

theorem toE2_poly5Val (b : List FE2) (beta : FE2) :
    FE2.toE2 (poly5Val b beta) = poly5Val (b.map FE2.toE2) (FE2.toE2 beta) := by
  simp only [poly5Val, toE2_add', toE2_mul', toE2_getD]

/-! ## Fast 5-column tail and 3 layers (`FE2`) -/

def fLayerTailMulti5 (wx : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 4) fun b4 =>
  let b := b5Of wx lv.2 b4
  VF.guard (decide (chiSum5 wx b = lv.2)) <|
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure ⟨poly5Val b beta, [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA5 (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

theorem tw_layerTailMulti5 (wx : ℕ → FE2) (wxE : ℕ → E2) (hwx : ∀ k < 5, wxE k = FE2.toE2 (wx k))
    (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) :
    TwinF LClaim.dec (layerTailB5 wxE (point.map FE2.toE2) (scD lv)) (fLayerTailMulti5 wx point lv) := by
  unfold layerTailB5 fLayerTailMulti5
  refine tw_bind (tw_e2Reads 4) fun b4 => ?_
  have hb : b5Of wxE (scD lv).2 (b4.map FE2.toE2) = (b5Of wx lv.2 b4).map FE2.toE2 := by
    rw [map_b5Of]
    simp only [b5Of, chi5Const0, chi5Coeff0, scD,
      hwx 0 (by decide), hwx 1 (by decide), hwx 2 (by decide), hwx 3 (by decide), hwx 4 (by decide)]
  have hchi : chiSum5 wxE (b5Of wxE (scD lv).2 (b4.map FE2.toE2)) =
      FE2.toE2 (chiSum5 wx (b5Of wx lv.2 b4)) := by
    rw [hb, toE2_chiSum5]
    unfold chiSum5
    refine Finset.sum_congr rfl fun k hk => by rw [hwx k (Finset.mem_range.1 hk)]
  dsimp only
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC4) fun beta => tw_pure ?_)
  · rw [hchi]
    exact toE2_eq_iff _ _
  · have hl : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, List.map_nil] at hb ⊢
    rw [hb, ← toE2_poly5Val, z6_eq (by omega), batchWF5_outer _ hl, map_laneWA5,
      ← coe_tE, map_eqKernelAF, map_eqKernelAF, List.map_take, List.map_drop]

/-- Fast Layer 0 (`step = 0`, 9-round `(z, y)` Gruen). -/
def fLayer0Multi (h : ℕ) (rx ry : List FE2) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 0 c.point c.W.rc)) fun vp =>
  VF.bind (fPackRoundsN gC3 (rhoPowFE2 ++ ry) (vp.1 * cPowInvFE2)) fun lv =>
  fLayerTailMulti5 (eqAtF rx) vp.2 (lv.2, lv.1)

theorem tw_packRoundsNL (g : ℕ) : ∀ (rs : List FE2) (value : FE2),
    TwinP (fun r => r.2.length = rs.length) pkD
      (Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (FE2.toE2 value)) (fPackRoundsN g rs value)
  | [], _ => twP_pure rfl rfl
  | r :: rs, value =>
    tw_bindG (f := fun msg => e2Sample g >>= fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2)
        (polyEvalF msg c) >>= fun res => pure (res.1, c :: res.2))
      (tw_roundPoly 3 value (some r)) fun msg =>
      tw_bindG (f := fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (polyEvalF (msg.map FE2.toE2) c) >>=
          fun res => pure (res.1, c :: res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact twP_bind (tw_packRoundsNL g rs _) fun res hres => twP_pure rfl (by simp [hres])

theorem tw_layer0Multi (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3) (c : LClaim) :
    TwinF LClaim.dec (layer0Multi h (rx.map FE2.toE2) (ry.map FE2.toE2) c.dec) (fLayer0Multi h rx ry c) := by
  unfold layer0Multi fLayer0Multi
  have hval : c.dec.value + iotaSB h 0 c.dec = FE2.toE2 (c.value + iotaGB h 0 c.point c.W.rc) := by
    have hiota : iotaSB h 0 c.dec = iotaGB h 0 c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  have hpt : (rhoPowFE2 ++ ry).map FE2.toE2 = rhoPowF ++ ry.map FE2.toE2 := by
    rw [List.map_append, map_rhoPowFE2]
  have hmul : FE2.toE2 (vp.1 * cPowInvFE2) = (pkD vp).1 * cPowInvF := by
    rw [toE2_mul', toE2_cPowInvFE2]; rfl
  rw [← hpt, ← hmul]
  refine twP_bind (tw_packRoundsNL gC3 (rhoPowFE2 ++ ry) (vp.1 * cPowInvFE2)) fun lv hlv => ?_
  have hlen : lv.2.length = 9 := by rw [hlv, List.length_append, hry]; rfl
  exact tw_layerTailMulti5 (eqAtF rx) (eqAtF (rx.map FE2.toE2))
    (fun k _ => (toE2_eqAtF rx k).symm) vp.2 (lv.2, lv.1) hlen

/-- Fast Layers 1–2 (`step = 1, 2`, 9-round `(z, y)` plain sumcheck). -/
def fLayerMulti (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 9 none)) fun lv =>
  fLayerTailMulti5 (fun x => c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneYArr (eqKernelAF (lv.1.drop 6)) x)) vp.2 lv

theorem tw_layer6Multi (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi h step c.dec) (fLayerMulti h step c) := by
  unfold layer6Multi fLayerMulti
  have hval : c.dec.value + iotaSB h step c.dec = FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
    have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 9 vp.1) fun lv hlv => ?_
  refine tw_layerTailMulti5 _ _ (fun k hk => ?_) vp.2 lv hlv
  have hl : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
  dsimp only [scD]
  rw [WtF5_eq_weightedRefF _ _ hl hk, toE2_dot _ _ (z6_length _), z6_eq (by omega)]
  simp only [← coe_tE, map_eqKernelAF, map_laneYArr, LClaim.dec, List.map_take, List.map_drop]

def fLayersMulti (h : ℕ) (rx ry : List FE2) (c : LClaim) : VF LClaim :=
  VF.bind (fLayer0Multi h rx ry c) fun c1 =>
  VF.bind (fLayerMulti h 1 c1) fun c2 =>
  fLayerMulti h 2 c2

theorem tw_layers6Multi (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3) (c : LClaim) :
    TwinF LClaim.dec (layers6Multi h (rx.map FE2.toE2) (ry.map FE2.toE2) c.dec)
      (fLayersMulti h rx ry c) :=
  tw_bind (tw_layer0Multi h rx ry hry c) fun c1 =>
  tw_bind (tw_layer6Multi h 1 c1) fun c2 => tw_layer6Multi h 2 c2

/-! ## Fast unpacked multi-segment first claim, head, input end, and caller -/

/-- Layer-0 weights indexed by `(r_x:3, r_y:3)` in `FE2`. -/
def firstWArrXY (rx ry : List FE2) : Array FE2 :=
  ((List.range keccakBits).map fun j =>
    eqAtF rx ((j / 64) % 5) * eqAtF ry ((j / 64) / 5) * xsTab.getD (j % 64) 0).toArray

theorem firstWArrXY_dec (rx ry : List FE2) :
    (firstWArrXY rx ry).toList.map FE2.toE2 =
      firstWeightsXYF (rx.map FE2.toE2) (ry.map FE2.toE2) := by
  simp only [firstWArrXY, List.toList_toArray, List.map_map, firstWeightsXYF]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  simp only [Function.comp_apply]
  rw [xsTab_getD (Nat.mod_lt _ (by norm_num)), toE2_mul', toE2_mul', toE2_eqAtF, toE2_eqAtF]
  exact congrArg (HMul.hMul _) (toE2_algebraMap _)

def fFirstMulti (inst segment rx ry : List FE2) (committed : FE2) : LClaim :=
  ⟨committed, [], inst ++ segment, .mat (firstWArrXY rx ry)⟩

theorem fFirstMulti_dec (inst segment rx ry : List FE2) (committed : FE2) :
    (fFirstMulti inst segment rx ry committed).dec = firstClaimB (inst.map FE2.toE2)
      (segment.map FE2.toE2) (rx.map FE2.toE2) (ry.map FE2.toE2) [] (FE2.toE2 committed) := by
  simp only [fFirstMulti, LClaim.dec, WRep.dec, firstClaimB, firstWArrXY_dec, List.getD_nil,
    mul_zero, add_zero, List.map_append, List.map_nil]

def midWtMultiF (rseg rxy ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 8, eqAtF rseg m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) *
      (eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5))

theorem toE2_midWtMultiF (rseg rxy ϱ : List FE2) :
    FE2.toE2 (midWtMultiF rseg rxy ϱ) =
      midWtB (rseg.map FE2.toE2) (rxy.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF, midWtB, ← coe_tE, map_mul, map_sum, map_eqAtF, List.map_take, List.map_drop]

def fKHead6Multi (h : ℕ) (inst sl : List FE2) : VF HeadOutF :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersMulti h rx ry (fFirstMulti inst (sl.take 3) rx ry ctot)) fun claim =>
  VF.pure ⟨sl, ctot, claim, [], ctot⟩

theorem tw_kHead6Multi (h : ℕ) (inst sl : List FE2) (hsl : sl.length = 9) :
    TwinF HeadOutF.dec (kHead6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fKHead6Multi h inst sl) := by
  unfold kHead6Multi fKHead6Multi
  refine tw_bind tw_e2Read fun ctot => ?_
  have hry : (sl.drop 6).length = 3 := by simp [hsl]
  simp only [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  exact tw_bind (tw_layers6Multi h _ _ hry _) fun claim => tw_pure rfl

/-- Factored sponge-end sum: computes the 64-slice dot product once per lane (25 times instead of 200). -/
def spFastMulti {F : Type} [Field F] (eSeg eSlot w s : ℕ → F) : F :=
  ∑ l ∈ range 25, (∑ m ∈ range 8, eSeg m * eSlot (25 * m + l)) *
    (∑ z ∈ range 64, w (64 * l + z) * s z)

theorem map_spFastMulti {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eSeg eSlot w s : ℕ → F) :
    φ (spFastMulti eSeg eSlot w s) = spFastMulti (φ ∘ eSeg) (φ ∘ eSlot) (φ ∘ w) (φ ∘ s) := by
  simp only [spFastMulti, map_sum, map_mul, Function.comp_apply]

theorem spSumMulti_eq (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, spWtB rseg w ϱs z * s.getD z 0 =
      spFastMulti (eqAtF rseg) (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold spWtB spFastMulti
  have hL : ∑ z ∈ range 64, (∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) *
        w.getD (64 * l + z) 0) * s.getD z 0 =
      ∑ l ∈ range 25, ∑ m ∈ range 8, ∑ z ∈ range 64,
        eqAtF rseg m * eqAtF ϱs (25 * m + l) * (w.getD (64 * l + z) 0 * s.getD z 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

def spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastMulti (eqAtF (c.point.drop h)) (eqAtF ϱ) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumMultiF h c ϱ s) = ∑ z ∈ range 64, spWtB (c.dec.point.drop h) c.dec.weights
      (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumMulti_eq]
  simp only [spSumMultiF]
  rw [← coe_tE, map_spFastMulti]
  simp only [coe_tE]
  congr 1
  all_goals funext i; simp [Function.comp, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec]

/-- The coefficient of the omitted slice uses only the first weight of each lane. -/
def spDenF (h : ℕ) (c : KClaimF) (slot : List FE2) : FE2 :=
  ∑ m ∈ range 8, eqAtF (c.point.drop h) m *
    ∑ l ∈ range 25, eqAtF slot (25 * m + l) * c.weights.getD (64 * l) 0

theorem toE2_spDenF (h : ℕ) (c : KClaimF) (slot : List FE2) :
    FE2.toE2 (spDenF h c slot) =
      spWtB (c.dec.point.drop h) c.dec.weights (slot.map FE2.toE2) 0 := by
  simp only [spDenF, spWtB, ← coe_tE, map_sum, map_mul]
  simp only [coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, KClaimF.dec, Nat.add_zero]

def inputSlicesF (h : ℕ) (c : KClaimF) (slot : List FE2) (value : FE2) (tail : List FE2) : List FE2 :=
  ((value + spSumMultiF h c slot (0 :: tail)) * (spDenF h c slot)⁻¹) :: tail

theorem map_inputSlicesF (h : ℕ) (c : KClaimF) (slot : List FE2) (value : FE2) (tail : List FE2) :
    (inputSlicesF h c slot value tail).map FE2.toE2 =
      inputSlicesB h c.dec (slot.map FE2.toE2) (FE2.toE2 value) (tail.map FE2.toE2) := by
  simp only [inputSlicesF, inputSlicesB, List.map_cons, toE2_add', toE2_mul', FE2.toE2_inv,
    toE2_spSumMultiF, toE2_spDenF, toE2_zero']

def fSpongeEnd6Multi (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 63) fun tail =>
  let s := inputSlicesF h c lv.1 lv.2 tail
  VF.guard (decide (spSumMultiF h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem tw_spongeEnd6Multi (h : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6Multi h c.dec) (fSpongeEnd6Multi h c) := by
  rw [spongeEnd6Multi]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 63) fun tail => ?_
  dsimp only [scD]
  rw [← map_inputSlicesF]
  generalize inputSlicesF h c lv.1 lv.2 tail = s
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumMultiF h c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, KClaimF.dec, List.map_append, List.map_take]

def fSpongeCore6Multi (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Multi h inst sl) fun hd =>
  VF.bind (fSpongeEnd6Multi h (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCore6Multi (h : ℕ) (inst sl : List FE2) (hsl : sl.length = 9) :
    TwinF coreD (spongeCore6Multi h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fSpongeCore6Multi h inst sl) := by
  unfold spongeCore6Multi fSpongeCore6Multi
  refine tw_bind (tw_kHead6Multi _ _ _ hsl) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi _ _) fun en => tw_pure rfl

theorem tw_dDrawsL : ∀ n, TwinP (fun l => l.length = n) (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => twP_pure rfl rfl
  | n + 1 => tw_bindG (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      twP_bind (tw_dDrawsL n) fun xs hxs => twP_pure rfl (by simp [hxs])

theorem tw_gPointL (g n : ℕ) :
    TwinP (fun l => l.length = n + 1) (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bindG (tw_e2Sample g) fun c => twP_bind (tw_dDrawsL n) fun cs hcs => twP_pure rfl (by simp [hcs])

def fSpCaller6Multi (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6Multi h r sl) fun res => VF.pure (r, sl.drop 3, res)

theorem tw_spCaller6Multi (h : ℕ) : TwinF spD (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  exact tw_bind (tw_e2Samples _ _) fun r => twP_bind (tw_gPointL _ _) fun sl hsl =>
    tw_bind (tw_spongeCore6Multi _ _ _ hsl) fun res =>
      tw_pure (by simp only [spD, List.map_drop])

/-! ## `m2B`-accelerated twins (deployed `V_16` path) -/

/-- Precomputed `eqKernelAFB` lookup when `ρ.length = n`, fallback to `eqAtFB` otherwise. -/
def eqTabB (n : ℕ) (ρ : List FE2) : ℕ → FE2 :=
  if ρ.length = n then
    let a := eqKernelAFB ρ
    fun i => a.getD i 0
  else eqAtFB ρ

theorem eqTabB_eq {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : eqTabB n ρ i = eqAtF ρ i := by
  unfold eqTabB
  split_ifs with h
  · dsimp only
    rw [eqKernelAFB_eq, arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, h, ite_eq_left hi]
  · exact eqAtFB_eq ρ i

@[specialize] def sumRangeBGo (f : ℕ → FE2) : ℕ → FE2 → FE2
  | 0, acc => acc
  | n + 1, acc => sumRangeBGo f n (acc + f n)

@[inline] def sumRangeB (n : ℕ) (f : ℕ → FE2) : FE2 :=
  sumRangeBGo f n 0

theorem sumRangeBGo_eq (f : ℕ → FE2) : ∀ (n : ℕ) (acc : FE2),
    sumRangeBGo f n acc = acc + ∑ i ∈ range n, f i
  | 0, acc => by simp [sumRangeBGo]
  | n + 1, acc => by
    rw [sumRangeBGo, sumRangeBGo_eq f n (acc + f n), Finset.sum_range_succ, add_assoc, add_comm (f n)]

theorem sumRangeB_eq (n : ℕ) (f : ℕ → FE2) :
    sumRangeB n f = ∑ i ∈ range n, f i := by
  rw [sumRangeB, sumRangeBGo_eq, zero_add]

/-- The table of `eqTabB n ρ` on `[0, 2^n)`, built once. -/
def eqArrB (n : ℕ) (ρ : List FE2) : Array FE2 :=
  if ρ.length = n then eqKernelAFB ρ else (Array.range (2 ^ n)).map (eqAtFB ρ)

theorem eqArrB_getD {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : (eqArrB n ρ).getD i 0 = eqAtF ρ i := by
  rw [← eqTabB_eq ρ hi]
  unfold eqArrB eqTabB
  split_ifs
  · rfl
  · simp [Array.getD_eq_getD_getElem?, hi]

/-- `laneWA5` on `m2B`. -/
def laneWA5B (eY : Array FE2) (beta : FE2) : Array FE2 :=
  let b2 := m2B beta beta
  let b3 := m2B beta b2
  let b4 := m2B beta b3
  let bp : Array FE2 := #[1, beta, b2, b3, b4]
  (Array.range 25).map fun l => m2B (eY.getD (l / 5) 0) (bp.getD (l % 5) 0)

theorem laneWA5B_eq : laneWA5B = laneWA5 := by
  funext eY beta
  simp only [laneWA5B, laneWA5, m2B_mul]

/-- 5-column `WRep.dot` sharing `corrTabF` once per layer. -/
def dot5B (W : WRep) (q : List FE2) (eqZ eY : Array FE2) : Array FE2 :=
  match W with
  | .mat w => (Array.range 5).map fun x => weightedRefFB eqZ (laneYArr eY x) w.toList
  | .tro pA _ ℓ _ _ =>
    let cA := corrAFB (corrTabF q pA)
    (Array.range 5).map fun x => weightedCFB cA (laneYArr eY x) ℓ

theorem dot5B_getD (W : WRep) (q : List FE2) (eqZ eY : Array FE2) {x : ℕ} (hx : x < 5) :
    (dot5B W q eqZ eY).getD x 0 = W.dot q eqZ (laneYArr eY x) := by
  cases W <;> simp [dot5B, WRep.dot, weightedRefFB_eq, weightedCFB_eq, corrAFB_eq,
    Array.getD_eq_getD_getElem?, hx]

/-- `b5Of` on `m2B` from a 5-element weight array `wx`. -/
def b5OfB (wx : Array FE2) (fin : FE2) (b4 : List FE2) : List FE2 :=
  let b1 := b4.getD 0 0
  let b2 := b4.getD 1 0
  let b3 := b4.getD 2 0
  let b4v := b4.getD 3 0
  let w0 := wx.getD 0 0
  let w1 := wx.getD 1 0
  let w2 := wx.getD 2 0
  let w3 := wx.getD 3 0
  let w4 := wx.getD 4 0
  let coeff0 := w0 + m2B w3 (1 + b4v) + m2B w4 b1
  let const0 := m2B w0 (m2B (1 + b1) b2) + m2B w1 (b1 + m2B (1 + b2) b3) +
    m2B w2 (b2 + m2B (1 + b3) b4v) + m2B w3 b3 + m2B w4 (b4v + b1)
  [m2B (fin + const0) coeff0⁻¹, b1, b2, b3, b4v]

theorem b5OfB_eq (wx : Array FE2) (wxFn : ℕ → FE2) (h : ∀ k < 5, wx.getD k 0 = wxFn k)
    (fin : FE2) (b4 : List FE2) : b5OfB wx fin b4 = b5Of wxFn fin b4 := by
  simp only [b5OfB, b5Of, chi5Const0, chi5Coeff0, m2B_mul,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

/-- `chiSum5` on `m2B` from a 5-element weight array `wx`. -/
def chiSum5B (wx : Array FE2) (b : List FE2) : FE2 :=
  let b0 := b.getD 0 0
  let b1 := b.getD 1 0
  let b2 := b.getD 2 0
  let b3 := b.getD 3 0
  let b4 := b.getD 4 0
  m2B (wx.getD 0 0) (b0 + m2B (1 + b1) b2) +
  m2B (wx.getD 1 0) (b1 + m2B (1 + b2) b3) +
  m2B (wx.getD 2 0) (b2 + m2B (1 + b3) b4) +
  m2B (wx.getD 3 0) (b3 + m2B (1 + b4) b0) +
  m2B (wx.getD 4 0) (b4 + m2B (1 + b0) b1)

theorem chiSum5B_eq (wx : Array FE2) (wxFn : ℕ → FE2) (h : ∀ k < 5, wx.getD k 0 = wxFn k)
    (b : List FE2) : chiSum5B wx b = chiSum5 wxFn b := by
  simp only [chiSum5B, chiSum5, chi5, m2B_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

/-- `poly5Val` on `m2B`. -/
def poly5ValB (b : List FE2) (beta : FE2) : FE2 :=
  b.getD 0 0 + m2B beta (b.getD 1 0 + m2B beta (b.getD 2 0 + m2B beta (b.getD 3 0 + m2B beta (b.getD 4 0))))

theorem poly5ValB_eq : poly5ValB = poly5Val := by
  funext b beta; simp only [poly5ValB, poly5Val, m2B_mul]

/-- `fLayerTailMulti5` on `m2B`. -/
def fLayerTailMulti5B (wx : Array FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 4) fun b4 =>
  let b := b5OfB wx lv.2 b4
  VF.guard (decide (chiSum5B wx b = lv.2)) <|
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure ⟨poly5ValB b beta, [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWA5B (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailMulti5B_eq (wx : Array FE2) (wxFn : ℕ → FE2) (h : ∀ k < 5, wx.getD k 0 = wxFn k)
    (point : List FE2) (lv : List FE2 × FE2) :
    fLayerTailMulti5B wx point lv = fLayerTailMulti5 wxFn point lv := by
  unfold fLayerTailMulti5B fLayerTailMulti5
  congr 1; funext b4
  dsimp only
  rw [b5OfB_eq wx wxFn h, chiSum5B_eq wx wxFn h]
  simp only [poly5ValB_eq, eqKernelAFB_eq, laneWA5B_eq]

def fLayer0MultiB (h : ℕ) (rx ry : List FE2) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 0 c.point c.W.rc)) fun vp =>
  VF.bind (fPackRoundsN gC3 (rhoPowFE2 ++ ry) (m2B vp.1 cPowInvFE2)) fun lv =>
  fLayerTailMulti5B (eqArrB 3 rx) vp.2 (lv.2, lv.1)

theorem fLayer0MultiB_eq : fLayer0MultiB = fLayer0Multi := by
  funext h rx ry c
  unfold fLayer0MultiB fLayer0Multi
  simp only [m2B_mul]
  congr 1; funext vp; congr 1; funext lv
  exact fLayerTailMulti5B_eq (eqArrB 3 rx) (eqAtF rx) (fun k hk => eqArrB_getD rx (by omega)) _ _

def fLayerMultiB (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 9 none)) fun lv =>
  let zEq := eqKernelAFB (z6 lv.1)
  let eY := eqKernelAFB (lv.1.drop 6)
  fLayerTailMulti5B (dot5B c.W (z6 lv.1) zEq eY) vp.2 lv

theorem fLayerMultiB_eq : fLayerMultiB = fLayerMulti := by
  funext h step c
  unfold fLayerMultiB fLayerMulti
  simp only [fSumcheckB_eq]
  congr 1; funext vp; congr 1; funext lv
  simp only [eqKernelAFB_eq]
  exact fLayerTailMulti5B_eq _ _ (fun k hk => dot5B_getD c.W _ _ _ hk) _ _

def fLayersMultiB (h : ℕ) (rx ry : List FE2) (c : LClaim) : VF LClaim :=
  VF.bind (fLayer0MultiB h rx ry c) fun c1 =>
  VF.bind (fLayerMultiB h 1 c1) fun c2 =>
  fLayerMultiB h 2 c2

theorem fLayersMultiB_eq : fLayersMultiB = fLayersMulti := by
  funext h rx ry c
  simp only [fLayersMultiB, fLayersMulti, fLayer0MultiB_eq, fLayerMultiB_eq]

def firstWArrXYB (rx ry : List FE2) : Array FE2 :=
  let ex := eqArrB 3 rx
  let ey := eqArrB 3 ry
  ((List.range keccakBits).map fun j =>
    m2B (m2B (ex.getD ((j / 64) % 5) 0) (ey.getD ((j / 64) / 5) 0)) (xsTab.getD (j % 64) 0)).toArray

theorem firstWArrXYB_eq (rx ry : List FE2) : firstWArrXYB rx ry = firstWArrXY rx ry := by
  unfold firstWArrXYB firstWArrXY
  dsimp only
  refine congrArg List.toArray (List.map_congr_left fun j hj => ?_)
  have hj' : j < 1600 := by simpa [keccakBits] using hj
  rw [m2B_mul, m2B_mul, eqArrB_getD rx (by omega), eqArrB_getD ry (by omega)]

def fFirstMultiB (inst segment rx ry : List FE2) (committed : FE2) : LClaim :=
  ⟨committed, [], inst ++ segment, .mat (firstWArrXYB rx ry)⟩

theorem fFirstMultiB_eq (inst segment rx ry : List FE2) (committed : FE2) :
    fFirstMultiB inst segment rx ry committed = fFirstMulti inst segment rx ry committed := by
  simp only [fFirstMultiB, fFirstMulti, firstWArrXYB_eq]

/-- `midWtMultiFB` on prebuilt tables (8 segments, `aX` × `aY` for 25 lanes). -/
def midWtArrB (aSeg aX aY aSlot : Array FE2) : FE2 :=
  let aLane : Array FE2 := (Array.range 25).map fun l => m2B (aX.getD (l % 5) 0) (aY.getD (l / 5) 0)
  sumRangeB 8 fun m => m2B (aSeg.getD m 0) (sumRangeB 25 fun l => m2B (aSlot.getD (25 * (m + 1) + l) 0) (aLane.getD l 0))

def midWtMultiFB (rseg rxy ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 3 (rxy.take 3)) (eqArrB 3 (rxy.drop 3)) (eqArrB 8 ϱ)

theorem midWtMultiFB_eq (rseg rxy ϱ : List FE2) :
    midWtMultiFB rseg rxy ϱ = midWtMultiF rseg rxy ϱ := by
  simp only [midWtMultiFB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_eq_left hl', Option.map_some, Option.getD_some,
    eqArrB_getD (rxy.take 3) (by omega), eqArrB_getD (rxy.drop 3) (by omega)]

/-- `b1-mid`: claim 2's middle weight at a 9-coordinate slot point on prebuilt tables (`2^9` slots). -/
def midWt9FB (rseg rxy ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 3 (rxy.take 3)) (eqArrB 3 (rxy.drop 3)) (eqArrB 9 ϱ)

theorem midWt9FB_eq (rseg rxy ϱ : List FE2) :
    midWt9FB rseg rxy ϱ = midWtMultiF rseg rxy ϱ := by
  simp only [midWt9FB, midWtArrB, midWtMultiF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_eq_left hl', Option.map_some, Option.getD_some,
    eqArrB_getD (rxy.take 3) (by omega), eqArrB_getD (rxy.drop 3) (by omega)]

def fKHead6MultiB (h : ℕ) (inst sl : List FE2) : VF HeadOutF :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersMultiB h rx ry (fFirstMultiB inst (sl.take 3) rx ry ctot)) fun claim =>
  VF.pure ⟨sl, ctot, claim, [], ctot⟩

theorem fKHead6MultiB_eq : fKHead6MultiB = fKHead6Multi := by
  funext h inst sl
  simp only [fKHead6MultiB, fKHead6Multi, fLayersMultiB_eq, fFirstMultiB_eq]

/-- Accumulate each lane in six words and reduce once at the end. -/
@[inline] def spDotB (w s : ℕ → FE2) (l : ℕ) : FE2 :=
  sumU (fun z => m2U (w (64 * l + z)) (s z)) 0 64

theorem spDotB_eq (w s : ℕ → FE2) (l : ℕ) :
    spDotB w s l = ∑ z ∈ range 64, w (64 * l + z) * s z := by
  simp only [spDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_m2U_eq]
  rw [← sumF_eq_sum, sumF_map_range]

def spFastMultiB (eSeg eSlot w s : ℕ → FE2) : FE2 :=
  sumRangeB 25 fun l => m2B (sumRangeB 8 fun m => m2B (eSeg m) (eSlot (25 * m + l)))
    (spDotB w s l)

theorem spFastMultiB_eq (eSeg eSlot w s : ℕ → FE2) :
    spFastMultiB eSeg eSlot w s = spFastMulti eSeg eSlot w s := by
  simp only [spFastMultiB, spFastMulti, spDotB_eq, sumRangeB_eq, m2B_mul]

/-- `spFastMultiB` on prebuilt tables. -/
def spArrB (aSeg aSlot : Array FE2) (wt : Array FE2) (sA : Array FE2) : FE2 :=
  spFastMultiB (fun m => aSeg.getD m 0) (fun i => aSlot.getD i 0) (fun i => wt.getD i 0) (fun i => sA.getD i 0)

def spSumMultiFB (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  spArrB (eqArrB 3 (c.point.drop h)) (eqArrB 8 ϱ) c.weights s.toArray

theorem spSumMultiFB_eq : spSumMultiFB = spSumMultiF := by
  funext h c ϱ s
  simp only [spSumMultiFB, spArrB, spSumMultiF, spFastMultiB_eq, spFastMulti]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD _ (by omega), eqArrB_getD _ (by omega)]

def spDenFB (h : ℕ) (c : KClaimF) (slot : List FE2) : FE2 :=
  let seg := eqArrB 3 (c.point.drop h)
  let slots := eqArrB 8 slot
  sumRangeB 8 fun m => m2B (seg.getD m 0)
    (sumRangeB 25 fun l => m2B (slots.getD (25 * m + l) 0) (c.weights.getD (64 * l) 0))

theorem spDenFB_eq : spDenFB = spDenF := by
  funext h c slot
  simp only [spDenFB, spDenF, sumRangeB_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD _ (by omega)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD _ (by omega)]

def fSpongeEnd6MultiB (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 63) fun tail =>
  let s := ((lv.2 + spSumMultiFB h c lv.1 (0 :: tail)) * (spDenFB h c lv.1)⁻¹) :: tail
  VF.guard (decide (spSumMultiFB h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem fSpongeEnd6MultiB_eq : fSpongeEnd6MultiB = fSpongeEnd6Multi := by
  funext h c
  simp only [fSpongeEnd6MultiB, fSpongeEnd6Multi, inputSlicesF, spDenFB_eq, spSumMultiFB_eq, fSumcheckB_eq]
  rfl

def fSpongeCore6MultiB (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6MultiB h inst sl) fun hd =>
  VF.bind (fSpongeEnd6MultiB h (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCore6MultiB_eq : fSpongeCore6MultiB = fSpongeCore6Multi := by
  funext h inst sl
  simp only [fSpongeCore6MultiB, fSpongeCore6Multi, fKHead6MultiB_eq, fSpongeEnd6MultiB_eq, toKFB_eq]

def fSpCaller6MultiB (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6MultiB h r sl) fun res => VF.pure (r, sl.drop 3, res)

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fSpongeCore6MultiB_eq]

end Lvm6.VBMulti
