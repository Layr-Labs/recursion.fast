-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller with the typed sumchecks riding (`spCaller6MultiR`, `rf7`): Layer-0 9-round `(z, y)` Gruen, Layers 1–2
-- 9-round `(z, y)` with the zerocheck and the wiring added to their rounds, the eight slot rounds with the wiring.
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

/-! ## Fast 5-column tail and layer 0 (`FE2`) -/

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

/-! ## The input end (`rf6`): eight slot rounds, then the bit-linear claim -/

/-- `EndOutB` in the word field. -/
structure EndOutBF where
  pt : List FE2
  rs : List FE2
  w : Array FE2
  v : FE2

/-- Its value in `E2`. -/
def EndOutBF.dec (o : EndOutBF) : EndOutB :=
  ⟨o.pt.map FE2.toE2, o.rs.map FE2.toE2, o.w.toList.map FE2.toE2, FE2.toE2 o.v⟩

/-- The decoding of the multi-segment sponge core's value. -/
def coreDB (r : HeadOutF × EndOutBF) : Lvm6.K.HeadOut × EndOutB := (r.1.dec, r.2.dec)

/-- The decoding of the multi-segment sponge caller's value. -/
def spDB (r : List FE2 × List FE2 × (HeadOutF × EndOutBF)) : SpOutB :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreDB r.2.2)

/-- `spOmB` in the word field: the 64 weights `ω_z = spWtB r_seg w σ z` of the bit claim. -/
def spOmF (h : ℕ) (c : KClaimF) (slot : List FE2) : List FE2 :=
  (List.range 64).map fun z => ∑ m ∈ range 8, eqAtF (c.point.drop h) m *
    ∑ l ∈ range 25, eqAtF slot (25 * m + l) * c.weights.getD (64 * l + z) 0

theorem map_spOmF (h : ℕ) (c : KClaimF) (slot : List FE2) :
    (spOmF h c slot).map FE2.toE2 = spOmB h c.dec (slot.map FE2.toE2) := by
  simp only [spOmF, spOmB, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, spWtB, ← coe_tE, map_sum, map_mul]
  simp only [coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, KClaimF.dec]

theorem tw_dDrawsL : ∀ n, TwinP (fun l => l.length = n) (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => twP_pure rfl rfl
  | n + 1 => tw_bindG (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      twP_bind (tw_dDrawsL n) fun xs hxs => twP_pure rfl (by simp [hxs])

theorem tw_gPointL (g n : ℕ) :
    TwinP (fun l => l.length = n + 1) (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bindG (tw_e2Sample g) fun c => twP_bind (tw_dDrawsL n) fun cs hcs => twP_pure rfl (by simp [hcs])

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

/-- `dot5B` scaled by `e` (`noslot-a1`: layer 2's tail after its plain instance rounds). -/
def dot5SB (e : FE2) (W : WRep) (q : List FE2) (eqZ eY : Array FE2) : Array FE2 :=
  (dot5B W q eqZ eY).map (m2B e)

theorem dot5SB_getD (e : FE2) (W : WRep) (q : List FE2) (eqZ eY : Array FE2) {x : ℕ} (hx : x < 5) :
    (dot5SB e W q eqZ eY).getD x 0 = e * W.dot q eqZ (laneYArr eY x) := by
  cases W <;> simp [dot5SB, dot5B, WRep.dot, weightedRefFB_eq, weightedCFB_eq, corrAFB_eq,
    Array.getD_eq_getD_getElem?, hx, m2B_mul]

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

/-- The 25 lane coefficients `A_l = Σ_m eq(r_seg, m)·eq(σ, 25m + l)` of the bit claim's weights. -/
def spLaneB (aSeg aSlot : Array FE2) : Array FE2 :=
  Array.ofFn (n := 25) fun l => sumRangeB 8 fun m => m2B (aSeg.getD m 0) (aSlot.getD (25 * m + l.1) 0)

/-- `ω_z = Σ_l A_l·w[64l + z]`, accumulated unreduced. -/
@[inline] def spOmDotB (aL wt : Array FE2) (z : ℕ) : FE2 :=
  sumU (fun l => m2U (aL.getD l 0) (wt.getD (64 * l + z) 0)) 0 25

/-- `spOmF` on prebuilt tables: 200 products for the lane coefficients, 1,600 unreduced for the 64 weights. -/
def spOmFB (h : ℕ) (c : KClaimF) (slot : List FE2) : List FE2 :=
  let aL := spLaneB (eqArrB 3 (c.point.drop h)) (eqArrB 8 slot)
  (List.range 64).map fun z => spOmDotB aL c.weights z

private theorem getD_ofFn25 (f : Fin 25 → FE2) (l : ℕ) (hl : l < 25) :
    (Array.ofFn f).getD l 0 = f ⟨l, hl⟩ := by
  simp [Array.getD_eq_getD_getElem?, hl]

theorem spOmFB_eq : spOmFB = spOmF := by
  funext h c slot
  simp only [spOmFB, spOmF]
  refine List.map_congr_left fun z _ => ?_
  simp only [spOmDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_m2U_eq]
  rw [← sumF_eq_sum, sumF_map_range]
  have hA : ∀ l ∈ range 25, (spLaneB (eqArrB 3 (c.point.drop h)) (eqArrB 8 slot)).getD l 0 *
        c.weights.getD (64 * l + z) 0 =
      ∑ m ∈ range 8, eqAtF (c.point.drop h) m * (eqAtF slot (25 * m + l) * c.weights.getD (64 * l + z) 0) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [spLaneB, getD_ofFn25 _ l hl', sumRangeB_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [m2B_mul, eqArrB_getD _ (by omega), eqArrB_getD _ (by omega), mul_assoc]
  rw [Finset.sum_congr rfl hA, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

/-! ## `rf7`: the layers and the input end with the typed rounds riding (`layer1R`, `layer2R`, `spongeEndR`) -/

theorem vfBindCongr {α β : Type} (m : VF α) {f g : α → VF β} (h : ∀ a, f a = g a) :
    VF.bind m f = VF.bind m g := congrArg (VF.bind m) (funext h)

private theorem eqEvalF_consR {F : Type} [Field F] (a b : F) (x y : List F) :
    eqEvalF (a :: x) (b :: y) = (1 + a + b) * eqEvalF x y := by
  unfold eqEvalF
  rw [List.zipWith_cons_cons, ← List.prod_eq_foldl, ← List.prod_eq_foldl, List.prod_cons]

theorem map_eqEvalF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') :
    ∀ (a b : List F), φ (eqEvalF a b) = eqEvalF (a.map φ) (b.map φ)
  | [], _ => by simp [eqEvalF]
  | _ :: _, [] => by simp [eqEvalF]
  | x :: a, y :: b => by
    rw [List.map_cons, List.map_cons, eqEvalF_consR, eqEvalF_consR, map_mul, map_add, map_add, map_one,
      map_eqEvalF φ a b]

theorem toE2_eqEvalF (a b : List FE2) :
    FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) := map_eqEvalF tE a b

/-- The plain sumcheck from a claim given in `E2`. -/
theorem tw_sumcheckPlainLE (g count n : ℕ) (claim : FE2) (claimE : E2) (hc : claimE = FE2.toE2 claim) :
    TwinP (fun r => r.1.length = n) scD (sumcheckE2 g claimE count (List.replicate n none))
      (fSumcheck g claim count (List.replicate n none)) := hc ▸ tw_sumcheckPlainL g count n claim

/-- The pack rounds from a value given in `E2`. -/
theorem tw_packRoundsNE (g : ℕ) (rs : List FE2) (value : FE2) (valueE : E2) (hv : valueE = FE2.toE2 value) :
    TwinF pkD (Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) valueE) (fPackRoundsN g rs value) :=
  hv ▸ tw_packRoundsN g rs value

/-- `Ride.RideOut` in the word field. -/
structure RideOutF where
  /-- `x* = r_x ‖ t_x`. -/
  xpt : List FE2
  γ : FE2
  /-- `r_y`. -/
  ry : List FE2
  /-- The wiring's end value. -/
  wfin : FE2

/-- Its value in `E2`. -/
def RideOutF.dec (o : RideOutF) : Lvm6.Ride.RideOut :=
  ⟨o.xpt.map FE2.toE2, FE2.toE2 o.γ, o.ry.map FE2.toE2, FE2.toE2 o.wfin⟩

/-- The decoding of a rider-crossed tail's value: the next claim and the carry. -/
def tailRD (r : LClaim × FE2) : KClaim E2 × E2 := (r.1.dec, FE2.toE2 r.2)

/-- Fast `layerTailR`: `E(5)`, `β`; the next claim and the rider's carry. -/
def fLayerTailR (wx : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × FE2) :=
  VF.bind (fE2Reads 5) fun b =>
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure (⟨poly5Val b beta, [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA5 (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩,
    lv.2 + chiSum5 wx b)

theorem tw_layerTailR (wx : ℕ → FE2) (wxE : ℕ → E2) (hwx : ∀ k < 5, wxE k = FE2.toE2 (wx k))
    (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) (pointE : List E2) (lvE : List E2 × E2)
    (hp : pointE = point.map FE2.toE2) (hlvE : lvE = scD lv) :
    TwinF tailRD (layerTailR wxE pointE lvE) (fLayerTailR wx point lv) := by
  subst hp hlvE
  unfold layerTailR fLayerTailR
  refine tw_bind (tw_e2Reads 5) fun b => tw_bind (tw_e2Sample gC4) fun beta => tw_pure ?_
  have hchi : chiSum5 wxE (b.map FE2.toE2) = FE2.toE2 (chiSum5 wx b) := by
    rw [toE2_chiSum5]
    unfold chiSum5
    exact Finset.sum_congr rfl fun k hk => by rw [hwx k (Finset.mem_range.1 hk)]
  have hl : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
  simp only [tailRD, LClaim.dec, WRep.dec, scD, List.map_nil, toE2_add']
  rw [hchi, ← toE2_poly5Val, z6_eq (by omega), batchWF5_outer _ hl, map_laneWA5,
    ← coe_tE, map_eqKernelAF, map_eqKernelAF, List.map_take, List.map_drop]

/-- Fast `layerTailRW` (`noslot-a1b`): `E(4)`, `w_fin`, `b_0` derived, the check, `β`; the next claim and `w_fin`. -/
def fLayerTailRW (wx : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) (m : FE2) : VF (LClaim × FE2) :=
  VF.bind (fE2Reads 4) fun b4 =>
  VF.bind fReadF fun wfin =>
  let b := b5Of wx (lv.2 + m * wfin) b4
  VF.guard (decide (chiSum5 wx b = lv.2 + m * wfin)) <|
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure (⟨poly5Val b beta, [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA5 (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩, wfin)

theorem tw_layerTailRW (wx : ℕ → FE2) (wxE : ℕ → E2) (hwx : ∀ k < 5, wxE k = FE2.toE2 (wx k))
    (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) (m : FE2) (mE : E2) (hm : mE = FE2.toE2 m)
    (pointE : List E2) (lvE : List E2 × E2) (hp : pointE = point.map FE2.toE2) (hlvE : lvE = scD lv) :
    TwinF tailRD (layerTailRW wxE pointE lvE mE) (fLayerTailRW wx point lv m) := by
  subst hp hlvE hm
  unfold layerTailRW fLayerTailRW
  refine tw_bind (tw_e2Reads 4) fun b4 => tw_bind tw_e2Read fun wfin => ?_
  have hfin : (scD lv).2 + FE2.toE2 m * FE2.toE2 wfin = FE2.toE2 (lv.2 + m * wfin) := by
    simp only [scD, toE2_add', toE2_mul']
  have hb : b5Of wxE ((scD lv).2 + FE2.toE2 m * FE2.toE2 wfin) (b4.map FE2.toE2) =
      (b5Of wx (lv.2 + m * wfin) b4).map FE2.toE2 := by
    rw [hfin, map_b5Of]
    simp only [b5Of, chi5Const0, chi5Coeff0,
      hwx 0 (by decide), hwx 1 (by decide), hwx 2 (by decide), hwx 3 (by decide), hwx 4 (by decide)]
  have hchi : chiSum5 wxE (b5Of wxE ((scD lv).2 + FE2.toE2 m * FE2.toE2 wfin) (b4.map FE2.toE2)) =
      FE2.toE2 (chiSum5 wx (b5Of wx (lv.2 + m * wfin) b4)) := by
    rw [hb, toE2_chiSum5]
    unfold chiSum5
    refine Finset.sum_congr rfl fun k hk => by rw [hwx k (Finset.mem_range.1 hk)]
  dsimp only
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC4) fun beta => tw_pure ?_)
  · rw [hchi, hfin]
    exact toE2_eq_iff _ _
  · have hl : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
    simp only [tailRD, LClaim.dec, WRep.dec, scD, List.map_nil] at hb ⊢
    rw [hb, ← toE2_poly5Val, z6_eq (by omega), batchWF5_outer _ hl, map_laneWA5,
      ← coe_tE, map_eqKernelAF, map_eqKernelAF, List.map_take, List.map_drop]

/-- The decoding of `layer1R`'s value. -/
def l1RD (r : LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2) :
    KClaim E2 × (List E2 × E2 × List E2) × E2 × E2 :=
  (r.1.dec, (r.2.1.1.map FE2.toE2, FE2.toE2 r.2.1.2.1, r.2.1.2.2.map FE2.toE2), FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2)

/-- Fast `layer1R`: layer 1 with the zerocheck and the first four wiring rounds riding. -/
def fLayer1R (h : ℕ) (c : LClaim) : VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 1 c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fSumcheck gC3 (l5.2 + μ * (eqEvalF τ' l5.1 * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ * γ * abc.getD 2 0)) 4 (List.replicate 4 none)) fun l4 =>
  VF.bind (fLayerTailR (fun x => c.W.dot (z6 (l5.1 ++ l4.1)) (eqKernelAF (z6 (l5.1 ++ l4.1)))
      (laneYArr (eqKernelAF ((l5.1 ++ l4.1).drop 6)) x)) vp.2 (l5.1 ++ l4.1, l4.2)) fun t =>
  VF.pure (t.1, (vp.2 ++ l5.1, γ, l4.1), t.2, ρw)

theorem iotaVal (h step : ℕ) (c : LClaim) :
    c.dec.value + iotaSB h step c.dec = FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
  have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
  rw [hiota, toE2_add', LClaim.dec]
  congr 1
  rw [← coe_tE, map_iotaGB]
  congr 1
  funext x
  exact (toE2_rc c.W x).symm

theorem wt5_dot (c : LClaim) (p : List FE2) (hp : p.length = 9) {k : ℕ} (hk : k < 5) :
    WtF5 c.dec.weights k (p.map FE2.toE2) =
      FE2.toE2 (c.W.dot (z6 p) (eqKernelAF (z6 p)) (laneYArr (eqKernelAF (p.drop 6)) k)) := by
  have hl : (p.map FE2.toE2).length = 9 := by simp [hp]
  rw [WtF5_eq_weightedRefF _ _ hl hk, toE2_dot _ _ (z6_length _), z6_eq (by omega)]
  simp only [← coe_tE, map_eqKernelAF, map_laneYArr, LClaim.dec, List.map_take, List.map_drop]

theorem tw_layer1R (h : ℕ) (c : LClaim) :
    TwinP (fun r => r.2.1.2.2.length = 4) l1RD (layer1R h c.dec) (fLayer1R h c) := by
  unfold layer1R fLayer1R
  refine tw_bindG (tw_e2Samples gC1 5) fun τ' => tw_bindG (tw_e2Sample gC1) fun μ =>
    tw_bindG (tw_packRoundsNE gC3 c.point _ _ (iotaVal h 1 c)) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 5 vp.1) fun l5 hl5 =>
    tw_bindG (tw_e2Reads 3) fun abc =>
    tw_bindG (tw_e2Sample gC2) fun γ => tw_bindG (tw_e2Sample gC1) fun ρw => ?_
  refine twP_bind (tw_sumcheckPlainLE gC3 4 4 _ _ ?_) fun l4 hl4 => ?_
  · simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_eqEvalF, pow_two]
  have hp : (l5.1 ++ l4.1).length = 9 := by rw [List.length_append, hl5, hl4]
  refine tw_bindG (tw_layerTailR _ _ (fun k hk => ?_) vp.2 (l5.1 ++ l4.1, l4.2) hp _ _ rfl ?_) fun t =>
    twP_pure ?_ hl4
  · dsimp only [scD]
    rw [← List.map_append]
    exact wt5_dot c _ hp hk
  · simp only [scD, List.map_append]
  · simp only [l1RD, tailRD, pkD, scD, List.map_append]

/-- The decoding of `layer2R`'s value. -/
def l2RD (r : LClaim × List FE2 × FE2 × FE2) : KClaim E2 × List E2 × E2 × E2 :=
  (r.1.dec, r.2.1.map FE2.toE2, FE2.toE2 r.2.2.1, FE2.toE2 r.2.2.2)

/-- Fast `layer2R` (`noslot-a1`): layer 2 with the wiring waiting (eight equality rounds), then riding its other
eight instance rounds (plain) and its nine `(z, y)` rounds (the host scaled by `e`). -/
def fLayer2R (h : ℕ) (c : LClaim) (K1 ρw : FE2) : VF (LClaim × List FE2 × FE2 × FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 (c.point.take 8) (c.value + iotaGB h 2 c.point c.W.rc + ρ2 * K1)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 8 none)) fun l8 =>
  VF.bind (fSumcheck gC3 l8.2 4 (List.replicate 9 none)) fun lv =>
  VF.bind (fLayerTailRW (fun x => eqEvalF (c.point.drop 8) l8.1 *
      c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneYArr (eqKernelAF (lv.1.drop 6)) x)) (vp.2 ++ l8.1) lv
      (ρ2 * ρw)) fun t =>
  VF.pure (t.1, l8.1 ++ lv.1, t.2, ρ2)

theorem tw_layer2R (h : ℕ) (c : LClaim) (K1 ρw : FE2) :
    TwinP (fun r => r.2.1.length = 17) l2RD (layer2R h c.dec (FE2.toE2 K1) (FE2.toE2 ρw)) (fLayer2R h c K1 ρw) := by
  unfold layer2R fLayer2R
  have hpt : c.dec.point.take 8 = (c.point.take 8).map FE2.toE2 := by simp only [LClaim.dec, List.map_take]
  have hdr : c.dec.point.drop 8 = (c.point.drop 8).map FE2.toE2 := by simp only [LClaim.dec, List.map_drop]
  rw [hpt, hdr]
  refine tw_bindG (tw_e2Sample gC1) fun ρ2 =>
    tw_bindG (tw_packRoundsNE gC3 (c.point.take 8) _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 8 vp.1) fun l8 hl8 =>
    twP_bind (tw_sumcheckPlainL gC3 4 9 l8.2) fun lv hlv =>
    tw_bindG (tw_layerTailRW _ _ (fun k hk => ?_) (vp.2 ++ l8.1) lv hlv (ρ2 * ρw) _ (toE2_mul' _ _).symm _ _ ?_ rfl)
      fun t => twP_pure ?_ ?_
  · rw [toE2_add', toE2_mul', ← iotaVal h 2 c]
  · dsimp only [scD]
    rw [toE2_mul', toE2_eqEvalF, wt5_dot c _ hlv hk]
  · simp only [pkD, scD, List.map_append]
  · simp only [l2RD, tailRD, scD, List.map_append]
  · rw [List.length_append, hl8, hlv]

/-- The decoding of `spongeEndR`'s value. -/
def endRD (r : EndOutBF × List FE2 × FE2) : EndOutB × List E2 × E2 :=
  (r.1.dec, r.2.1.map FE2.toE2, FE2.toE2 r.2.2)

/-- `tw_guard` for any relation (as `Lvm6VTwTTy.tw_guardG`). -/
private theorem tw_guardR {α β : Type} {R : ByteArray → β → α → Prop} (c : Prop) [Decidable c] (fc : Bool)
    (hc : c ↔ fc = true) {k : VerifierProgram α} {fk : VF β} (hk : Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none

/-- Fast `spongeEndR` (`noslot-a1b`): the head's claim; `w_fin` came from layer 2's tail. -/
def fSpongeEndR (h : ℕ) (c : KClaimF) (K2 _m : FE2) : VF (EndOutBF × List FE2 × FE2) :=
  VF.pure (⟨c.point.take h, c.point.drop h, c.weights, c.value⟩, [], K2)

theorem tw_spongeEndR (h : ℕ) (c : KClaimF) (K2 m : FE2) :
    TwinP (fun r => r.2.1.length = 0) endRD (spongeEndR h c.dec (FE2.toE2 K2) (FE2.toE2 m))
      (fSpongeEndR h c K2 m) := by
  unfold spongeEndR fSpongeEndR
  exact twP_pure (by simp only [endRD, EndOutBF.dec, KClaimF.dec, List.map_take, List.map_drop, List.map_nil]) rfl

/-! ### `rf7` on `m2B` -/

/-- `eqEvalF` on `m2B`. -/
def eqEvalFB (a b : List FE2) : FE2 :=
  (List.zipWith (fun x z => 1 + x + z) a b).foldl (fun acc t => m2B acc t) 1

theorem eqEvalFB_eq : eqEvalFB = eqEvalF := by
  funext a b
  simp only [eqEvalFB, eqEvalF, m2B_mul]

/-- `fLayerTailR` on `m2B` from a 5-element weight array. -/
def fLayerTailRB (wx : Array FE2) (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × FE2) :=
  VF.bind (fE2Reads 5) fun b =>
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure (⟨poly5ValB b beta, [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWA5B (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩, lv.2 + chiSum5B wx b)

theorem fLayerTailRB_eq (wx : Array FE2) (wxFn : ℕ → FE2) (h : ∀ k < 5, wx.getD k 0 = wxFn k)
    (point : List FE2) (lv : List FE2 × FE2) :
    fLayerTailRB wx point lv = fLayerTailR wxFn point lv := by
  unfold fLayerTailRB fLayerTailR
  refine vfBindCongr _ fun b => ?_
  rw [chiSum5B_eq wx wxFn h]
  simp only [poly5ValB_eq, eqKernelAFB_eq, laneWA5B_eq]

def fLayerTailRWB (wx : Array FE2) (point : List FE2) (lv : List FE2 × FE2) (m : FE2) : VF (LClaim × FE2) :=
  VF.bind (fE2Reads 4) fun b4 =>
  VF.bind fReadF fun wfin =>
  let b := b5OfB wx (lv.2 + m2B m wfin) b4
  VF.guard (decide (chiSum5B wx b = lv.2 + m2B m wfin)) <|
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure (⟨poly5ValB b beta, [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWA5B (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩, wfin)

theorem fLayerTailRWB_eq (wx : Array FE2) (wxFn : ℕ → FE2) (h : ∀ k < 5, wx.getD k 0 = wxFn k)
    (point : List FE2) (lv : List FE2 × FE2) (m : FE2) :
    fLayerTailRWB wx point lv m = fLayerTailRW wxFn point lv m := by
  unfold fLayerTailRWB fLayerTailRW
  congr 1; funext b4
  congr 1; funext wfin
  dsimp only
  rw [m2B_mul, b5OfB_eq wx wxFn h, chiSum5B_eq wx wxFn h]
  simp only [poly5ValB_eq, eqKernelAFB_eq, laneWA5B_eq]

def fLayer1RB (h : ℕ) (c : LClaim) : VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ =>
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h 1 c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fSumcheckB gC3 (l5.2 +
      m2B μ (m2B (eqEvalFB τ' l5.1) (m2B (abc.getD 0 0) (abc.getD 1 0) + abc.getD 2 0)) +
      m2B ρw (abc.getD 0 0 + m2B γ (abc.getD 1 0) + m2B (m2B γ γ) (abc.getD 2 0))) 4
      (List.replicate 4 none)) fun l4 =>
  VF.bind (fLayerTailRB (dot5B c.W (z6 (l5.1 ++ l4.1)) (eqKernelAFB (z6 (l5.1 ++ l4.1)))
      (eqKernelAFB ((l5.1 ++ l4.1).drop 6))) vp.2 (l5.1 ++ l4.1, l4.2)) fun t =>
  VF.pure (t.1, (vp.2 ++ l5.1, γ, l4.1), t.2, ρw)

theorem fLayer1RB_eq : fLayer1RB = fLayer1R := by
  funext h c
  unfold fLayer1RB fLayer1R
  simp only [fSumcheckB_eq, m2B_mul, eqEvalFB_eq, eqKernelAFB_eq]
  refine vfBindCongr _ fun τ' => vfBindCongr _ fun μ => vfBindCongr _ fun vp => vfBindCongr _ fun l5 =>
    vfBindCongr _ fun abc => vfBindCongr _ fun γ => vfBindCongr _ fun ρw => vfBindCongr _ fun l4 => ?_
  rw [fLayerTailRB_eq _ _ (fun k hk => dot5B_getD c.W _ _ _ hk)]

def fLayer2RB (h : ℕ) (c : LClaim) (K1 ρw : FE2) : VF (LClaim × List FE2 × FE2 × FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 (c.point.take 8) (c.value + iotaGB h 2 c.point c.W.rc + m2B ρ2 K1)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 8 none)) fun l8 =>
  VF.bind (fSumcheckB gC3 l8.2 4 (List.replicate 9 none)) fun lv =>
  let e := eqEvalFB (c.point.drop 8) l8.1
  VF.bind (fLayerTailRWB (dot5SB e c.W (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (vp.2 ++ l8.1) lv (m2B ρ2 ρw)) fun t =>
  VF.pure (t.1, l8.1 ++ lv.1, t.2, ρ2)

theorem fLayer2RB_eq : fLayer2RB = fLayer2R := by
  funext h c K1 ρw
  unfold fLayer2RB fLayer2R
  simp only [fSumcheckB_eq, m2B_mul, eqKernelAFB_eq, eqEvalFB_eq]
  refine vfBindCongr _ fun ρ2 => vfBindCongr _ fun vp => vfBindCongr _ fun l8 => vfBindCongr _ fun lv => ?_
  rw [fLayerTailRWB_eq _ _ (fun k hk => dot5SB_getD _ c.W _ _ _ hk)]

def fSpongeEndRB (h : ℕ) (c : KClaimF) (K2 m : FE2) : VF (EndOutBF × List FE2 × FE2) := fSpongeEndR h c K2 m

theorem fSpongeEndRB_eq : fSpongeEndRB = fSpongeEndR := rfl

/-! ### `rf7`: the three layers, the head, the core and the caller with the riders -/

/-- Fast `layers6MultiR`: layer 0, then layers 1 and 2 with the riders. -/
def fLayersMultiR (h : ℕ) (rx ry : List FE2) (c : LClaim) :
    VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  VF.bind (fLayer0Multi h rx ry c) fun c1 =>
  VF.bind (fLayer1R h c1) fun r1 =>
  VF.bind (fLayer2R h r1.1 r1.2.2.1 r1.2.2.2) fun r2 =>
  VF.pure (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, r2.2.2.2 * r1.2.2.2)

theorem tw_layers6MultiR (h : ℕ) (rx ry : List FE2) (hry : ry.length = 3) (c : LClaim) :
    TwinP (fun r => r.2.1.2.2.length = 21) l1RD
      (layers6MultiR h (rx.map FE2.toE2) (ry.map FE2.toE2) c.dec) (fLayersMultiR h rx ry c) := by
  unfold layers6MultiR fLayersMultiR
  refine tw_bindG (tw_layer0Multi h rx ry hry c) fun c1 =>
    twP_bind (tw_layer1R h c1) fun r1 hr1 =>
    twP_bind (tw_layer2R h r1.1 r1.2.2.1 r1.2.2.2) fun r2 hr2 => twP_pure ?_ ?_
  · simp only [l1RD, l2RD, List.map_append, toE2_mul']
  · rw [List.length_append, hr1, hr2]

/-- The decoding of `kHead6MultiR`'s value. -/
def headRD (r : HeadOutF × (List FE2 × FE2 × List FE2) × FE2 × FE2) :
    Lvm6.K.HeadOut × (List E2 × E2 × List E2) × E2 × E2 :=
  (r.1.dec, (r.2.1.1.map FE2.toE2, FE2.toE2 r.2.1.2.1, r.2.1.2.2.map FE2.toE2), FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2)

/-- Fast `kHead6MultiR`. -/
def fKHead6MultiR (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersMultiR h rx ry (fFirstMulti inst (sl.take 3) rx ry ctot)) fun lr =>
  VF.pure (⟨sl, ctot, lr.1, [], ctot⟩, lr.2)

theorem tw_kHead6MultiR (h : ℕ) (inst sl : List FE2) (hsl : sl.length = 9) :
    TwinP (fun r => r.2.1.2.2.length = 21) headRD (kHead6MultiR h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fKHead6MultiR h inst sl) := by
  unfold kHead6MultiR fKHead6MultiR
  refine tw_bindG tw_e2Read fun ctot => ?_
  have hry : (sl.drop 6).length = 3 := by simp [hsl]
  simp only [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  exact twP_bind (tw_layers6MultiR h _ _ hry _) fun lr hlr => twP_pure rfl hlr

/-- The decoding of the sponge core's value with the riders' output. -/
def coreRD (r : (HeadOutF × EndOutBF) × RideOutF) : (Lvm6.K.HeadOut × EndOutB) × Lvm6.Ride.RideOut :=
  (coreDB r.1, r.2.dec)

/-- Fast `spongeCore6MultiR`. -/
def fSpongeCore6MultiR (h : ℕ) (inst sl : List FE2) : VF ((HeadOutF × EndOutBF) × RideOutF) :=
  VF.bind (fKHead6MultiR h inst sl) fun hr =>
  VF.bind (fSpongeEndR h (toKF hr.1.claim) hr.2.2.1 hr.2.2.2) fun en =>
  VF.pure ((hr.1, en.1), ⟨hr.2.1.1, hr.2.1.2.1, hr.2.1.2.2 ++ en.2.1, en.2.2⟩)

theorem tw_spongeCore6MultiR (h : ℕ) (inst sl : List FE2) (hsl : sl.length = 9) :
    TwinP (fun r => r.2.ry.length = 21) coreRD (spongeCore6MultiR h (inst.map FE2.toE2) (sl.map FE2.toE2))
      (fSpongeCore6MultiR h inst sl) := by
  unfold spongeCore6MultiR fSpongeCore6MultiR
  refine twP_bind (tw_kHead6MultiR _ _ _ hsl) fun hr hhr => ?_
  rw [show (headRD hr).1.claim = (toKF hr.1.claim).dec from (toKF_dec _).symm]
  exact twP_bind (tw_spongeEndR _ _ _ _) fun en hen =>
    twP_pure (by simp only [coreRD, coreDB, headRD, endRD, RideOutF.dec, List.map_append])
      (by show (hr.2.1.2.2 ++ en.2.1).length = 21; rw [List.length_append, hhr, hen])

/-- The decoding of the sponge caller's value with the riders' output. -/
def spRD (r : (List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) : SpOutB × Lvm6.Ride.RideOut :=
  (spDB r.1, r.2.dec)

/-- Fast `spCaller6MultiR`. -/
def fSpCaller6MultiR (h : ℕ) : VF ((List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6MultiR h r sl) fun res => VF.pure ((r, sl.drop 3, res.1), res.2)

theorem tw_spCaller6MultiR (h : ℕ) :
    TwinP (fun r => r.2.ry.length = 21) spRD (spCaller6MultiR h) (fSpCaller6MultiR h) := by
  unfold spCaller6MultiR fSpCaller6MultiR
  exact tw_bindG (tw_e2Samples _ _) fun r => twP_bind (tw_gPointL _ _) fun sl hsl =>
    twP_bind (tw_spongeCore6MultiR _ _ _ hsl) fun res hres =>
      twP_pure (by simp only [spRD, spDB, coreRD, List.map_drop]) hres

def fLayersMultiRB (h : ℕ) (rx ry : List FE2) (c : LClaim) :
    VF (LClaim × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  VF.bind (fLayer0MultiB h rx ry c) fun c1 =>
  VF.bind (fLayer1RB h c1) fun r1 =>
  VF.bind (fLayer2RB h r1.1 r1.2.2.1 r1.2.2.2) fun r2 =>
  VF.pure (r2.1, (r1.2.1.1, r1.2.1.2.1, r1.2.1.2.2 ++ r2.2.1), r2.2.2.1, m2B r2.2.2.2 r1.2.2.2)

theorem fLayersMultiRB_eq : fLayersMultiRB = fLayersMultiR := by
  funext h rx ry c
  simp only [fLayersMultiRB, fLayersMultiR, fLayer0MultiB_eq, fLayer1RB_eq, fLayer2RB_eq, m2B_mul]

def fKHead6MultiRB (h : ℕ) (inst sl : List FE2) : VF (HeadOutF × (List FE2 × FE2 × List FE2) × FE2 × FE2) :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VF.bind fReadF fun ctot =>
  VF.bind (fLayersMultiRB h rx ry (fFirstMultiB inst (sl.take 3) rx ry ctot)) fun lr =>
  VF.pure (⟨sl, ctot, lr.1, [], ctot⟩, lr.2)

theorem fKHead6MultiRB_eq : fKHead6MultiRB = fKHead6MultiR := by
  funext h inst sl
  simp only [fKHead6MultiRB, fKHead6MultiR, fLayersMultiRB_eq, fFirstMultiB_eq]

def fSpongeCore6MultiRB (h : ℕ) (inst sl : List FE2) : VF ((HeadOutF × EndOutBF) × RideOutF) :=
  VF.bind (fKHead6MultiRB h inst sl) fun hr =>
  VF.bind (fSpongeEndRB h (toKFB hr.1.claim) hr.2.2.1 hr.2.2.2) fun en =>
  VF.pure ((hr.1, en.1), ⟨hr.2.1.1, hr.2.1.2.1, hr.2.1.2.2 ++ en.2.1, en.2.2⟩)

theorem fSpongeCore6MultiRB_eq : fSpongeCore6MultiRB = fSpongeCore6MultiR := by
  funext h inst sl
  simp only [fSpongeCore6MultiRB, fSpongeCore6MultiR, fKHead6MultiRB_eq, fSpongeEndRB_eq, toKFB_eq]

def fSpCaller6MultiRB (h : ℕ) : VF ((List FE2 × List FE2 × (HeadOutF × EndOutBF)) × RideOutF) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fGPoint gSegB 8) fun sl =>
  VF.bind (fSpongeCore6MultiRB h r sl) fun res => VF.pure ((r, sl.drop 3, res.1), res.2)

theorem fSpCaller6MultiRB_eq : fSpCaller6MultiRB = fSpCaller6MultiR := by
  funext h
  simp only [fSpCaller6MultiRB, fSpCaller6MultiR, fSpongeCore6MultiRB_eq]

end Lvm6.VBMulti
